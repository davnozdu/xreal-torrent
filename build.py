#!/usr/bin/env python3
"""Сборка xtorr.

    ./build.py                 статический aarch64-linux-musl (для очков)
    ./build.py --host          сборка под текущий Mac, чтобы гонять тесты

Очки: glibc 2.25, ядро 4.9 — поэтому musl + static, один файл без зависимостей.
BearSSL (https для индексатора) вшивается статически из third_party/bearssl.
"""
import argparse
import concurrent.futures as cf
import glob
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.abspath(__file__))
BEAR = os.path.join(ROOT, "third_party", "bearssl")


def bear_c_files():
    return sorted(glob.glob(os.path.join(BEAR, "src", "**", "*.c"), recursive=True))


def compile_all(cc_cmd, srcs, objdir, cflags, jobs=8):
    os.makedirs(objdir, exist_ok=True)

    def one(src):
        obj = os.path.join(objdir, src.replace(ROOT + os.sep, "").replace(os.sep, "_") + ".o")
        if os.path.exists(obj) and os.path.getmtime(obj) > os.path.getmtime(src):
            return obj, None
        r = subprocess.run(cc_cmd + cflags + ["-c", src, "-o", obj],
                           capture_output=True, text=True)
        return obj, (None if r.returncode == 0 else (src, r.stderr[-800:]))

    objs = []
    with cf.ThreadPoolExecutor(max_workers=jobs) as ex:
        for obj, err in ex.map(one, srcs):
            if err:
                print("ОШИБКА", err[0])
                print(err[1])
                sys.exit(1)
            objs.append(obj)
    return objs


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--host", action="store_true", help="собрать под Mac для тестов")
    ap.add_argument("--out", default=None)
    ap.add_argument("--jobs", type=int, default=8)
    a = ap.parse_args()

    dist = os.path.join(ROOT, "dist")
    os.makedirs(dist, exist_ok=True)

    if a.host:
        ccc, target = ["clang"], []
        objroot = os.path.join(dist, "obj-host")
        out = a.out or os.path.join(dist, "xtorr-mac")
    else:
        ccc, target = ["zig", "cc"], ["-target", "aarch64-linux-musl"]
        objroot = os.path.join(dist, "obj-arm64")
        out = a.out or os.path.join(dist, "xtorr")

    inc = ["-I", os.path.join(BEAR, "inc"), "-I", os.path.join(BEAR, "src"),
           "-I", os.path.join(ROOT, "src")]

    bc = bear_c_files()
    print("bearssl: компилирую", len(bc), "файлов")
    bobj = compile_all(ccc, bc, os.path.join(objroot, "bearssl"),
                       target + inc + ["-Os", "-w"], a.jobs)

    lib = os.path.join(objroot, "libbearssl.a")
    if os.path.exists(lib):
        os.unlink(lib)
    # ar из cctools молча не кладёт чужие (aarch64) объекты — для них zig ar
    arcmd = ["ar"] if a.host else ["zig", "ar"]
    subprocess.run(arcmd + ["rcs", lib] + bobj, check=True)

    print("xtorr: собираю")
    srcs = [os.path.join(ROOT, "src", f) for f in ("xtorr.c", "tls.c", "dht.c", "mse.c")]
    xobj = compile_all(ccc, srcs, os.path.join(objroot, "xtorr"),
                       target + inc + ["-O2", "-Wall", "-Wextra", "-Wno-unused-parameter"],
                       a.jobs)

    link = ccc + target + ["-o", out] + xobj + [lib]
    link += ["-static", "-s", "-pthread"] if not a.host else ["-pthread"]
    print("+", " ".join(link))
    subprocess.run(link, check=True)
    print("готово:", out, os.path.getsize(out), "байт")


if __name__ == "__main__":
    sys.exit(main())
