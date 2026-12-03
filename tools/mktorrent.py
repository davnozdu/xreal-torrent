#!/usr/bin/env python3
"""mktorrent.py - минимальный .torrent для одного файла + .meta для xtseed.

    mktorrent.py <файл> [--piece 262144] [--out имя]

Пишет <файл>.torrent (announce: локальный, нам он не нужен - клиент берёт пира
через --peer) и <файл>.meta со строками IH/PLEN/LEN для тестового сида.
"""
import argparse
import hashlib
import os
import sys


def bencode(obj):
    if isinstance(obj, int):
        return b"i%de" % obj
    if isinstance(obj, bytes):
        return b"%d:%s" % (len(obj), obj)
    if isinstance(obj, str):
        return bencode(obj.encode())
    if isinstance(obj, list):
        return b"l" + b"".join(bencode(x) for x in obj) + b"e"
    if isinstance(obj, dict):
        out = b"d"
        for k in sorted(obj):
            out += bencode(k) + bencode(obj[k])
        return out + b"e"
    raise TypeError(type(obj))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("path")
    ap.add_argument("--piece", type=int, default=262144)
    ap.add_argument("--out")
    ap.add_argument("--announce", default="http://127.0.0.1:9/announce")
    a = ap.parse_args()

    size = os.path.getsize(a.path)
    digs = []
    with open(a.path, "rb") as f:
        while True:
            chunk = f.read(a.piece)
            if not chunk:
                break
            digs.append(hashlib.sha1(chunk).digest())
    pieces = b"".join(digs)

    info = {
        "name": os.path.basename(a.path),
        "piece length": a.piece,
        "pieces": pieces,
        "length": size,
    }
    ih = hashlib.sha1(bencode(info)).hexdigest()
    torrent = {"announce": a.announce, "info": info}

    out = a.out or (a.path + ".torrent")
    with open(out, "wb") as f:
        f.write(bencode(torrent))
    with open(out + ".meta", "w") as f:
        f.write(f"IH={ih}\nPLEN={a.piece}\nLEN={size}\nFILE={a.path}\n")
    print(out, ih, size, "pieces", (size + a.piece - 1) // a.piece)


main()
