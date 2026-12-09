#!/bin/sh
# The launcher runs this script in the foreground for the lifetime of Torrents.
xtorr=/usrdata/xtorr/xtorr
portal=/usrdata/opt/packages/plex/xreal_plex
[ -x "$xtorr" ] && [ -x "$portal" ] || {
    echo 'Torrents: install xtorr and xreal_plex' >&2
    exit 1
}

# В прошивке нет ifconfig, а у lo вообще нет IPv4-адреса: без этого плеер
# получает Connection refused на http://127.0.0.1:8121/stream и показывает
# чёрный экран. Поднимаем адрес сами и не выходим, если он уже есть.
busybox ip addr add 127.0.0.1/8 dev lo 2>/dev/null
busybox ip link set lo up 2>/dev/null

listening() {
    awk '$2 ~ /:1FB8$/ && $4 == "0A" { found = 1 } END { exit !found }' /proc/net/tcp
}

server=
ui=
cleanup() {
    if [ -n "$ui" ]; then kill "$ui" 2>/dev/null; wait "$ui" 2>/dev/null; fi
    if [ -n "$server" ]; then kill "$server" 2>/dev/null; wait "$server" 2>/dev/null; fi
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM

# Портал мог остаться с прошлого запуска: тогда второй экземпляр просто не
# забиндится, скрипт сдастся через секунды и меню решит, что сервис сломан.
if ! listening; then
    "$xtorr" --portal --port 8120 >> /tmp/xtorr-portal.log 2>&1 &   # RAM: no log writes to the flash
    server=$!
fi

i=0
while [ "$i" -lt 50 ]; do
    [ -z "$server" ] || kill -0 "$server" 2>/dev/null || exit 1
    # Порт мог открыться и на 127.0.0.1, и на 0.0.0.0 (портал слушает все
    # интерфейсы), поэтому сверяем только номер порта и состояние LISTEN.
    if listening; then
        LD_LIBRARY_PATH=/lib:/usr/lib:/usrdata/pilot/bin "$portal" --xtorr &
        ui=$!
        wait "$ui"
        result=$?
        ui=
        exit "$result"
    fi
    sleep 0.2
    i=$((i + 1))
done
echo 'Torrents: local service failed to start' >&2
exit 1
