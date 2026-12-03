#!/bin/sh
# The launcher runs this script in the foreground for the lifetime of Torrents.
xtorr=/usrdata/xtorr/xtorr
portal=/usrdata/opt/packages/plex/xreal_plex
[ -x "$xtorr" ] && [ -x "$portal" ] || {
    echo 'Torrents: install xtorr and xreal_plex' >&2
    exit 1
}
/sbin/ifconfig lo 127.0.0.1 netmask 255.0.0.0 up || exit 1

server=
ui=
cleanup() {
    if [ -n "$ui" ]; then kill "$ui" 2>/dev/null; wait "$ui" 2>/dev/null; fi
    if [ -n "$server" ]; then kill "$server" 2>/dev/null; wait "$server" 2>/dev/null; fi
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM

"$xtorr" --portal --port 8120 >> /usrdata/xtorr/portal.log 2>&1 &
server=$!
i=0
while [ "$i" -lt 30 ]; do
    kill -0 "$server" 2>/dev/null || exit 1
    if awk '$2 == "0100007F:1FB8" && $4 == "0A" { found = 1 } END { exit !found }' /proc/net/tcp; then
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
