#!/bin/sh
# make.sh VERSION OUT.tar.gz - пакет torrent для xreal-installer (раскладка от /usrdata).
set -eu
HERE=$(cd "$(dirname "$0")/.." && pwd); S=$(mktemp -d); P=$S/root
mkdir -p "$P/pkg" "$P/xtorr" "$P/opt/bin" "$P/opt/packages/torrent"
echo torrent > "$P/pkg/ID"; echo "$1" > "$P/pkg/VERSION"
install -m 755 "$HERE/dist/xtorr" "$P/xtorr/xtorr"
install -m 755 "$HERE/device/xreal-torrent.sh" "$P/opt/bin/xreal-torrent.sh"
install -m 644 "$HERE/device/app.conf" "$P/opt/packages/torrent/app.conf"
( cd "$P" && tar czf "$2" --owner=0 --group=0 pkg xtorr opt ); rm -rf "$S"
