#!/bin/sh
# 再実行の手順。スクリプトは "briefs/" という相対パスで読み書きするので、作業用の場所に briefs/ を作ってそこへ写してから動かす。
# 使い方:  sh rerun.sh <作業用ディレクトリ>     （10 並列。全部で 1 時間前後）
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
W=${1:?work dir}; mkdir -p "$W/briefs"; cp "$HERE"/*.py "$W/briefs/"; cd "$W"
python briefs/check-p2-17-scan.py 50000000         > briefs/check-p2-17-scan-5e7.log
python briefs/check-dual-layers.py 5e7         > briefs/check-dual-layers-5e7.log
python briefs/check-dual-layers2.py 5e7        > briefs/check-dual-layers2-5e7.log
python briefs/check-dual-rb20.py               > briefs/check-dual-rb20.log
python briefs/check-dual-rball.py              > briefs/check-dual-rball.log
python briefs/check-muse22-minau.py 3000       > briefs/check-muse22-minau.log
python briefs/check-p2-23-quick.py             > briefs/check-p2-23-quick.log
python briefs/check-mirror-extend.py 0 5e7     > briefs/check-mirror-extend-0-5e7.log
python briefs/check-mirror-extend.py 5e7 1e9   > briefs/check-mirror-extend-5e7-1e9.log
python briefs/check-mirror-extend.py 1e9 1e10  > briefs/check-mirror-extend-1e9-1e10.log
