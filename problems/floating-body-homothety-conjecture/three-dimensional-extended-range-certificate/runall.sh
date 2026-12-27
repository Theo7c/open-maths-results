#!/bin/sh
# Reruns every check, one process at a time (about 10 minutes). Needs Node and Python 3, no packages.
set -eu
cd "$(dirname "$0")"; mkdir -p out
sh -e run_twocap.sh high out/twocap_high.out
sh -e run_twocap.sh low out/twocap_low.out
(node zonal.js check certs_high.jsonl; node zonal.js check certs_low.jsonl) > out/zonal_check.out
[ "$(grep -c '^PASS ' out/zonal_check.out)" = 45 ]
[ "$(wc -l < out/zonal_check.out)" = 45 ]
[ "$(cat out/twocap_high.out out/twocap_low.out | grep -c '^COVERED ')" = 26 ]
node union.js > out/union.out
grep -qF 'both tests cover lambda in [39/100, 11/25] = [0.390, 0.440] and [361/500, 19/25] = [0.722, 0.760]' out/union.out
python3 -B tau_low.py 39 100 > out/tau_low.out
grep -q '^T 0.2149 .*PROVED$' out/tau_low.out
node control.js > out/control.out
grep -qF 'certified margin above true margin: 0 ' out/control.out
echo ALL CHECKS PASS
