#!/bin/sh
# Runs everything, at most two processes at a time. Overwrites out/. Do not use python -O.
mkdir -p out
python check_all.py 0 2 > out/z0.tmp & python check_all.py 1 2 > out/z1.tmp & wait
cat out/z0.tmp out/z1.tmp > out/verify_all.out; rm out/z0.tmp out/z1.tmp
export NZ=512 LIMIT=300
for a in "440 445 240" "445 450 240" "450 455 240" "455 460 240" "460 465 240" "465 470 240" "470 475 240" "475 480 240" \
  "670 680 230" "680 690 230" "690 700 230" "700 710 230" "710 715 230" "715 718 230" "718 720 230" "720 722 230"
do echo $a; done | xargs -P2 -L1 sh -c 'python twocap.py $0 $1 $2 > out/t_$0_$1_$2.out 2>&1'
unset NZ LIMIT
for p in 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15; do echo $p; done | xargs -P2 -I{} sh -c 'python taucap.py 361 500 63 1000 {} 16 > out/upper_{}of16.out 2>&1'
python taucert2.py L 0.440 > out/lower.out 2>&1
python union.py > out/union.out
python check_outputs.py
