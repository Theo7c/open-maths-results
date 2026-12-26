#!/bin/sh
# usage: sh runall.sh PART PARTS ; reruns the 27 blocks, NZ=256 first, then NZ=512 if not covered. One process per part.
cd "$(dirname "$0")"; i=0
for b in 516,520 520,522 522,525 525,530 530,535 535,540 540,550 550,560 560,570 570,580 580,590 590,600 600,610 610,620 620,630 630,640 640,650 650,660 660,665 665,670 670,675 675,680 680,685 685,690 690,695 695,697 697,700; do
 i=$((i+1)); [ $((i % $2)) -eq "$1" ] || continue; a=${b%,*}; c=${b#*,}
 for nz in 256 512; do NZ=$nz LIMIT=150 NUMBA_NUM_THREADS=1 OMP_NUM_THREADS=1 python cert.py $a $c > out/c${a}_$c.nz$nz.out 2>&1; grep -q ": COVERED" out/c${a}_$c.nz$nz.out && break; done
 tail -1 out/c${a}_$c.nz$nz.out
done; echo PART $1 DONE
