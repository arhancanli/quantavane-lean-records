#!/bin/sh
# reproduce.sh: re-runs the smallest case of each search program and checks what it finds (about 6 minutes, 4 cores,
# < 1.5 GB). Needs a C compiler, python3 with numpy. Output in out/; summary lines start with RESULT.
set -u
cd "$(dirname "$0")"; mkdir -p out
cc -O2 -o mmbin2 mmbin2.c && cc -O2 -o wtabu wtabu.c || exit 1
echo "START $(date '+%F %T')"
# (1) matrix method, K(15,3): the three job lines that reached 104 words on 12 Dec 2026, with their seeds.
#     Lifting is triggered by wall-clock stall time (STALL s), so a re-run follows the original path only up to the
#     first lift; what is reproduced is a 104-word code, not necessarily the same 104 words.
SALL=1 KCOL=15 STALL=45 ./mmbin2 15 3 12 15 240 9414860    out/K15_3_9414860    15 > out/K15_3_9414860.log 2>&1 &
SALL=1 KCOL=15 STALL=45 ./mmbin2 15 3 13 29 240 968650434  out/K15_3b_968650434 16 > out/K15_3b_968650434.log 2>&1 &
SALL=1 KCOL=15 STALL=45 ./mmbin2 15 3 12 15 240 1005572896 out/K15_3L_1005572896 15 > out/K15_3L_1005572896.log 2>&1 &
# (2) word-level tabu, K(11,2) = 44 (the partner code S of K(26,5) <= 3948): random 54-word starts, seeds 1..3.
for s in 1 2 3; do
  python3 -c "import random;random.seed($s);print('\n'.join(format(w,'011b') for w in random.sample(range(2048),54)))" > out/k11_start_$s.txt
  STOPM=44 ./wtabu 11 2 out/k11_start_$s.txt 30 $s out/k11_$s > out/k11_$s.log 2>&1
done
wait
for p in K15_3_9414860 K15_3b_968650434 K15_3L_1005572896; do
  f=$(ls out/${p}_M*.txt 2>/dev/null | sed 's/.*_M\([0-9]*\)\.txt/\1 &/' | sort -n | head -1 | cut -d' ' -f2)
  if [ -n "$f" ]; then echo "mmbin2 $p best $(basename $f): $(python3 check_cover.py $f 3)"; else echo "mmbin2 $p: no covering"; fi
done
for s in 1 2 3; do f=out/k11_${s}_M44.txt; [ -f $f ] && echo "wtabu k11 seed $s: $(python3 check_cover.py $f 2)" || echo "wtabu k11 seed $s: no 44"; done
# (3) ADS search over the published codes: must list the 21 cells of the paper (EXPECTED_ADS.txt).
python3 ads_search.py out/ads > out/ads.log 2>&1
grep '^K(' out/ads.log | awk '{print $1, $2, $3}' > out/ads_cells.txt
if cmp -s out/ads_cells.txt EXPECTED_ADS.txt; then echo "RESULT ADS PASS (21 cells = EXPECTED_ADS.txt)"; else echo "RESULT ADS FAIL"; fi
echo "END $(date '+%F %T')"
