#!/bin/bash
# Parallel exact DFS decision for GoodFinset 3 320 (K=6 ordered).
set -e
cd /workspace/REPORT/experiments
mkdir -p logs/gf320
cat /tmp/gf320_prefixes.txt | xargs -P 5 -I{} bash -c '
  p="{}"
  tag=$(echo "$p" | tr "," "_")
  timeout 1800 ./goodfinset_dfs 320 6 "$p" 0 > "logs/gf320/${tag}.out" 2> "logs/gf320/${tag}.err"
  echo "DONE $p: $(grep RESULT "logs/gf320/${tag}.out" || echo TIMEOUT)"
'
echo "ALL DONE"
