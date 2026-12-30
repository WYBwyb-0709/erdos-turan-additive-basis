#!/bin/bash
# Parallel BCC E(6) enumeration over all admissible 4-element prefixes.
set -e
cd /workspace/REPORT/experiments
mkdir -p logs/bcc6
cat /tmp/bcc6_prefixes.txt | xargs -P 5 -I{} bash -c '
  p="{}"
  tag=$(echo "$p" | tr "," "_")
  ./bcc_enum 6 "$p" 500000000 > "logs/bcc6/${tag}.out" 2> "logs/bcc6/${tag}.err"
  echo "DONE $p: $(grep RESULT "logs/bcc6/${tag}.out")"
'
echo "ALL DONE"
