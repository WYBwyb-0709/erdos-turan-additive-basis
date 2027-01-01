#!/usr/bin/env bash
# 快速单模块编译（增量）：qc.sh ErdosTuran/TwoBoundedMain
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
export PATH="/workspace/.cache/lean4/lean-4.36.0-linux/bin:$PATH"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$(cat "$ROOT/.lean_path")"
cd "$ROOT"
M="$1"
B="$(basename "$M" .lean)"
OUT=".lake/build/lib/lean/ErdosTuran"
lean "${M%.lean}.lean" -o "$OUT/$B.olean" -i "$OUT/$B.ilean"
