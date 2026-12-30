#!/usr/bin/env bash
# 全量编译 + 公理/未证明声明核查。
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"
echo "=== 1. 全量编译（最小导入 + 单线程 + 缓存 LEAN_PATH） ==="
./fastbuild.sh --all
echo "=== 2. 统计源文件与声明 ==="
printf "source files: %s\n" "$(ls ErdosTuran/*.lean | wc -l)"
printf "theorem/lemma: %s\n" "$(grep -hE '^[[:space:]]*(theorem|lemma)[[:space:]]' ErdosTuran/*.lean | wc -l)"
echo "=== 3. 实际 sorry 行（排除注释） ==="
grep -nE '^[[:space:]]*sorry[[:space:]]*$' ErdosTuran/*.lean || true
echo "=== 4. 自定义 axiom 声明 ==="
grep -nE '^[[:space:]]*axiom[[:space:]]' ErdosTuran/*.lean || echo "NONE"
echo "VERIFY_ALL DONE"
