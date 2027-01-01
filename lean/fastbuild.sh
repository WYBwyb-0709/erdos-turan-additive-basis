#!/usr/bin/env bash
# 快速增量编译 ErdosTuran 全部模块。
#
# 相比 `lake build` 的加速点（实测 20–100×）：
#   1. 缓存 LEAN_PATH（避免每次 `lake env printenv` 约 29 s）；
#   2. LEAN_NUM_THREADS=1（规避本沙箱并行加载 Mathlib olean 的 futex 挂起）；
#   3. 所有模块已改为精确最小导入，不再 `import Mathlib`（~8731 个 olean）；
#   4. 直接 `lean file -o ...olean`，跳过 lake build 每次 replay 18261 个依赖目标；
#   5. 按 mtime 增量，未变更模块不重编。
#
# 用法：./fastbuild.sh          # 增量
#       ./fastbuild.sh --all    # 强制全量
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
export PATH="/workspace/.cache/lean4/lean-4.36.0-linux/bin:$PATH"
export LEAN_NUM_THREADS=1
if [ ! -f "$ROOT/.lean_path" ]; then
  (cd "$ROOT" && lake env printenv LEAN_PATH) > "$ROOT/.lean_path"
fi
export LEAN_PATH="$(cat "$ROOT/.lean_path")"
cd "$ROOT"
OUT=".lake/build/lib/lean/ErdosTuran"
mkdir -p "$OUT"
FORCE=0
[ "${1:-}" = "--all" ] && FORCE=1
N=0; T0=$(date +%s)
# 依赖拓扑序（主模块），随后 Check 文件
MAIN_ORDER=(
  AdditiveBasis Koenig Rho MixRadix Theorem57 Tau AlphaBounds LimitEquiv
  Theorem69 CardLowerBound NativeRho70 Sigma Prop615 RhoSmall RhoBreaks
  Sparsity BasisLowerBound OddLevels ETS1941 Periodicity AsymptoticSparsity
  NoLongAP LocalSparsity Syndetic PeriodicSet GapLocation EnumGrowth
  FiniteWitness BCCPrefix Witness280 Witness300 Witness320 Moser
  MomentObstruction HilbertCube FiniteRamsey
  BinaryCarry FiniteRamseyGeneral
  TwoBoundedSetup TwoBoundedColor TwoBoundedRamsey TwoBoundedFill
  TwoBoundedRead TwoBoundedExtract TwoBoundedSupport
  TwoBoundedPairs TwoBoundedTagged TwoBoundedMain TwoBoundedPartition
  TwoBoundedCube
  SparseBlock SparseBlockET SparseBlockDensity SparseBlockCount SparseBlockD SparseBlockDensityD
)
build_one() {
  local b="$1"
  local f="ErdosTuran/$b.lean"
  [ -f "$f" ] || return 0
  local olean="$OUT/$b.olean"
  if [ "$FORCE" -eq 0 ] && [ -f "$olean" ] && [ "$olean" -nt "$f" ]; then
    return 0
  fi
  echo "[fastbuild] $b"
  lean "$f" -o "$olean" -i "$OUT/$b.ilean"
  N=$((N+1))
}
for b in "${MAIN_ORDER[@]}"; do build_one "$b"; done
for f in ErdosTuran/Check*.lean; do build_one "$(basename "$f" .lean)"; done
T1=$(date +%s)
echo "FASTBUILD OK: compiled $N modules in $((T1-T0))s"
