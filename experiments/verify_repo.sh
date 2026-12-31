#!/usr/bin/env bash
# 仓库交付前完整性核查：导入解析 + 全量编译 + 唯一 sorry + 零自定义 axiom + token 扫描。
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
echo "=== 1. 导入解析检查 ==="
python3 experiments/verify_lean_imports.py
echo "=== 2. 全量编译与声明核查 ==="
./lean/verify_all.sh
echo "=== 3. token 扫描 ==="
if grep -rInE "ghp_[A-Za-z0-9]{20,}|github_pat_[A-Za-z0-9_]{20,}" \
    --exclude-dir=.git --exclude-dir=.lake --exclude-dir=target . ; then
  echo "TOKEN LEAK DETECTED"; exit 1
else
  echo "TOKEN_SCAN_CLEAN"
fi
echo "=== 4. git 状态 ==="
git status --short | head -20
echo "VERIFY_REPO DONE"
