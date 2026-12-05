# 阶段 0：环境与权限探测报告

> 探测时间：2026-12-05 19:23 (GMT+8)。所有数值来自本机实测，未使用假设。
> 原则：后续并行策略、内存预算、缓存目录均由本报告推导。

## 1. CPU

| 项目 | 实测值 |
|---|---|
| 架构 | x86_64 (AMD EPYC 9K65 192-Core Processor, family 26 model 17) |
| 逻辑核 / 物理核 | 5 / 5（1 socket，1 thread/core） |
| 在线 CPU | 0-4 |
| 频率 | BogoMIPS 4500.04 |
| SIMD | **AVX2、AVX-512F/BW/DQ/VL/VBMI/VBMI2/VBMI2/VPOPCNTDQ/VP2INTERSECT、FMA、SSE4.2、BMI1/2、POPCNT、AES-NI** |
| 缓存 | L1d 144 KiB (3 实例)、L1i 96 KiB (3 实例)、L2 3 MiB (3 实例)、L3 32 MiB (1 实例) |
| NUMA | 1 节点（node0: CPU 0-4），无跨节点代价 |
| 虚拟化 | KVM / AMD-V，full virtualization |

## 2. 内存

| 项目 | 实测值 |
|---|---|
| 总量 | 8,634,456 kB ≈ 8.23 GiB |
| 可用 | 7,357,224 kB ≈ 7.02 GiB |
| 空闲 | 6,654,304 kB ≈ 6.35 GiB |
| Swap | **0（无 swap）** |
| cgroup v2 memory.max | 8,589,934,592 B = 8 GiB（硬上限） |

## 3. 磁盘

| 挂载点 | 类型 | 容量 | 可用 | inode 可用 |
|---|---|---|---|---|
| `/` | overlay（持久） | 125 G | 119 G | 8,386,593 |
| `/ags/workbuddy-data` | /dev/vde（持久） | 125 G | 119 G | 8,386,593 |
| `/.oldroot` | overlay2 | 9.8 G | 9.3 G | 654,852 |
| `/dev/shm` | tmpfs | 64 M | 64 M | 1,079,304 |
| `/sys/fs/cgroup` | tmpfs | 4.2 G | 4.2 G | 1,079,299 |

结论：主工作区为持久 overlay，空间与 inode 充足；仅 `/dev/shm` 等为 tmpfs（不用于存放交付物）。

## 4. 权限与网络

- 用户 `root`（uid=0），`sudo` 可用 → 可 apt/pip/cargo 安装。
- 连通性实测：`arxiv.org` 200、`www.erdosproblems.com` 200、`github.com` 200（首次 000 为瞬时超时）、`api.github.com` 200、`pypi.org` 200、`raw.githubusercontent.com/.../elan-init.sh` 502（瞬时/路径问题，改用 GitHub release API 下载）、`crates.io` 403（但其 sparse index 与静态下载域需另测）。
- 结论：**在线状态核查可行**；若后续出现瞬时失败，按"状态未核实"降级，不影响形式化与实验。

## 5. 加速器

- `nvidia-smi` 不存在；`lspci | grep -iE 'vga|3d|display'` 无结果；无 `/dev/nvidia*`。
- **无 GPU**。所有流程按 CPU-only 设计；不依赖任何 GPU 推理/训练。

## 6. 工具链

| 工具 | 状态 | 版本 |
|---|---|---|
| gcc / g++ | 有 | 13.3.0 |
| clang | 有 | 18.1.3 |
| rustc / cargo | 有 | 1.99.1 |
| python3 / pip | 有 | 3.11.1 / 26.3 |
| cmake / ninja / make | 有 | 3.28.3 / 1.11.1 / — |
| git | 有 | 2.43 |
| Lean 4 / lake / elan / mathlib | **缺失**（正在安装，见 §8） | 目标 4.36.0 |
| SageMath | **缺失** | — |

降级方案：SageMath 缺失 → 数论/组合数值验证改用 Python(SymPy/numpy) 与 Rust 自实现，不依赖 Sage。

## 7. 由探测推导的资源决策（非硬编码）

- **并行度上限**：逻辑核 5，保留 1 核给系统/编排 → 计算密集型 worker 上限 `P = 4`；内存 7 GiB 可用 → 每 worker 预算 ≤ 1.2 GiB。实验程序按 `min(4, nproc-1)` 自适应取线程数，而非写死。
- **SIMD**：AVX-512 可用 → 位集/卷积核心可用 `u64`/`u128` 位并行与 AVX2/512 内在函数；但为可移植性，先写可降级到标量编译的版本（`target-cpu=native` 作为可选构建）。
- **缓存目录**：`/workspace/.cache`（持久区，非 tmpfs）；临时中间文件用 `/root/.codebuddy/artifact/`。
- **交付目录**：`/workspace/REPORT/`（持久 overlay）。
- **内存敏感任务**（如全量 DP / 宽搜索）单次驻留上限设为 ≤ 4 GiB，避免触及 8 GiB cgroup 硬限。
- **无 GPU** → 反例搜索与数值拟合全部在 CPU 上完成。

## 8. Lean 安装状态（阶段 0 后续更新）

- 通过 GitHub release API 确认 `leanprover/lean4` 最新 tag `v4.36.0`，资产 `lean-4.36.0-linux.zip` / `.tar.zst` 可用（github.com 200）。
- **安装成功**：下载 904 MB zip，解压至 `/workspace/.cache/lean4/lean-4.36.0-linux/bin/`；
  `lean --version` = Lean 4.36.0，`lake --version` = Lake 5.0.0-src。
- **mathlib 成功**：`lake update` 拉取 mathlib4 v4.36.0（与 Lean 匹配），
  `lake exe cache get` 下载 9117 个预编译 .olean 文件。
- 结论：无需降级为伪 Lean 草案；形式化交付为真实可编译代码（见 `lean/`）。
