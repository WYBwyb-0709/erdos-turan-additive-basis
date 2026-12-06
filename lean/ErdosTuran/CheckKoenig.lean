import Mathlib
import ErdosTuran.Koenig

noncomputable section
open Classical

/-!
# 数值交叉验证：GoodFinset 与 Rust/SAT 实验一致

用可计算的 List/Finset 版穷举全部 A ⊆ [0,N]（小规模），检查 D1 有限判据
`GoodFinset M N A` 的存在性与 Rust E1 结果一致：
  - M=1：最大可行 N=5
  - M=2：最大可行 N=55 太大，这里只验证 N=5 可行、N=6 不可行（M=1）；
    以及 M=1 在 N=5 有见证 {0,1,3,5}。
本文件只做数值 sanity check，不含证明。 -/
namespace ErdosTuran

/-- 可计算版 repCount（与 repCount 定义一致，用于 #eval）。 -/
def repCountFin (A : Finset ℕ) (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun a => a ∈ A ∧ n - a ∈ A ∧ a ≤ n - a)).card

/-- 可计算版 GoodFinset。 -/
def goodFin (M N : ℕ) (A : Finset ℕ) : Bool :=
  decide (((∀ a ∈ A, a ≤ N) ∧
    (∀ n ≤ N, 1 ≤ repCountFin A n ∧ repCountFin A n ≤ M)))

/-- 枚举 [0,N] 的所有子集。 -/
def subsets (N : ℕ) : List (Finset ℕ) :=
  (List.range (N + 1)).foldl
    (fun acc a => acc ++ acc.map (fun s => insert a s)) [∅]

/-- 是否存在 GoodFinset M N。 -/
def existsGood (M N : ℕ) : Bool :=
  (subsets N).any (goodFin M N)

#eval existsGood 1 5   -- true  (M=1, N=5)
#eval existsGood 1 6   -- false (M=1, N=6 不可行)
#eval existsGood 2 10  -- true  (M=2 显然在 N=10 可行)
#eval repCountFin ({0,1,3,5} : Finset ℕ) 5  -- 1 (见证在 N=5 的覆盖)

end ErdosTuran
