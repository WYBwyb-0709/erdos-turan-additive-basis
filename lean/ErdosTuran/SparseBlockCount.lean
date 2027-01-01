import ErdosTuran.SparseBlock
import ErdosTuran.SparseBlockDensity

set_option maxHeartbeats 1000000

/-!
# 稀疏块集合的计数下界（NS 2008 Corollary 4.3 密度部分的完整整数形式）

第三十六轮的 `sparseBlock_density` 给出了 `n = 2^k` 处的精确计数：
`|X_l ∩ [0, 2^k)| = 2^{k − ⌊(k−1)/l⌋}`。本文件把它扩展到**所有** `n ≥ 1`：

* `sparseBlock_count_lower`：`|X_l ∩ [0, n)| ≥ 2^{K − ⌊K/l⌋}`，其中 `K = ⌊log₂ n⌋`。

这正是 NS 2008 原文结尾「By choosing `l > ⌈1/ε⌉` we have `X(n) ≥ 2^{x−x/l} >
2^{x(1−ε)} = n^{1−ε}` where `x = log₂ n`」的整数版本：`2^{K−⌊K/l⌋} ≥ 2^{K(1−1/l)}`，
取 `l > 1/ε` 时 `K(1−1/l) > K(1−ε)`，故下界超过 `n^{1−ε}` 的整数对应物
`2^{K(1−ε)}`。

机制：`2^K ≤ n`（`Nat.log2_self_le`）⟹ `[0, 2^K) ⊆ [0, n)` ⟹ filter 单调
（`Finset.filter_subset_filter` + `Finset.card_le_card`）；`K − (K−1)/l ≥ K − K/l`
（`Nat.div_le_div_right`）⟹ 幂单调（`Nat.pow_le_pow_right`）。

零 sorry、零自定义 axiom。
-/

namespace ErdosTuran

open Classical in
/-- **NS 2008 Corollary 4.3 密度下界的完整整数形式（对所有 `n ≥ 1`）**：
    `|X_l ∩ [0, n)| ≥ 2^{K − ⌊K/l⌋}`，其中 `K = ⌊log₂ n⌋`。 -/
theorem sparseBlock_count_lower {l : ℕ} (hl : 0 < l) {n : ℕ} (hn : 0 < n) :
    2 ^ (Nat.log2 n - Nat.log2 n / l)
      ≤ ((Finset.range n).filter (fun x => SparseBlock l x)).card := by
  classical
  have hK2 : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
  have hsub : Finset.range (2 ^ Nat.log2 n) ⊆ Finset.range n := by
    intro x hx
    rw [Finset.mem_range] at hx ⊢
    omega
  have h1 : ((Finset.range (2 ^ Nat.log2 n)).filter (fun x => SparseBlock l x)).card
      ≤ ((Finset.range n).filter (fun x => SparseBlock l x)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hsub)
  have h2 : ((Finset.range (2 ^ Nat.log2 n)).filter (fun x => SparseBlock l x)).card
      = 2 ^ (Nat.log2 n - (Nat.log2 n - 1) / l) :=
    sparseBlock_density (l := l) (k := Nat.log2 n) hl
  have h3 : (Nat.log2 n - 1) / l ≤ Nat.log2 n / l :=
    Nat.div_le_div_right (Nat.sub_le _ _)
  have h4 : 2 ^ (Nat.log2 n - Nat.log2 n / l)
      ≤ 2 ^ (Nat.log2 n - (Nat.log2 n - 1) / l) := by
    refine Nat.pow_le_pow_right (by omega) ?_
    omega
  omega

end ErdosTuran
