import ErdosTuran.SparseBlock
import ErdosTuran.SparseBlockET
import ErdosTuran.SparseBlockDensity

/-!
# CheckSparseBlock：NS 2008 Corollary 4.3 的独立核验

本文件独立核验：

* **NS 2008 Corollary 4.3 机制部分**：`support_block_le`——`X_l` 中任意两数之和
  满足 `|S(x) ∪ S(y)| ≤ l·|S(x+y)|`（精确界，无 `+l` 余项）；
* `sparseBlock_isBoundedBy`：`X_l` 的每个加法基都是 2-bounded（界函数 `f(k) = l·k`）；
* **NS 2008 Corollary 4.3 结论部分**：`sparseBlock_ET` / `sparseBlock_ET_of_isBasis`
  ——`X_l` 的每个加法基满足 Erdős–Turán 猜想的结论（表示函数无界）；
* **NS 2008 Corollary 4.3 密度部分（整数形式）**：`sparseBlock_density`
  ——`|X_l ∩ [0, 2^k)| = 2^{k − ⌊(k−1)/l⌋}`；
* 具体实例：`X_2` 的成员判定（`0, 1 ∈ X_2`、`4 ∉ X_2`）与 `k = 3, l = 2`
  的密度值 `2^{3−1} = 4`；
* 全部公理依赖仅为 Lean 标准三条（`propext` / `Classical.choice` / `Quot.sound`），
  即**零 `sorry`、零自定义 axiom**。

对照 NS 2008 综述 §4 原文：

> **Corollary 4.3.** For every `ε > 0` there is a set `X ⊂ ℕ` with `X(n) > n^{1−ε}`
> such that every additive basis `A ⊂ X` is 2–bounded. In particular `A` verifies
> the ET–Conjecture.
-/

namespace ErdosTuran

open Classical

/-! #### 具体实例：`X_2` 的成员判定 -/

-- `X_2` 中的成员判定用 `bitAt 2 t`：位置 `2·m`（`m ≥ 1`）即偶位 `2, 4, 6, …`。

/-- `0 ∈ X_2`（空支撑）。 -/
example : SparseBlock 2 0 := by
  intro m _ hmem
  have h1 : bitAt 0 (2 * m) = 1 := (mem_binSupport_iff 0 (2 * m)).mp hmem
  have h2 : bitAt 0 (2 * m) = 0 := by simp [bitAt]
  omega

/-- `1 = 2^0 ∈ X_2`（支撑为 `{0}`，不含偶位 `2·m`）。 -/
example : SparseBlock 2 1 := by
  intro m hm hmem
  have h1 : bitAt 1 (2 * m) = 1 := (mem_binSupport_iff 1 (2 * m)).mp hmem
  have h2m : 2 ≤ 2 * m := by omega
  have hpow : 2 ^ 2 ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by omega) h2m
  have h4 : (4 : ℕ) = 2 ^ 2 := by decide
  rw [← h4] at hpow
  have hd : 1 / 2 ^ (2 * m) = 0 := Nat.div_eq_of_lt (by omega)
  simp only [bitAt, hd] at h1
  omega

/-- `4 = 2^2 ∉ X_2`：位置 `2 = 2·1` 是禁用位。 -/
example : ¬ SparseBlock 2 4 := by
  intro h
  have h1 := h 1 (by omega)
  have h2 : (2 : ℕ) ∈ Finset.equivBitIndices 4 := by
    have hb : bitAt 4 2 = 1 := by decide
    exact (mem_binSupport_iff 4 2).mpr hb
  exact h1 h2

/-! #### 密度等式的具体实例 -/

/-- `k = 3, l = 2`：`|X_2 ∩ [0, 8)| = 2^{3 − ⌊2/2⌋} = 2^2 = 4`
    （`X_2 ∩ [0,8) = {0, 1, 2, 3}`，位置 2 是禁用位）。 -/
example : ((Finset.range 8).filter (fun x => SparseBlock 2 x)).card = 4 := by
  have h := sparseBlock_density (l := 2) (k := 3) (by omega)
  convert h using 1

/-- `k = 4, l = 2`：`|X_2 ∩ [0, 16)| = 2^{4 − ⌊3/2⌋} = 2^3 = 8`。 -/
example : ((Finset.range 16).filter (fun x => SparseBlock 2 x)).card = 8 := by
  have h := sparseBlock_density (l := 2) (k := 4) (by omega)
  convert h using 1

/-! #### 2-bounded 与 ET 性质的实例连接 -/

/-- `X_l` 的成员条件与 `SparseBlockSet` 的联系。 -/
example {l x : ℕ} (h : x ∈ SparseBlockSet l) : SparseBlock l x :=
  sparseBlock_mem_iff.mp h

/-- `0` 属于每个 `X_l`。 -/
example (l : ℕ) : 0 ∈ SparseBlockSet l :=
  zero_mem_SparseBlockSet l

end ErdosTuran

/-! #### 公理依赖核查（零 sorry、零自定义 axiom） -/

#print axioms ErdosTuran.carry_one_gives_bit
#print axioms ErdosTuran.support_block_gives_bit
#print axioms ErdosTuran.blockI_part_card_le
#print axioms ErdosTuran.card_filter_one_le_of_block
#print axioms ErdosTuran.support_block_le
#print axioms ErdosTuran.sparseBlock_isBoundedBy
#print axioms ErdosTuran.isBasis_exists_repr
#print axioms ErdosTuran.sparseBlock_ET
#print axioms ErdosTuran.sparseBlock_ET_of_isBasis
#print axioms ErdosTuran.card_freeBits_add
#print axioms ErdosTuran.card_forbiddenBits
#print axioms ErdosTuran.sparseBlock_density
