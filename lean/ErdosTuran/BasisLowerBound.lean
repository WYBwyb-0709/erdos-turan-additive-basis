import ErdosTuran.AdditiveBasis
import ErdosTuran.Theorem69
import ErdosTuran.Rho
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Push
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Cases
import Mathlib.Tactic.CongrExclamation

noncomputable section
open Classical
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

/-!
# 主定理对象上的首个非平凡无条件下界（无序版本）

本文件把 `Theorem69.lean` 的 Theorem 6.9（Λ ≥ 6，**有序**表示上确界）
转化为关于**主定理完全相同对象**的无序完整定理：

- 主定理对象：`IsBasis A`（`∀ n, 1 ≤ repCount A n`，`repCount` 为**无序**表示数）；
- 结论：任意二阶基 `A` 都存在 `n ≤ 70` 使 `3 ≤ repCount A n`，
  因而 `M ≤ 2` 的二阶基不可能存在，唯一表示基（M=1）更不可能。

## 逻辑链（全部已在内核真证）
1. `IsBasis A ⇒ IsBasisInf A`：无序覆盖 ⇒ 有序覆盖（取无序对的两分量）。
2. 截断论证（复制 `rhoVal_le_sInf_of_basis`）：`F = A ∩ [0,70]` 是 [0,70] 的
   有序有限基，取 `n₀ ≤ 70` 使 `rhoVal 70 ≤ repCountOrdered A n₀`，
   再用 `rho_70_ge_six`（第十三轮 `native_decide` 去公理化）得 `6 ≤ repCountOrdered A n₀`。
3. 有序/无序桥接 `repCountOrdered A n ≤ 2 * repCount A n`（`AdditiveBasis`），
   由 `6 ≤ 2r` 得 `3 ≤ r`。

## 逻辑地位（诚实标注）
- 这是 Theorem 6.9 的**无序推论**，依赖第六章已有的机器真证，非新数学；
- 它是仓库中**第一个关于主定理同一对象（无序基、无序表示）的非平凡无条件下界**——
  此前只有有序版本 Λ ≥ 6；
- 它仍远弱于主定理（猜想要求 sup = ∞，此处仅证 sup ≥ 3），
  **不证明、不证伪 Erdős–Turán 猜想**，主定理 `erdos_turan_additive_basis` 仍是唯一 sorry；
- 渐近基版本无法由此推出（正是猜想难点：`asymptotic_basis_bounded_to_basis`
  补入 [0,N] 会把界放大 2(N+1)，无法无损传递）。
-/

namespace ErdosTuran

/-- 无序覆盖 ⇒ 有序覆盖：取无序表示对 (a, n-a) 的两个有序分量。 -/
lemma isBasis_to_isBasisInf {A : Set ℕ} (hA : IsBasis A) : IsBasisInf A := by
  intro n
  have hn : 1 ≤ repCount A n := hA n
  unfold repCount at hn
  have hpos : 0 < ((Finset.range (n + 1)).filter
      (fun a => a ∈ A ∧ n - a ∈ A ∧ a ≤ n - a)).card := by omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_range] at ha
  rcases ha with ⟨ha_lt, haA, hnaA, hale⟩
  refine ⟨a, haA, n - a, hnaA, ?_⟩
  have ha_le_n : a ≤ n := Nat.lt_succ_iff.mp ha_lt
  omega

/-- 构造性截断：任意有序基 P，存在 n₀ ≤ 70 使 6 ≤ repCountOrdered P n₀。
    这是 `rhoVal_le_sInf_of_basis` 证明的"提取 witness"版本：不取 ℕ∞ 上确界，
    直接把达到 rhoOf F 70 的 n₀ 暴露出来。 -/
lemma exists_repCountOrdered_ge_six_le_70 {P : Set ℕ} (hP : IsBasisInf P) :
    ∃ n ≤ 70, 6 ≤ repCountOrdered P n := by
  let F : Finset ℕ := (Finset.range 71).filter (fun a => a ∈ P)
  have hF_basis : IsBasisFinset F 70 := by
    constructor
    · intro a ha
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
    · intro n hn
      rcases hP n with ⟨p, hpP, q, hqP, hpq⟩
      have hnp : n - p = q := by omega
      have hc : ∀ a ≤ n, (a ∈ (↑F : Set ℕ)) = (a ∈ P) := by
        intro a hale
        apply propext
        constructor
        · intro ha
          exact (Finset.mem_filter.mp ha).2
        · intro ha
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ha⟩
      have hrep_congr := repCountOrdered_congr_on hc (n := n)
      rw [← repCountOrdered_eq_repPairs, hrep_congr]
      unfold repCountOrdered
      apply Finset.card_pos.mpr
      refine ⟨p, ?_⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (by omega)), hpP, ?_⟩
      rw [hnp]
      exact hqP
  have hrho_le_rhoOf : rhoVal 70 ≤ rhoOf F 70 := rhoVal_le_rhoOf hF_basis
  obtain ⟨n₀, hn₀mem, hsup⟩ := Finset.exists_mem_eq_sup
    (Finset.range 71) ⟨0, Finset.mem_range.mpr (by decide)⟩ (fun n => repPairs F n)
  have hn₀le : n₀ ≤ 70 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn₀mem)
  have hc : ∀ a ≤ n₀, (a ∈ (↑F : Set ℕ)) = (a ∈ P) := by
    intro a hale
    apply propext
    constructor
    · intro ha
      exact (Finset.mem_filter.mp ha).2
    · intro ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ha⟩
  have hrepF : repPairs F n₀ = repCountOrdered P n₀ := by
    rw [← repCountOrdered_eq_repPairs]
    exact repCountOrdered_congr_on hc (n := n₀)
  have hrhoOf_eq : rhoOf F 70 = repCountOrdered P n₀ := by
    unfold rhoOf
    rw [hsup]
    exact hrepF
  refine ⟨n₀, hn₀le, ?_⟩
  rw [← hrhoOf_eq]
  exact rho_70_ge_six.trans hrho_le_rhoOf

/-- **主定理对象的首个非平凡下界（构造性）**：任意无序二阶基 A，
    存在 n ≤ 70 使 3 ≤ repCount A n。 -/
theorem basis_exists_repCount_ge_three (A : Set ℕ) (hA : IsBasis A) :
    ∃ n ≤ 70, 3 ≤ repCount A n := by
  have hAinf : IsBasisInf A := isBasis_to_isBasisInf hA
  obtain ⟨n, hnle, hn⟩ := exists_repCountOrdered_ge_six_le_70 hAinf
  refine ⟨n, hnle, ?_⟩
  have hbridge : repCountOrdered A n ≤ 2 * repCount A n :=
    repCountOrdered_le_two_mul_repCount A n
  omega

/-- 推论：M ≤ 2 的无序二阶基不可能存在。 -/
theorem basis_not_bounded_by_two (A : Set ℕ) (hA : IsBasis A) :
    ¬ (∀ n, repCount A n ≤ 2) := by
  obtain ⟨n, _, hn⟩ := basis_exists_repCount_ge_three A hA
  intro h
  have := h n
  omega

/-- 推论（M=1 特例）：唯一表示的无序二阶基不可能存在。 -/
theorem no_unique_representation_basis (A : Set ℕ) (hA : IsBasis A) :
    ¬ (∀ n, repCount A n = 1) := by
  obtain ⟨n, _, hn⟩ := basis_exists_repCount_ge_three A hA
  intro h
  have := h n
  omega

end ErdosTuran