import Mathlib
import ErdosTuran.Theorem57

noncomputable section
open Classical
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

/-!
# Grekos et al. 2003, Theorem 5.7 (τ 版本): τ(xy+x+y) ≤ α(x)τ(y)

本文件在 Theorem57（ρ 版本，第七/八轮）之上形式化 Theorem 5.7 的第二个结论：
- Prop 5.6(3)（Lemma 5.5(2)）：`s(A+d*B) ≤ α(A,d−1)·s(B)`，s 为表示函数上确界；
- **Theorem 5.7(2)**：`tauVal(xy+x+y) ≤ alphaVal x · tauVal y`；
- Remark 5.10（a=3，τ 版本）：`tauVal(3x+2) ≤ 2·tauVal x`。

## 有限集框架的合法性（关键论证）

论文 τ(x)=min_{P∈B(x)} s(P)，其中 s(P)=sup_n r(P,n)∈ℕ∪{∞}，B(x) 允许无限集 P。
但极小值总可由**有限集**达到：若 P 覆盖 [0,x]，令 P'=P∩[0,x]，则
1. P' 仍覆盖 [0,x]：n≤x 的任一表示 n=p+q 有 p,q≤n≤x，故 p,q∈P'；
2. r(P',n) ≤ r(P,n) 逐点（P'⊆P），故 s(P')≤s(P)。

于是 τ(x)=min over finite P∈B(x) of s(P)，且对有限 P⊆[0,x] 有 s(P)=rhoOf P (2x)（有限值）。
因此本文件把 τ 实现为有限集框架内的 `tauVal`（Nat.find 取极小），与论文 τ **相等**。
`tauVal` 的递推结构与论文 τ 完全相同，故 Theorem 5.7(2) / Remark 5.10(τ) 均为论文结果的独立形式化。

**逻辑地位**：论文已知结果的独立形式化，非新数学，不证明/证伪 Erdős–Turán 猜想。
-/

namespace ErdosTuran

/-- 有限集 P 的表示函数上确界 s(P)=sup_n r(P,n)（有限集上为有限值）。
    因 P⊆[0,P.sup id]，n>2·sup P 时 r(P,n)=0，故截断到 [0,2·sup P] 即为全局上确界。 -/
def sOf (P : Finset ℕ) : ℕ :=
  (Finset.range (P.sup id + P.sup id + 1)).sup (fun n => repPairs P n)

/-- 对任意 n，r(P,n) ≤ sOf P（含 n>2·sup P 时 r=0 的情形）。 -/
lemma repPairs_le_sOf (P : Finset ℕ) (n : ℕ) : repPairs P n ≤ sOf P := by
  unfold sOf
  by_cases hn : n ≤ P.sup id + P.sup id
  · exact Finset.le_sup (f := fun n => repPairs P n)
      (Finset.mem_range.mpr (by omega))
  · have hzero : repPairs P n = 0 := by
      unfold repPairs
      apply Finset.card_eq_zero.mpr
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨p, hp⟩
      rw [mem_repPairsSet] at hp
      rcases hp with ⟨hp1, hp2, hsum⟩
      have hp1le : p.1 ≤ P.sup id := Finset.le_sup (f := id) hp1
      have hp2le : p.2 ≤ P.sup id := Finset.le_sup (f := id) hp2
      omega
    rw [hzero]
    exact Nat.zero_le _

/-- **Prop 5.6(3) / Lemma 5.5(2)**：d>0 且 A 元素 <d 时，
    s(A+d*B) ≤ alphaOf A (d−1) · s(B)。 -/
lemma sOf_mixRadix_le {A B : Finset ℕ} {d : ℕ} (hd : 0 < d)
    (hA : ∀ a ∈ A, a < d) :
    sOf (mixRadix A B d) ≤ alphaOf A (d - 1) * sOf B := by
  unfold sOf
  apply Finset.sup_le
  intro n hn
  let q := n / d
  let e := n % d
  have he : e < d := Nat.mod_lt n hd
  have hn_eq : n = d * q + e := by
    dsimp [q, e]
    exact (Nat.div_add_mod n d).symm
  by_cases hq0 : q = 0
  · have hn_lt_d : n < d := by
      dsimp [q] at hq0
      by_contra hnot
      have hd_le_n : d ≤ n := le_of_not_gt hnot
      have hpos : 1 ≤ n / d := Nat.succ_le_of_lt (Nat.div_pos hd_le_n hd)
      omega
    have hrep : repPairs (mixRadix A B d) n = repPairs A n * repPairs B 0 :=
      repPairs_mixRadix_q0 hd hA hn_lt_d
    have hA_bound : repPairs A n ≤ alphaOf A (d - 1) := by
      have h := alphaOf_spec A (d - 1) n (by omega)
      exact le_trans (Nat.le_add_right _ _) h
    have hB_bound : repPairs B 0 ≤ sOf B := repPairs_le_sOf B 0
    rw [hrep]
    exact Nat.mul_le_mul hA_bound hB_bound
  · have hqpos : 1 ≤ q := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hq0)
    have he_le : e ≤ d - 1 := Nat.le_pred_of_lt he
    have hB_q : repPairs B q ≤ sOf B := repPairs_le_sOf B q
    have hB_q1 : repPairs B (q - 1) ≤ sOf B := repPairs_le_sOf B (q - 1)
    have hA_alpha : repPairs A e + repPairs A (d + e) ≤ alphaOf A (d - 1) := by
      have h := alphaOf_spec A (d - 1) e he_le
      have heq : e + (d - 1) + 1 = d + e := by omega
      rwa [heq] at h
    rw [hn_eq, repPairs_mixRadix hd hA hqpos he]
    calc
      repPairs A e * repPairs B q + repPairs A (d + e) * repPairs B (q - 1)
          ≤ repPairs A e * sOf B + repPairs A (d + e) * sOf B :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hB_q) (Nat.mul_le_mul_left _ hB_q1)
      _ = (repPairs A e + repPairs A (d + e)) * sOf B := by ring
      _ ≤ alphaOf A (d - 1) * sOf B := Nat.mul_le_mul_right _ hA_alpha

/-- s(P) 对 P∈B(x) 等于 rhoOf P (2x)（论文 τ 的有限值实现）。 -/
lemma sOf_eq_rhoOf_two_mul {P : Finset ℕ} {x : ℕ} (hP : ∀ a ∈ P, a ≤ x) :
    sOf P = rhoOf P (2 * x) := by
  unfold sOf rhoOf
  apply le_antisymm
  · apply Finset.sup_le
    intro n hn
    have hn_le : n ≤ 2 * x := by
      have hn' : n < P.sup id + P.sup id + 1 := Finset.mem_range.mp hn
      have hsup : P.sup id ≤ x := by
        apply Finset.sup_le
        intro a ha
        exact hP a ha
      omega
    exact Finset.le_sup (f := fun n => repPairs P n)
      (Finset.mem_range.mpr (by omega))
  · apply Finset.sup_le
    intro n hn
    have hn_le_x2 : n ≤ 2 * x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    by_cases hn_le_sup : n ≤ P.sup id + P.sup id
    · exact Finset.le_sup (f := fun n => repPairs P n)
        (Finset.mem_range.mpr (by omega))
    · have hzero : repPairs P n = 0 := by
        unfold repPairs
        apply Finset.card_eq_zero.mpr
        apply Finset.not_nonempty_iff_eq_empty.mp
        rintro ⟨p, hp⟩
        rw [mem_repPairsSet] at hp
        rcases hp with ⟨hp1, hp2, hsum⟩
        have hp1le : p.1 ≤ P.sup id := Finset.le_sup (f := id) hp1
        have hp2le : p.2 ≤ P.sup id := Finset.le_sup (f := id) hp2
        omega
      rw [hzero]
      exact Nat.zero_le _

/-- τ 的存在性：P=[0,x] 是 [0,x] 的基。 -/
lemma exists_tau (x : ℕ) : ∃ K : ℕ, ∃ P : Finset ℕ, IsBasisFinset P x ∧ sOf P ≤ K := by
  refine ⟨sOf (Finset.range (x + 1)), Finset.range (x + 1), ?_, le_rfl⟩
  constructor
  · intro a ha
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  · intro n hn
    unfold repPairs
    apply Finset.card_pos.mpr
    refine ⟨(0, n), ?_⟩
    rw [mem_repPairsSet]
    constructor
    · simp [Finset.mem_range]
    · constructor
      · simp [Finset.mem_range, Nat.lt_succ_iff.mpr hn]
      · simp

/-- **τ(x) = min_{P∈B(x)} s(P)**（有限集实现，等于论文 τ）。 -/
noncomputable def tauVal (x : ℕ) : ℕ := Nat.find (exists_tau x)

lemma tauVal_spec_basis (x : ℕ) : ∃ P : Finset ℕ, IsBasisFinset P x ∧ sOf P ≤ tauVal x := by
  simpa [tauVal] using (Nat.find_spec (exists_tau x))

/-- IsBasisFinset P x ⇒ tauVal x ≤ sOf P（τ 是极小值）。 -/
lemma tauVal_le_sOf {P : Finset ℕ} {x : ℕ} (hP : IsBasisFinset P x) : tauVal x ≤ sOf P := by
  apply Nat.find_min' (exists_tau x)
  exact ⟨P, hP, le_rfl⟩

/-- **Theorem 5.7(2)**：∀x y, tauVal (xy+x+y) ≤ alphaVal x · tauVal y。 -/
theorem theorem_5_7_tau (x y : ℕ) : tauVal (x * y + x + y) ≤ alphaVal x * tauVal y := by
  obtain ⟨A, hA_basis, hA_alpha⟩ := alphaVal_spec x
  obtain ⟨B, hB_basis, hB_tau⟩ := tauVal_spec_basis y
  let z := x * y + x + y
  let d := x + 1
  have hdpos : 0 < d := by omega
  have hA_lt : ∀ a ∈ A, a < d := by
    intro a ha
    have := hA_basis.1 a ha
    omega
  have hC_basis : IsBasisFinset (mixRadix A B d) z :=
    isBasis_mixRadix rfl rfl hA_basis hB_basis
  have hC_s : sOf (mixRadix A B d) ≤ alphaOf A x * sOf B := by
    simpa [d, Nat.succ_eq_add_one] using
      (sOf_mixRadix_le (A := A) (B := B) (d := d) hdpos hA_lt)
  calc
    tauVal z ≤ sOf (mixRadix A B d) := tauVal_le_sOf hC_basis
    _ ≤ alphaOf A x * sOf B := hC_s
    _ ≤ alphaVal x * tauVal y := Nat.mul_le_mul hA_alpha hB_tau

/-- **Remark 5.10（a=3，τ 版本）**：∀x, tauVal (3x+2) ≤ 2·tauVal x。 -/
theorem tau_three_mul_two (x : ℕ) : tauVal (3 * x + 2) ≤ 2 * tauVal x := by
  have h57 := theorem_5_7_tau 2 x
  have hz : 2 * x + 2 + x = 3 * x + 2 := by ring
  rw [hz] at h57
  exact le_trans h57 (Nat.mul_le_mul_right _ alphaVal_two_le)

end ErdosTuran
