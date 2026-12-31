import ErdosTuran.MixRadix
import Mathlib.Tactic.IntervalCases

noncomputable section
open Classical
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

/-!
# Grekos et al. 2003, Theorem 5.7 (ρ 版本): ρ(xy+x+y) ≤ α(x)ρ(y)

本文件在已证 Lemma 5.4 (`repPairs_mixRadix`) 之上形式化论文 §5 的递归上界链：
- `alphaOf P x = max_{n≤x} (r(P,n)+r(P,n+x+1))`，`alphaVal x = min_{P∈B(x)} alphaOf P x`；
- Lemma 5.5(1)：`rhoOf (A+d*B) z ≤ alphaOf A (d-1) * rhoOf B (z/d)`；
- Lemma 5.6(1)：`A∈B(x), B∈B(y) ⇒ C=A+(x+1)*B ∈ B(xy+x+y)`；
- **Theorem 5.7(1)**：`rhoVal (xy+x+y) ≤ alphaVal x * rhoVal y`；
- 推论 5.10（a=3）：`rhoVal (3x+2) ≤ 2·rhoVal x`。

全部在 ℕ₀ 有序表示约定下。`rhoVal` 复用 `Rho.lean`（等价于论文 ρ(x)）。
**逻辑地位**：论文已知结果的独立形式化，非新数学，不证明/证伪 Erdős–Turán 猜想。
-/

namespace ErdosTuran

/-- 有限集 P 是 [0,x] 的基（论文 B(x)）：P⊆[0,x] 且每个 n≤x 有表示。 -/
def IsBasisFinset (P : Finset ℕ) (x : ℕ) : Prop :=
  (∀ a ∈ P, a ≤ x) ∧ (∀ n ≤ x, 1 ≤ repPairs P n)

/-- ρ(P,x) = max_{n≤x} r(P,n)（论文记号，有序表示）。 -/
def rhoOf (P : Finset ℕ) (x : ℕ) : ℕ :=
  (Finset.range (x + 1)).sup (fun n => repPairs P n)

lemma rhoOf_spec (P : Finset ℕ) (x n : ℕ) (hn : n ≤ x) : repPairs P n ≤ rhoOf P x := by
  unfold rhoOf
  exact Finset.le_sup (f := fun n => repPairs P n)
    (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hn))

/-- α(P,x) = max_{n≤x} (r(P,n)+r(P,n+x+1))（论文 §3.6）。 -/
def alphaOf (P : Finset ℕ) (x : ℕ) : ℕ :=
  (Finset.range (x + 1)).sup (fun n => repPairs P n + repPairs P (n + x + 1))

lemma alphaOf_spec (P : Finset ℕ) (x n : ℕ) (hn : n ≤ x) :
    repPairs P n + repPairs P (n + x + 1) ≤ alphaOf P x := by
  unfold alphaOf
  exact Finset.le_sup (f := fun n => repPairs P n + repPairs P (n + x + 1))
    (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hn))

/-- α 的存在性：P=[0,x] 是 [0,x] 的基（用 0+n 覆盖）。 -/
lemma exists_alpha (x : ℕ) : ∃ K : ℕ, ∃ P : Finset ℕ, IsBasisFinset P x ∧ alphaOf P x ≤ K := by
  refine ⟨alphaOf (Finset.range (x + 1)) x, Finset.range (x + 1), ?_, le_rfl⟩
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

/-- α(x) = min_{P∈B(x)} α(P,x)（论文 §3.6）。 -/
noncomputable def alphaVal (x : ℕ) : ℕ := Nat.find (exists_alpha x)

lemma alphaVal_spec (x : ℕ) : ∃ P : Finset ℕ, IsBasisFinset P x ∧ alphaOf P x ≤ alphaVal x := by
  simpa [alphaVal] using (Nat.find_spec (exists_alpha x))

/-- 桥接：IsBasisFinset P x ⇒ rhoVal x ≤ rhoOf P x（rhoVal 是最小值）。 -/
lemma rhoVal_le_rhoOf {P : Finset ℕ} {x : ℕ} (hP : IsBasisFinset P x) : rhoVal x ≤ rhoOf P x := by
  apply rhoVal_le
  constructor
  · exact hP.1
  · intro n hn
    constructor
    · rw [repCountOrdered_eq_repPairs]
      exact hP.2 n hn
    · rw [repCountOrdered_eq_repPairs]
      exact rhoOf_spec P x n hn

/-- 桥接：rhoVal 的见证给出 IsBasisFinset 且 rhoOf ≤ rhoVal。 -/
lemma rhoVal_spec_basis (x : ℕ) : ∃ P : Finset ℕ, IsBasisFinset P x ∧ rhoOf P x ≤ rhoVal x := by
  obtain ⟨P, hP⟩ := rhoVal_spec x
  refine ⟨P, ?_, ?_⟩
  · constructor
    · exact hP.1
    · intro n hn
      have h := (hP.2 n hn).1
      rwa [repCountOrdered_eq_repPairs] at h
  · unfold rhoOf
    apply Finset.sup_le
    intro n hn
    have hn_le : n ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have h := (hP.2 n hn_le).2
    rwa [repCountOrdered_eq_repPairs] at h

/-- q=0 特例：n<d 时 r(C,n)=r(A,n)·r(B,0)。用 branch1_card + filter 全覆盖。 -/
lemma repPairs_mixRadix_q0 {A B : Finset ℕ} {d n : ℕ} (hd : 0 < d)
    (hA : ∀ a ∈ A, a < d) (hn : n < d) :
    repPairs (mixRadix A B d) n = repPairs A n * repPairs B 0 := by
  have hfilter : (repPairsSet (mixRadix A B d) n).filter
      (fun p : ℕ × ℕ => p.1 % d + p.2 % d = n) = repPairsSet (mixRadix A B d) n := by
    apply Finset.filter_eq_self.mpr
    intro p hp
    rw [mem_repPairsSet] at hp
    rcases hp with ⟨hc1, hc2, hsum⟩
    have hp1_lt : p.1 < d := by omega
    have hp2_lt : p.2 < d := by omega
    rw [Nat.mod_eq_of_lt hp1_lt, Nat.mod_eq_of_lt hp2_lt]
    exact hsum
  calc
    repPairs (mixRadix A B d) n = (repPairsSet (mixRadix A B d) n).card := rfl
    _ = ((repPairsSet (mixRadix A B d) n).filter
          (fun p : ℕ × ℕ => p.1 % d + p.2 % d = n)).card := by rw [hfilter]
    _ = repPairs A n * repPairs B 0 := by
      simpa using (branch1_card (A := A) (B := B) (d := d) (q := 0) (e := n) hd hA hn)

/-- **Lemma 5.5(1)**：z/d=y 时 rhoOf(A+d*B, z) ≤ alphaOf A (d-1) · rhoOf B y。 -/
lemma rhoOf_mixRadix_le {A B : Finset ℕ} {d z y : ℕ} (hd : 0 < d)
    (hA : ∀ a ∈ A, a < d) (hzdiv : z / d = y) :
    rhoOf (mixRadix A B d) z ≤ alphaOf A (d - 1) * rhoOf B y := by
  unfold rhoOf
  apply Finset.sup_le
  intro n hn
  have hn_le_z : n ≤ z := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hq_le_y : n / d ≤ y := by
    rw [← hzdiv]
    exact Nat.div_le_div_right hn_le_z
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
    have hB_bound : repPairs B 0 ≤ rhoOf B y := rhoOf_spec B y 0 (by omega)
    rw [hrep]
    exact Nat.mul_le_mul hA_bound hB_bound
  · have hqpos : 1 ≤ q := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hq0)
    have he_le : e ≤ d - 1 := Nat.le_pred_of_lt he
    have hB_q : repPairs B q ≤ rhoOf B y := rhoOf_spec B y q hq_le_y
    have hB_q1 : repPairs B (q - 1) ≤ rhoOf B y := rhoOf_spec B y (q - 1) (by omega)
    have hA_alpha : repPairs A e + repPairs A (d + e) ≤ alphaOf A (d - 1) := by
      have h := alphaOf_spec A (d - 1) e he_le
      have heq : e + (d - 1) + 1 = d + e := by omega
      rwa [heq] at h
    rw [hn_eq, repPairs_mixRadix hd hA hqpos he]
    calc
      repPairs A e * repPairs B q + repPairs A (d + e) * repPairs B (q - 1)
          ≤ repPairs A e * rhoOf B y + repPairs A (d + e) * rhoOf B y :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hB_q) (Nat.mul_le_mul_left _ hB_q1)
      _ = (repPairs A e + repPairs A (d + e)) * rhoOf B y := by ring
      _ ≤ alphaOf A (d - 1) * rhoOf B y := Nat.mul_le_mul_right _ hA_alpha

/-- **Lemma 5.6(1)**：A∈B(x), B∈B(y), d=x+1, z=xy+x+y ⇒ C=A+d*B∈B(z)。 -/
lemma isBasis_mixRadix {A B : Finset ℕ} {x y z d : ℕ} (hd : d = x + 1)
    (hz : z = x * y + x + y) (hA : IsBasisFinset A x) (hB : IsBasisFinset B y) :
    IsBasisFinset (mixRadix A B d) z := by
  have hdpos : 0 < d := by omega
  have hA_lt : ∀ a ∈ A, a < d := by
    intro a ha
    have := hA.1 a ha
    omega
  constructor
  · intro c hc
    rw [mem_mixRadix] at hc
    rcases hc with ⟨a, ha, b, hb, hceq⟩
    have ha_le : a ≤ x := hA.1 a ha
    have hb_le : b ≤ y := hB.1 b hb
    have h1 : c ≤ x + d * y := by
      rw [← hceq]
      exact Nat.add_le_add ha_le (Nat.mul_le_mul_left d hb_le)
    rw [hd] at h1
    rw [hz]
    nlinarith
  · intro n hn_le_z
    let q := n / d
    let e := n % d
    have he : e < d := Nat.mod_lt n hdpos
    have hn_eq : n = d * q + e := by
      dsimp [q, e]
      exact (Nat.div_add_mod n d).symm
    have he_le_x : e ≤ x := by omega
    have hn_lt : n < d * (y + 1) := by
      rw [hd]
      nlinarith [hn_le_z, hz]
    have hq_lt : q < y + 1 := by
      dsimp [q]
      rw [Nat.div_lt_iff_lt_mul hdpos]
      rwa [Nat.mul_comm]
    have hq_le_y : q ≤ y := by omega
    by_cases hq0 : q = 0
    · have hn_lt_d : n < d := by
        dsimp [q] at hq0
        by_contra hnot
        have hd_le_n : d ≤ n := le_of_not_gt hnot
        have hpos : 1 ≤ n / d := Nat.succ_le_of_lt (Nat.div_pos hd_le_n hdpos)
        omega
      have hrep : repPairs (mixRadix A B d) n = repPairs A n * repPairs B 0 :=
        repPairs_mixRadix_q0 hdpos hA_lt hn_lt_d
      have hApos : 1 ≤ repPairs A n := hA.2 n (by omega)
      have hB0pos : 1 ≤ repPairs B 0 := hB.2 0 (by omega)
      rw [hrep]
      exact Nat.mul_pos hApos hB0pos
    · have hqpos : 1 ≤ q := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hq0)
      have hApos : 1 ≤ repPairs A e := hA.2 e he_le_x
      have hBpos : 1 ≤ repPairs B q := hB.2 q hq_le_y
      rw [hn_eq, repPairs_mixRadix hdpos hA_lt hqpos he]
      exact le_trans (Nat.mul_pos hApos hBpos) (Nat.le_add_right _ _)

/-- **Theorem 5.7(1)**：∀x y, rhoVal (xy+x+y) ≤ alphaVal x · rhoVal y。 -/
theorem theorem_5_7 (x y : ℕ) : rhoVal (x * y + x + y) ≤ alphaVal x * rhoVal y := by
  obtain ⟨A, hA_basis, hA_alpha⟩ := alphaVal_spec x
  obtain ⟨B, hB_basis, hB_rho⟩ := rhoVal_spec_basis y
  let z := x * y + x + y
  let d := x + 1
  have hd : d = x + 1 := rfl
  have hz : z = x * y + x + y := rfl
  have hdpos : 0 < d := by omega
  have hA_lt : ∀ a ∈ A, a < d := by
    intro a ha
    have := hA_basis.1 a ha
    omega
  have hC_basis : IsBasisFinset (mixRadix A B d) z :=
    isBasis_mixRadix hd hz hA_basis hB_basis
  have hzdiv : z / d = y := by
    dsimp [z, d]
    have hzform : x * y + x + y = x + y * (x + 1) := by ring
    rw [hzform]
    rw [Nat.add_mul_div_right _ _ (Nat.succ_pos x)]
    rw [Nat.div_eq_of_lt (Nat.lt_succ_self x)]
    simp
  have hC_rho : rhoOf (mixRadix A B d) z ≤ alphaOf A x * rhoOf B y := by
    simpa [d, Nat.succ_eq_add_one] using
      (rhoOf_mixRadix_le (A := A) (B := B) (d := d) (z := z) (y := y) hdpos hA_lt hzdiv)
  calc
    rhoVal z ≤ rhoOf (mixRadix A B d) z := rhoVal_le_rhoOf hC_basis
    _ ≤ alphaOf A x * rhoOf B y := hC_rho
    _ ≤ alphaVal x * rhoVal y := Nat.mul_le_mul hA_alpha hB_rho

/-- 推论 5.10（a=3）：alphaVal 2 ≤ 2（由 P={0,1} 见证）。 -/
lemma alphaVal_two_le : alphaVal 2 ≤ 2 := by
  have hP : IsBasisFinset ({0, 1} : Finset ℕ) 2 := by
    constructor
    · intro a ha
      simp at ha
      omega
    · intro n hn
      interval_cases n <;> native_decide
  have hspec : alphaOf ({0, 1} : Finset ℕ) 2 ≤ 2 := by native_decide
  exact Nat.find_min' (exists_alpha 2) ⟨{0, 1}, hP, hspec⟩

/-- **推论 5.10（a=3）**：∀x, rhoVal (3x+2) ≤ 2·rhoVal x。 -/
theorem rho_three_mul_two (x : ℕ) : rhoVal (3 * x + 2) ≤ 2 * rhoVal x := by
  have h57 := theorem_5_7 2 x
  have hz : 2 * x + 2 + x = 3 * x + 2 := by ring
  rw [hz] at h57
  exact le_trans h57 (Nat.mul_le_mul_right _ alphaVal_two_le)

end ErdosTuran