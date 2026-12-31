import ErdosTuran.Rho
import Mathlib.Tactic.Linarith

noncomputable section
open Classical
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

/-!
# 混合基数构造：Grekos et al. 2003 Lemma 5.4 / Theorem 5.7

本文件形式化论文 §5 的核心代数工具（此前从未被形式化）：
- `mixRadix A B d = A + d*B`，当 d > max A 时每个元素有唯一分解 a + d*b；
- **Lemma 5.4**：有序表示数 r(C, dq+e) = r(A,e)r(B,q) + r(A,d+e)r(B,q−1)（q≥1）；
- 后续可推出 Theorem 5.7 的递归上界 ρ(xy+x+y) ≤ α(x)ρ(y) 及 ρ(3x+2)≤2ρ(x)。

逻辑地位：这是已知文献结果（Grekos–Haddad–Helou–Pihko 2003）的独立形式化，
非新数学，也不证明猜想。定义域 ℕ₀，有序表示数约定与 `repCountOrdered` 一致。
-/

namespace ErdosTuran

/-- 有序表示对的底层 finset（有限集版）。 -/
def repPairsSet (A : Finset ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (A.product A).filter (fun p : ℕ × ℕ => p.1 + p.2 = n)

/-- 有序表示对计数（有限集版）：#{(a,b) ∈ A×A : a+b=n}。 -/
def repPairs (A : Finset ℕ) (n : ℕ) : ℕ :=
  (repPairsSet A n).card

lemma mem_repPairsSet {A : Finset ℕ} {n : ℕ} {p : ℕ × ℕ} :
    p ∈ repPairsSet A n ↔ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = n := by
  simp [repPairsSet, and_assoc]

/-- repCountOrdered(↑A) n = repPairs A n：a ↦ (a, n−a) 是双射。 -/
lemma repCountOrdered_eq_repPairs (A : Finset ℕ) (n : ℕ) :
    repCountOrdered (↑A : Set ℕ) n = repPairs A n := by
  unfold repPairs repCountOrdered
  apply Finset.card_bij' (fun a _ => (a, n - a)) (fun p _ => p.1)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    rcases ha with ⟨har, haA, hnaA⟩
    have ha_le : a ≤ n := Nat.lt_succ_iff.mp har
    rw [mem_repPairsSet]
    exact ⟨haA, hnaA, Nat.add_sub_of_le ha_le⟩
  · intro p hp
    rw [mem_repPairsSet] at hp
    rcases hp with ⟨hp1, hp2, hsum⟩
    have hp1le : p.1 ≤ n := by omega
    have hsub : n - p.1 = p.2 := by omega
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_iff.mpr hp1le, hp1, by simpa [hsub] using hp2⟩
  · intro a ha
    rfl
  · intro p hp
    rw [mem_repPairsSet] at hp
    rcases hp with ⟨hp1, hp2, hsum⟩
    apply Prod.ext
    · rfl
    · omega

/-- 混合基数构造 C = A + d*B = {a + d*b : a∈A, b∈B}。 -/
def mixRadix (A B : Finset ℕ) (d : ℕ) : Finset ℕ :=
  (A.product B).image (fun p : ℕ × ℕ => p.1 + d * p.2)

lemma mem_mixRadix {A B : Finset ℕ} {d c : ℕ} :
    c ∈ mixRadix A B d ↔ ∃ a ∈ A, ∃ b ∈ B, a + d * b = c := by
  rw [mixRadix, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, hpEq⟩
    have hpA : p.1 ∈ A ∧ p.2 ∈ B := by simpa using hp
    exact ⟨p.1, hpA.1, p.2, hpA.2, hpEq⟩
  · rintro ⟨a, ha, b, hb, hEq⟩
    exact ⟨(a, b), by simp [ha, hb], hEq⟩

/-- 核心分岔引理：若 d>0, e<d, a₁,a₂<d 且 (a₁+d b₁)+(a₂+d b₂)=dq+e，
    则 a₁+a₂=e 且 b₁+b₂=q，或 a₁+a₂=d+e 且 b₁+b₂=q−1。 -/
lemma sum_mod_case {d q e a1 a2 b1 b2 : ℕ} (hd : 0 < d) (he : e < d)
    (ha1 : a1 < d) (ha2 : a2 < d)
    (h : (a1 + d * b1) + (a2 + d * b2) = d * q + e) :
    (a1 + a2 = e ∧ b1 + b2 = q) ∨ (a1 + a2 = d + e ∧ b1 + b2 = q - 1) := by
  have hs : a1 + a2 + d * (b1 + b2) = d * q + e := by
    rw [Nat.mul_add]
    omega
  have hmod : (a1 + a2) % d = e := by
    have h1 := congrArg (fun x : ℕ => x % d) hs
    simpa [Nat.add_mod, Nat.mul_mod_left, Nat.mod_eq_of_lt he] using h1
  have hsum_lt : a1 + a2 < 2 * d := by nlinarith
  by_cases hlt : a1 + a2 < d
  · have ha_sum : a1 + a2 = e := by
      rw [Nat.mod_eq_of_lt hlt] at hmod
      exact hmod
    left
    constructor
    · exact ha_sum
    · have hmul : d * (b1 + b2) = d * q := by omega
      exact Nat.eq_of_mul_eq_mul_left hd hmul
  · have hge : d ≤ a1 + a2 := le_of_not_gt hlt
    let t := a1 + a2 - d
    have ht_lt : t < d := by omega
    have ht_eq : t = e := by
      have hmod2 : (a1 + a2) % d = (a1 + a2 - d) % d := by
        rw [Nat.mod_eq_sub_mod hge]
      rw [hmod, Nat.mod_eq_of_lt ht_lt] at hmod2
      exact hmod2.symm
    right
    constructor
    · dsimp [t] at ht_eq
      omega
    · have ha_sum : a1 + a2 = d + e := by
        dsimp [t] at ht_eq
        omega
      have hmul' : d + d * (b1 + b2) = d * q := by omega
      have hmul : d * (1 + (b1 + b2)) = d * q := by
        rw [Nat.mul_add, Nat.mul_one]
        exact hmul'
      have hq : 1 + (b1 + b2) = q := Nat.eq_of_mul_eq_mul_left hd hmul
      omega

/-- 唯一分解：若 A 的每个元素 < d 且 c = a + d*b（a∈A, b∈B），
    则 a = c % d 且 b = c / d（因此分解唯一）。 -/
lemma mixRadix_decomp {A B : Finset ℕ} {d c : ℕ} (hd : 0 < d)
    (hA : ∀ a ∈ A, a < d) {a b : ℕ} (ha : a ∈ A) (hb : b ∈ B)
    (hc : c = a + d * b) : c % d = a ∧ c / d = b := by
  have ha_lt : a < d := hA a ha
  constructor
  · rw [hc, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
    exact Nat.mod_eq_of_lt ha_lt
  · rw [hc]
    have hcomm : b * d = d * b := Nat.mul_comm b d
    have hlow : b * d ≤ a + d * b := by omega
    have hhigh : a + d * b < (b + 1) * d := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    exact Nat.div_eq_of_lt_le hlow hhigh

/-- 分解的唯一性：两个分解给出相同的 a,b。 -/
lemma mixRadix_decomp_unique {A B : Finset ℕ} {d c : ℕ} (hd : 0 < d)
    (hA : ∀ a ∈ A, a < d)
    {a1 b1 a2 b2 : ℕ} (ha1 : a1 ∈ A) (hb1 : b1 ∈ B) (hc1 : c = a1 + d * b1)
    (ha2 : a2 ∈ A) (hb2 : b2 ∈ B) (hc2 : c = a2 + d * b2) :
    a1 = a2 ∧ b1 = b2 := by
  have h1 := mixRadix_decomp hd hA ha1 hb1 hc1
  have h2 := mixRadix_decomp hd hA ha2 hb2 hc2
  omega

/-- 把 C 中元素按 a₁+a₂=e 分成两支后的第一支双射计数。
    集合 S₁ = {(c1,c2) ∈ repPairsSet C (dq+e) : c1%d + c2%d = e}
    与 repPairsSet A e × repPairsSet B q 等势。 -/
lemma branch1_card {A B : Finset ℕ} {d q e : ℕ} (hd : 0 < d)
    (hA : ∀ a ∈ A, a < d) (he : e < d) :
    ((repPairsSet (mixRadix A B d) (d * q + e)).filter
      (fun p => p.1 % d + p.2 % d = e)).card =
      repPairs A e * repPairs B q := by
  let S := (repPairsSet (mixRadix A B d) (d * q + e)).filter
      (fun p => p.1 % d + p.2 % d = e)
  let P := (repPairsSet A e).product (repPairsSet B q)
  have hcard : S.card = P.card := by
    apply Finset.card_bij'
      (fun p _ => ((p.1 % d, p.2 % d), (p.1 / d, p.2 / d)))
      (fun y _ => (y.1.1 + d * y.2.1, y.1.2 + d * y.2.2))
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hpRep := mem_repPairsSet.mp hp'.1
      rcases hpRep with ⟨hc1, hc2, hsumc⟩
      rcases mem_mixRadix.mp hc1 with ⟨a1, ha1, b1, hb1, hc1eq⟩
      rcases mem_mixRadix.mp hc2 with ⟨a2, ha2, b2, hb2, hc2eq⟩
      have hd1 := mixRadix_decomp hd hA ha1 hb1 hc1eq.symm
      have hd2 := mixRadix_decomp hd hA ha2 hb2 hc2eq.symm
      have ha12 : a1 + a2 = e := by omega
      have hsum : (a1 + d*b1) + (a2 + d*b2) = d*q + e := by omega
      have hc := sum_mod_case hd he (hA a1 ha1) (hA a2 ha2) hsum
      have hb12 : b1 + b2 = q := by
        rcases hc with h | h
        · exact h.2
        · omega
      dsimp [P]
      apply Finset.mem_product.mpr
      constructor
      · rw [mem_repPairsSet]
        constructor
        · rw [hd1.1]; exact ha1
        · constructor
          · rw [hd2.1]; exact ha2
          · rw [hd1.1, hd2.1]; exact ha12
      · rw [mem_repPairsSet]
        constructor
        · rw [hd1.2]; exact hb1
        · constructor
          · rw [hd2.2]; exact hb2
          · rw [hd1.2, hd2.2]; exact hb12
    · intro y hy
      have hy' := Finset.mem_product.mp hy
      have hya := mem_repPairsSet.mp hy'.1
      have hyb := mem_repPairsSet.mp hy'.2
      rcases hya with ⟨ha1, ha2, ha12⟩
      rcases hyb with ⟨hb1, hb2, hb12⟩
      dsimp [S]
      apply Finset.mem_filter.mpr
      constructor
      · rw [mem_repPairsSet]
        constructor
        · apply mem_mixRadix.mpr
          exact ⟨y.1.1, ha1, y.2.1, hb1, rfl⟩
        · constructor
          · apply mem_mixRadix.mpr
            exact ⟨y.1.2, ha2, y.2.2, hb2, rfl⟩
          · calc
              (y.1.1 + d * y.2.1) + (y.1.2 + d * y.2.2)
                  = (y.1.1 + y.1.2) + d * (y.2.1 + y.2.2) := by ring
              _ = e + d * q := by rw [ha12, hb12]
              _ = d * q + e := by omega
      · have hmod1 : (y.1.1 + d * y.2.1) % d = y.1.1 := by
          rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
          exact Nat.mod_eq_of_lt (hA y.1.1 ha1)
        have hmod2 : (y.1.2 + d * y.2.2) % d = y.1.2 := by
          rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
          exact Nat.mod_eq_of_lt (hA y.1.2 ha2)
        rw [hmod1, hmod2]
        exact ha12
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hpRep := mem_repPairsSet.mp hp'.1
      rcases hpRep with ⟨hc1, hc2, hsumc⟩
      rcases mem_mixRadix.mp hc1 with ⟨a1, ha1, b1, hb1, hc1eq⟩
      rcases mem_mixRadix.mp hc2 with ⟨a2, ha2, b2, hb2, hc2eq⟩
      have hd1 := mixRadix_decomp hd hA ha1 hb1 hc1eq.symm
      have hd2 := mixRadix_decomp hd hA ha2 hb2 hc2eq.symm
      dsimp
      apply Prod.ext
      · rw [hd1.1, hd1.2, hc1eq]
      · rw [hd2.1, hd2.2, hc2eq]
    · intro y hy
      have hy' := Finset.mem_product.mp hy
      have hya := mem_repPairsSet.mp hy'.1
      have hyb := mem_repPairsSet.mp hy'.2
      rcases hya with ⟨ha1, ha2, ha12⟩
      rcases hyb with ⟨hb1, hb2, hb12⟩
      have hmod1 : (y.1.1 + d * y.2.1) % d = y.1.1 := by
        rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
        exact Nat.mod_eq_of_lt (hA y.1.1 ha1)
      have hmod2 : (y.1.2 + d * y.2.2) % d = y.1.2 := by
        rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
        exact Nat.mod_eq_of_lt (hA y.1.2 ha2)
      have hdiv1 : (y.1.1 + d * y.2.1) / d = y.2.1 := by
        have hlow : y.2.1 * d ≤ y.1.1 + d * y.2.1 := by
          rw [Nat.mul_comm y.2.1 d]
          exact Nat.le_add_left _ _
        have hhigh : y.1.1 + d * y.2.1 < (y.2.1 + 1) * d := by
          rw [Nat.add_mul, Nat.one_mul]
          have hc : y.2.1 * d = d * y.2.1 := Nat.mul_comm _ _
          rw [hc]
          have hy1lt : y.1.1 < d := hA y.1.1 ha1
          omega
        exact Nat.div_eq_of_lt_le hlow hhigh
      have hdiv2 : (y.1.2 + d * y.2.2) / d = y.2.2 := by
        have hlow : y.2.2 * d ≤ y.1.2 + d * y.2.2 := by
          rw [Nat.mul_comm y.2.2 d]
          exact Nat.le_add_left _ _
        have hhigh : y.1.2 + d * y.2.2 < (y.2.2 + 1) * d := by
          rw [Nat.add_mul, Nat.one_mul]
          have hc : y.2.2 * d = d * y.2.2 := Nat.mul_comm _ _
          rw [hc]
          have hy2lt : y.1.2 < d := hA y.1.2 ha2
          omega
        exact Nat.div_eq_of_lt_le hlow hhigh
      dsimp
      apply Prod.ext
      · apply Prod.ext
        · exact hmod1
        · exact hmod2
      · apply Prod.ext
        · exact hdiv1
        · exact hdiv2
  simpa [S, P, repPairs, Finset.card_product] using hcard

lemma branch2_card {A B : Finset ℕ} {d q e : ℕ} (hd : 0 < d)
    (hA : ∀ a ∈ A, a < d) (he : e < d) (hq : 1 ≤ q) :
    ((repPairsSet (mixRadix A B d) (d * q + e)).filter
      (fun p => p.1 % d + p.2 % d ≠ e)).card =
      repPairs A (d + e) * repPairs B (q - 1) := by
  let S := (repPairsSet (mixRadix A B d) (d * q + e)).filter
      (fun p => p.1 % d + p.2 % d ≠ e)
  let P := (repPairsSet A (d + e)).product (repPairsSet B (q - 1))
  have hcard : S.card = P.card := by
    apply Finset.card_bij'
      (fun p _ => ((p.1 % d, p.2 % d), (p.1 / d, p.2 / d)))
      (fun y _ => (y.1.1 + d * y.2.1, y.1.2 + d * y.2.2))
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hpRep := mem_repPairsSet.mp hp'.1
      rcases hpRep with ⟨hc1, hc2, hsumc⟩
      rcases mem_mixRadix.mp hc1 with ⟨a1, ha1, b1, hb1, hc1eq⟩
      rcases mem_mixRadix.mp hc2 with ⟨a2, ha2, b2, hb2, hc2eq⟩
      have hd1 := mixRadix_decomp hd hA ha1 hb1 hc1eq.symm
      have hd2 := mixRadix_decomp hd hA ha2 hb2 hc2eq.symm
      have hsum : (a1 + d*b1) + (a2 + d*b2) = d*q + e := by omega
      have hc := sum_mod_case hd he (hA a1 ha1) (hA a2 ha2) hsum
      have hmodsum : a1 + a2 ≠ e := by
        intro heq
        apply hp'.2
        rw [hd1.1, hd2.1]
        exact heq
      have ha12 : a1 + a2 = d + e := by
        rcases hc with hcase | hcase
        · exact False.elim (hmodsum hcase.1)
        · exact hcase.1
      have hb12 : b1 + b2 = q - 1 := by
        rcases hc with h | h
        · exact False.elim (hmodsum h.1)
        · exact h.2
      dsimp [P]
      apply Finset.mem_product.mpr
      constructor
      · rw [mem_repPairsSet]
        constructor
        · rw [hd1.1]; exact ha1
        · constructor
          · rw [hd2.1]; exact ha2
          · rw [hd1.1, hd2.1]; exact ha12
      · rw [mem_repPairsSet]
        constructor
        · rw [hd1.2]; exact hb1
        · constructor
          · rw [hd2.2]; exact hb2
          · rw [hd1.2, hd2.2]; exact hb12
    · intro y hy
      have hy' := Finset.mem_product.mp hy
      have hya := mem_repPairsSet.mp hy'.1
      have hyb := mem_repPairsSet.mp hy'.2
      rcases hya with ⟨ha1, ha2, ha12⟩
      rcases hyb with ⟨hb1, hb2, hb12⟩
      dsimp [S]
      apply Finset.mem_filter.mpr
      constructor
      · rw [mem_repPairsSet]
        constructor
        · apply mem_mixRadix.mpr
          exact ⟨y.1.1, ha1, y.2.1, hb1, rfl⟩
        · constructor
          · apply mem_mixRadix.mpr
            exact ⟨y.1.2, ha2, y.2.2, hb2, rfl⟩
          · calc
              (y.1.1 + d * y.2.1) + (y.1.2 + d * y.2.2)
                  = (y.1.1 + y.1.2) + d * (y.2.1 + y.2.2) := by ring
              _ = (d + e) + d * (q - 1) := by rw [ha12, hb12]
              _ = d * q + e := by
                have hq' : q - 1 + 1 = q := Nat.sub_add_cancel hq
                nlinarith
      · have hmod1 : (y.1.1 + d * y.2.1) % d = y.1.1 := by
          rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
          exact Nat.mod_eq_of_lt (hA y.1.1 ha1)
        have hmod2 : (y.1.2 + d * y.2.2) % d = y.1.2 := by
          rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
          exact Nat.mod_eq_of_lt (hA y.1.2 ha2)
        rw [hmod1, hmod2]
        omega
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hpRep := mem_repPairsSet.mp hp'.1
      rcases hpRep with ⟨hc1, hc2, hsumc⟩
      rcases mem_mixRadix.mp hc1 with ⟨a1, ha1, b1, hb1, hc1eq⟩
      rcases mem_mixRadix.mp hc2 with ⟨a2, ha2, b2, hb2, hc2eq⟩
      have hd1 := mixRadix_decomp hd hA ha1 hb1 hc1eq.symm
      have hd2 := mixRadix_decomp hd hA ha2 hb2 hc2eq.symm
      dsimp
      apply Prod.ext
      · rw [hd1.1, hd1.2, hc1eq]
      · rw [hd2.1, hd2.2, hc2eq]
    · intro y hy
      have hy' := Finset.mem_product.mp hy
      have hya := mem_repPairsSet.mp hy'.1
      have hyb := mem_repPairsSet.mp hy'.2
      rcases hya with ⟨ha1, ha2, ha12⟩
      rcases hyb with ⟨hb1, hb2, hb12⟩
      have hmod1 : (y.1.1 + d * y.2.1) % d = y.1.1 := by
        rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
        exact Nat.mod_eq_of_lt (hA y.1.1 ha1)
      have hmod2 : (y.1.2 + d * y.2.2) % d = y.1.2 := by
        rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
        exact Nat.mod_eq_of_lt (hA y.1.2 ha2)
      have hdiv1 : (y.1.1 + d * y.2.1) / d = y.2.1 := by
        have hlow : y.2.1 * d ≤ y.1.1 + d * y.2.1 := by
          rw [Nat.mul_comm y.2.1 d]
          exact Nat.le_add_left _ _
        have hhigh : y.1.1 + d * y.2.1 < (y.2.1 + 1) * d := by
          rw [Nat.add_mul, Nat.one_mul]
          have hc : y.2.1 * d = d * y.2.1 := Nat.mul_comm _ _
          rw [hc]
          have hy1lt : y.1.1 < d := hA y.1.1 ha1
          omega
        exact Nat.div_eq_of_lt_le hlow hhigh
      have hdiv2 : (y.1.2 + d * y.2.2) / d = y.2.2 := by
        have hlow : y.2.2 * d ≤ y.1.2 + d * y.2.2 := by
          rw [Nat.mul_comm y.2.2 d]
          exact Nat.le_add_left _ _
        have hhigh : y.1.2 + d * y.2.2 < (y.2.2 + 1) * d := by
          rw [Nat.add_mul, Nat.one_mul]
          have hc : y.2.2 * d = d * y.2.2 := Nat.mul_comm _ _
          rw [hc]
          have hy2lt : y.1.2 < d := hA y.1.2 ha2
          omega
        exact Nat.div_eq_of_lt_le hlow hhigh
      dsimp
      apply Prod.ext
      · apply Prod.ext
        · exact hmod1
        · exact hmod2
      · apply Prod.ext
        · exact hdiv1
        · exact hdiv2
  simpa [S, P, repPairs, Finset.card_product] using hcard

/-- **Lemma 5.4（Grekos–Haddad–Helou–Pihko 2003）**：若 d>0、A 的每个元素 < d、q≥1、e<d，
    C = A + d*B，则有序表示函数满足
      r(C, d*q+e) = r(A,e)·r(B,q) + r(A,d+e)·r(B,q-1)。
    这是论文 §5 混合基数构造的核心恒等式，机器检验版。 -/
lemma repPairs_mixRadix {A B : Finset ℕ} {d q e : ℕ} (hd : 0 < d)
    (hA : ∀ a ∈ A, a < d) (hq : 1 ≤ q) (he : e < d) :
    repPairs (mixRadix A B d) (d * q + e) =
      repPairs A e * repPairs B q + repPairs A (d + e) * repPairs B (q - 1) := by
  let S := repPairsSet (mixRadix A B d) (d * q + e)
  let f : ℕ × ℕ → Prop := fun p => p.1 % d + p.2 % d = e
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) f
  -- hsplit : (S.filter f).card + (S.filter (¬f)).card = S.card
  have h1 := branch1_card (A := A) (B := B) (d := d) (q := q) (e := e) hd hA he
  have h2 := branch2_card (A := A) (B := B) (d := d) (q := q) (e := e) hd hA he hq
  dsimp [S, f] at hsplit h1 h2
  calc
    repPairs (mixRadix A B d) (d * q + e)
        = (repPairsSet (mixRadix A B d) (d * q + e)).card := rfl
    _ = (S.filter f).card + (S.filter (fun x => ¬ f x)).card := hsplit.symm
    _ = repPairs A e * repPairs B q + repPairs A (d + e) * repPairs B (q - 1) := by
      rw [h1, h2]

end ErdosTuran