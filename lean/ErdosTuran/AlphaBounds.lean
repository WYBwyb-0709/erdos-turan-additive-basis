import Mathlib
import ErdosTuran.Tau

noncomputable section
open Classical
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option maxHeartbeats 1200000

/-!
# Grekos et al. 2003, §3–§5: α 上界与 Theorem 5.7 推论族

本文件形式化论文中 α 函数的两个关键上界，并由此推出 Theorem 5.7 的所有显式推论：
- **Lemma 3.9**：τ(x) ≤ α(x) ≤ 2τ(x)（由逐点 s(P)≤α(P,x)≤ρ(P,x)+s(P)≤2s(P) 取 min）；
- **Lemma 5.1**：α(x) ≤ ⌊(x+1)/2⌋+1（取 P=[0,⌊(x+1)/2⌋]）；
- **Cor 5.8**：ρ/τ(xy+x+y) ≤ 2τ(x)·(ρ/τ)(y)；
- **Cor 5.9**：ρ/τ(xy+x+y) ≤ (⌊(x+1)/2⌋+1)·(ρ/τ)(y)；
- **Remark 5.10（一般形式）**：ρ/τ(ax+a−1) ≤ (⌊a/2⌋+1)·(ρ/τ)(x)（a≥1）；
- **Cor 5.11**：ρ/τ(2ab−b−1) ≤ a·(ρ/τ)(b−1)（a,b≥1）。

全部在 ℕ₀ 有序表示约定下，复用 `Rho.lean`/`Theorem57.lean`/`Tau.lean` 的有限集框架。
**逻辑地位**：论文已知结果的独立形式化，非新数学，不证明/证伪 Erdős–Turán 猜想。
-/

namespace ErdosTuran

-- ============================================================
-- 第一部分：Lemma 3.9 —— τ(x) ≤ α(x) ≤ 2τ(x)
-- ============================================================

/-- r(P,n) ≤ |P|：对每个 a∈P，b=n−a 唯一，投影到第一坐标是单射。 -/
lemma repPairs_le_card (P : Finset ℕ) (n : ℕ) : repPairs P n ≤ P.card := by
  unfold repPairs
  apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.1)
  · intro p hp
    change p ∈ repPairsSet P n at hp
    rw [mem_repPairsSet] at hp
    exact hp.1
  · intro p hp q hq hpq
    change p ∈ repPairsSet P n at hp
    change q ∈ repPairsSet P n at hq
    change p.1 = q.1 at hpq
    rw [mem_repPairsSet] at hp hq
    apply Prod.ext
    · exact hpq
    · have hpsum : p.1 + p.2 = n := hp.2.2
      have hqsum : q.1 + q.2 = n := hq.2.2
      omega

/-- ρ(P,x) ≤ s(P)（[0,x] 上的 max ≤ 全局 sup；用 P⊆[0,x] 时 s(P)=rho(P,2x)）。 -/
lemma rhoOf_le_sOf {P : Finset ℕ} {x : ℕ} (hP : ∀ a ∈ P, a ≤ x) : rhoOf P x ≤ sOf P := by
  rw [sOf_eq_rhoOf_two_mul hP]
  unfold rhoOf
  apply Finset.sup_le
  intro n hn
  apply Finset.le_sup
  apply Finset.mem_range.mpr
  have hnle : n ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  omega

/-- **Lemma 3.8 上半**：P∈B(x) ⇒ s(P) ≤ α(P,x)。
    证明：s(P)=rho(P,2x)（P⊆[0,x]）；对 m≤2x，若 m≤x 则 r(P,m)≤r(P,m)+r(P,m+x+1)，
    若 x<m 则令 n=m−x−1≤x，r(P,m)=r(P,n+x+1)≤r(P,n)+r(P,n+x+1)。 -/
lemma sOf_le_alphaOf {P : Finset ℕ} {x : ℕ} (hP : IsBasisFinset P x) : sOf P ≤ alphaOf P x := by
  rw [sOf_eq_rhoOf_two_mul hP.1]
  unfold rhoOf alphaOf
  apply Finset.sup_le
  intro m hm
  have hm_le : m ≤ 2 * x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  by_cases hmx : m ≤ x
  · have hle : repPairs P m ≤ repPairs P m + repPairs P (m + x + 1) := Nat.le_add_right _ _
    exact le_trans hle (Finset.le_sup (f := fun n => repPairs P n + repPairs P (n + x + 1))
      (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hmx)))
  · have hxm : x < m := lt_of_not_ge hmx
    let n := m - x - 1
    have hn_le_x : n ≤ x := by dsimp [n]; omega
    have hmn : m = n + x + 1 := by dsimp [n]; omega
    rw [hmn]
    have hle : repPairs P (n + x + 1) ≤ repPairs P n + repPairs P (n + x + 1) := Nat.le_add_left _ _
    exact le_trans hle (Finset.le_sup (f := fun n => repPairs P n + repPairs P (n + x + 1))
      (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hn_le_x)))

/-- **Lemma 3.8 下半**：P∈B(x) ⇒ α(P,x) ≤ ρ(P,x)+s(P) ≤ 2s(P)。 -/
lemma alphaOf_le_two_sOf {P : Finset ℕ} {x : ℕ} (hP : IsBasisFinset P x) : alphaOf P x ≤ 2 * sOf P := by
  have hrhos : rhoOf P x ≤ sOf P := rhoOf_le_sOf hP.1
  unfold alphaOf
  apply Finset.sup_le
  intro n hn
  have hn_le : n ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hr1 : repPairs P n ≤ rhoOf P x := rhoOf_spec P x n hn_le
  have hr1s : repPairs P n ≤ sOf P := le_trans hr1 hrhos
  have hr2 : repPairs P (n + x + 1) ≤ sOf P := repPairs_le_sOf P (n + x + 1)
  omega

/-- **Lemma 3.9（左）**：τ(x) ≤ α(x)。取达 α 极小的 P，由 τ 极小性与 s(P)≤α(P,x)。 -/
lemma tauVal_le_alphaVal (x : ℕ) : tauVal x ≤ alphaVal x := by
  obtain ⟨P, hP, hPa⟩ := alphaVal_spec x
  have htau_le_sP : tauVal x ≤ sOf P := tauVal_le_sOf hP
  have hsP_le_aP : sOf P ≤ alphaOf P x := sOf_le_alphaOf hP
  exact le_trans htau_le_sP (le_trans hsP_le_aP hPa)

/-- **Lemma 3.9（右）**：α(x) ≤ 2τ(x)。取达 τ 极小的 P，由 α 极小性与 α(P,x)≤2s(P)。 -/
lemma alphaVal_le_two_tauVal (x : ℕ) : alphaVal x ≤ 2 * tauVal x := by
  obtain ⟨P, hP, hPs⟩ := tauVal_spec_basis x
  have halpha_le_aP : alphaVal x ≤ alphaOf P x := by
    apply Nat.find_min' (exists_alpha x)
    exact ⟨P, hP, le_rfl⟩
  have haP_le_2sP : alphaOf P x ≤ 2 * sOf P := alphaOf_le_two_sOf hP
  have h2sP_le : 2 * sOf P ≤ 2 * tauVal x := Nat.mul_le_mul_left 2 hPs
  exact le_trans halpha_le_aP (le_trans haP_le_2sP h2sP_le)

-- ============================================================
-- 第二部分：Lemma 5.1 —— α(x) ≤ ⌊(x+1)/2⌋+1
-- ============================================================

/-- P=[0,⌊(x+1)/2⌋] 是 [0,x] 的基：t≤x 且 2t≥x。 -/
lemma isBasis_range_half (x : ℕ) : IsBasisFinset (Finset.range ((x + 1) / 2 + 1)) x := by
  let t := (x + 1) / 2
  have ht_le : t ≤ x := by dsimp [t]; omega
  have h2t_ge : x ≤ 2 * t := by dsimp [t]; omega
  change IsBasisFinset (Finset.range (t + 1)) x
  constructor
  · intro a ha
    have ha_le_t : a ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    omega
  · intro n hn
    unfold repPairs
    apply Finset.card_pos.mpr
    let a := min n t
    let b := n - a
    have ha_mem : a ∈ Finset.range (t + 1) := by
      apply Finset.mem_range.mpr
      dsimp [a]
      omega
    have hb_le_t : b ≤ t := by
      dsimp [b, a]
      omega
    have hb_mem : b ∈ Finset.range (t + 1) := Finset.mem_range.mpr (by omega)
    refine ⟨(a, b), ?_⟩
    rw [mem_repPairsSet]
    exact ⟨ha_mem, hb_mem, by dsimp [b]; omega⟩

/-- repPairsSet ([0,t], 2t) = {(t,t)}（唯一分解 t+t）。 -/
lemma repPairsSet_range_two (t : ℕ) : repPairsSet (Finset.range (t + 1)) (2 * t) = {(t, t)} := by
  ext p
  rw [mem_repPairsSet]
  simp only [Finset.mem_singleton]
  constructor
  · rintro ⟨hp1, hp2, hsum⟩
    have hp1le : p.1 ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp1)
    have hp2le : p.2 ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp2)
    have h1 : p.1 = t := by omega
    have h2 : p.2 = t := by omega
    ext <;> assumption
  · intro hp
    subst p
    exact ⟨Finset.mem_range.mpr (Nat.lt_succ_self t),
      ⟨Finset.mem_range.mpr (Nat.lt_succ_self t), by omega⟩⟩

/-- repPairsSet ([0,t], 0) = {(0,0)}。 -/
lemma repPairsSet_range_zero (t : ℕ) : repPairsSet (Finset.range (t + 1)) 0 = {(0, 0)} := by
  ext p
  rw [mem_repPairsSet]
  simp only [Finset.mem_singleton]
  constructor
  · rintro ⟨hp1, hp2, hsum⟩
    have h1 : p.1 = 0 := by omega
    have h2 : p.2 = 0 := by omega
    ext <;> assumption
  · intro hp
    subst p
    exact ⟨Finset.mem_range.mpr (Nat.succ_pos t),
      ⟨Finset.mem_range.mpr (Nat.succ_pos t), by omega⟩⟩

/-- **Lemma 5.1（代价）**：P=[0,⌊(x+1)/2⌋] 时 α(P,x) ≤ ⌊(x+1)/2⌋+1。 -/
lemma alphaOf_range_half_le (x : ℕ) :
    alphaOf (Finset.range ((x + 1) / 2 + 1)) x ≤ (x + 1) / 2 + 1 := by
  let t := (x + 1) / 2
  have h2t_le : 2 * t ≤ x + 1 := by dsimp [t]; omega
  change alphaOf (Finset.range (t + 1)) x ≤ t + 1
  unfold alphaOf
  apply Finset.sup_le
  intro n hn
  have hn_le : n ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hrep_le : repPairs (Finset.range (t + 1)) n ≤ t + 1 := by
    simpa using (repPairs_le_card (Finset.range (t + 1)) n)
  by_cases hgt : 2 * t < n + x + 1
  · have hzero : repPairs (Finset.range (t + 1)) (n + x + 1) = 0 := by
      unfold repPairs
      apply Finset.card_eq_zero.mpr
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨p, hp⟩
      change p ∈ repPairsSet (Finset.range (t + 1)) (n + x + 1) at hp
      rw [mem_repPairsSet] at hp
      have hp1le : p.1 ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp.1)
      have hp2le : p.2 ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp.2.1)
      omega
    rw [hzero, Nat.add_zero]
    exact hrep_le
  · have heq : n + x + 1 = 2 * t := by omega
    have hn0 : n = 0 := by omega
    have htpos : 1 ≤ t := by dsimp [t]; omega
    have h0 : repPairs (Finset.range (t + 1)) 0 = 1 := by
      unfold repPairs
      rw [repPairsSet_range_zero]
      simp
    have h2 : repPairs (Finset.range (t + 1)) (2 * t) = 1 := by
      unfold repPairs
      rw [repPairsSet_range_two]
      simp
    rw [heq]
    rw [hn0]
    rw [h0, h2]
    omega

/-- **Lemma 5.1**：α(x) ≤ ⌊(x+1)/2⌋+1。 -/
lemma alphaVal_le_half (x : ℕ) : alphaVal x ≤ (x + 1) / 2 + 1 := by
  apply Nat.find_min' (exists_alpha x)
  exact ⟨Finset.range ((x + 1) / 2 + 1), isBasis_range_half x, alphaOf_range_half_le x⟩

-- ============================================================
-- 第三部分：Theorem 5.7 的显式推论族（ρ 与 τ 双版本）
-- ============================================================

/-- **Cor 5.8（ρ 版）**：ρ(xy+x+y) ≤ 2τ(x)·ρ(y)。 -/
lemma cor_5_8_rho (x y : ℕ) : rhoVal (x * y + x + y) ≤ 2 * tauVal x * rhoVal y := by
  have h57 := theorem_5_7 x y
  exact le_trans h57 (Nat.mul_le_mul_right _ (alphaVal_le_two_tauVal x))

/-- **Cor 5.8（τ 版）**：τ(xy+x+y) ≤ 2τ(x)·τ(y)。 -/
lemma cor_5_8_tau (x y : ℕ) : tauVal (x * y + x + y) ≤ 2 * tauVal x * tauVal y := by
  have h57 := theorem_5_7_tau x y
  exact le_trans h57 (Nat.mul_le_mul_right _ (alphaVal_le_two_tauVal x))

/-- **Cor 5.9（ρ 版）**：ρ(xy+x+y) ≤ (⌊(x+1)/2⌋+1)·ρ(y)。 -/
lemma cor_5_9_rho (x y : ℕ) :
    rhoVal (x * y + x + y) ≤ ((x + 1) / 2 + 1) * rhoVal y := by
  have h57 := theorem_5_7 x y
  exact le_trans h57 (Nat.mul_le_mul_right _ (alphaVal_le_half x))

/-- **Cor 5.9（τ 版）**：τ(xy+x+y) ≤ (⌊(x+1)/2⌋+1)·τ(y)。 -/
lemma cor_5_9_tau (x y : ℕ) :
    tauVal (x * y + x + y) ≤ ((x + 1) / 2 + 1) * tauVal y := by
  have h57 := theorem_5_7_tau x y
  exact le_trans h57 (Nat.mul_le_mul_right _ (alphaVal_le_half x))

/-- 算术代换：(a−1)·x+(a−1)+x = a·x+a−1（a≥1）。 -/
lemma sub_one_mul_add (a x : ℕ) (ha : 1 ≤ a) :
    (a - 1) * x + (a - 1) + x = a * x + a - 1 := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  simp
  ring_nf

/-- 算术代换（Cor 5.11）：(2a−2)(b−1)+(2a−2)+(b−1) = 2ab−b−1（a,b≥1）。 -/
lemma cor_5_11_arg_eq (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (2 * a - 2) * (b - 1) + (2 * a - 2) + (b - 1) = 2 * a * b - b - 1 := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  simp only [Nat.succ_eq_add_one]
  have h2a : 2 * (a' + 1) - 2 = 2 * a' := by omega
  rw [h2a]
  simp only [Nat.add_sub_cancel_right]
  ring_nf
  have hsplit : 2 + a' * 2 + a' * b' * 2 + b' * 2 = (a' * 2 + a' * b' * 2 + b') + (b' + 2) := by ring
  rw [hsplit]
  omega

/-- α(2a−2) ≤ a（a≥1，Lemma 5.1 的特例：(2a−1)/2+1=a）。 -/
lemma alphaVal_two_sub_two_le (a : ℕ) (ha : 1 ≤ a) : alphaVal (2 * a - 2) ≤ a := by
  have h := alphaVal_le_half (2 * a - 2)
  have heq : (2 * a - 2 + 1) / 2 + 1 = a := by
    obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    omega
  rwa [heq] at h

/-- **Remark 5.10（一般形式，ρ 版）**：a≥1 ⇒ ρ(ax+a−1) ≤ (⌊a/2⌋+1)·ρ(x)。 -/
lemma remark_5_10_rho (a x : ℕ) (ha : 1 ≤ a) :
    rhoVal (a * x + a - 1) ≤ (a / 2 + 1) * rhoVal x := by
  have h57 := theorem_5_7 (a - 1) x
  rw [sub_one_mul_add a x ha] at h57
  have ha_alpha : alphaVal (a - 1) ≤ a / 2 + 1 := by
    have h := alphaVal_le_half (a - 1)
    have heq : (a - 1 + 1) / 2 + 1 = a / 2 + 1 := by omega
    rwa [heq] at h
  exact le_trans h57 (Nat.mul_le_mul_right _ ha_alpha)

/-- **Remark 5.10（一般形式，τ 版）**：a≥1 ⇒ τ(ax+a−1) ≤ (⌊a/2⌋+1)·τ(x)。 -/
lemma remark_5_10_tau (a x : ℕ) (ha : 1 ≤ a) :
    tauVal (a * x + a - 1) ≤ (a / 2 + 1) * tauVal x := by
  have h57 := theorem_5_7_tau (a - 1) x
  rw [sub_one_mul_add a x ha] at h57
  have ha_alpha : alphaVal (a - 1) ≤ a / 2 + 1 := by
    have h := alphaVal_le_half (a - 1)
    have heq : (a - 1 + 1) / 2 + 1 = a / 2 + 1 := by omega
    rwa [heq] at h
  exact le_trans h57 (Nat.mul_le_mul_right _ ha_alpha)

/-- **Cor 5.11（ρ 版）**：a,b≥1 ⇒ ρ(2ab−b−1) ≤ a·ρ(b−1)。 -/
lemma cor_5_11_rho (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    rhoVal (2 * a * b - b - 1) ≤ a * rhoVal (b - 1) := by
  have h57 := theorem_5_7 (2 * a - 2) (b - 1)
  rw [cor_5_11_arg_eq a b ha hb] at h57
  exact le_trans h57 (Nat.mul_le_mul_right _ (alphaVal_two_sub_two_le a ha))

/-- **Cor 5.11（τ 版）**：a,b≥1 ⇒ τ(2ab−b−1) ≤ a·τ(b−1)。 -/
lemma cor_5_11_tau (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    tauVal (2 * a * b - b - 1) ≤ a * tauVal (b - 1) := by
  have h57 := theorem_5_7_tau (2 * a - 2) (b - 1)
  rw [cor_5_11_arg_eq a b ha hb] at h57
  exact le_trans h57 (Nat.mul_le_mul_right _ (alphaVal_two_sub_two_le a ha))

end ErdosTuran
