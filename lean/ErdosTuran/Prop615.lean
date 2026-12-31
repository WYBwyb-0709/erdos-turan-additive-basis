import ErdosTuran.Sigma
import ErdosTuran.LimitEquiv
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
# Grekos et al. 2003, §6: Lemma 6.11–6.14 与 Proposition 6.15

论文 §6.1 定义最优基：
- O(ρ,x) = {B∈B(x) : ρ(B,x)=ρ(x)}（ρ-最优）
- O(τ,x) = {B∈B(x) : s(B)=τ(x)}（τ-最优）

本文件真证（pp. 350–351）：
- **Lemma 6.11**：τ(x)=ρ(x) ⇒ O(τ,x)⊆O(ρ,x)。
- **Lemma 6.12**：B∈B(x)\O(ρ,x) ⇒ ρ(x)<s(B)。
- **Lemma 6.13**：ρ(x)<τ(x) ⟺ ∀B∈O(ρ,x), ρ(x)<s(B)。
- **Lemma 6.14**：x≥1 且 ρ(x+1)>ρ(x) ⇒ O(ρ,x)⊆B(x+1)。
- **Proposition 6.15**：x≥1 且 ρ(x+1)>ρ(x) ⇒ τ(x)>ρ(x)。

记号：B(x)=IsBasisFinset，ρ(P,x)=rhoOf，s(P)=sOf，ρ(x)=rhoVal，τ(x)=tauVal。
本文件用全称量词实现论文的 min（有限集框架下等价），无需 Nat.find。

**逻辑地位**：论文已知结果的独立形式化，非新数学，不证明/证伪 Erdős–Turán 猜想。
-/

namespace ErdosTuran

/-! ### 辅助引理：rhoOf 分解、基含 0/1、repPairs B 0/1 -/

/-- rhoOf P (x+1) = max (rhoOf P x) (repPairs P (x+1))。 -/
lemma rhoOf_succ (P : Finset ℕ) (x : ℕ) :
    rhoOf P (x + 1) = max (rhoOf P x) (repPairs P (x + 1)) := by
  unfold rhoOf
  have hrange : Finset.range ((x + 1) + 1) = insert (x + 1) (Finset.range (x + 1)) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_insert]
    omega
  rw [show x + 1 + 1 = (x + 1) + 1 by omega, hrange, Finset.sup_insert]
  exact max_comm _ _

/-- B∈B(x) ⇒ 0∈B（覆盖 0 的唯一表示是 0+0）。 -/
lemma mem_zero_of_basis {B : Finset ℕ} {x : ℕ} (hB : IsBasisFinset B x) : 0 ∈ B := by
  have hcov : 1 ≤ repPairs B 0 := hB.2 0 (Nat.zero_le x)
  unfold repPairs at hcov
  rcases Finset.card_pos.mp hcov with ⟨p, hp⟩
  rw [mem_repPairsSet] at hp
  have hp1 : p.1 = 0 := by omega
  rw [hp1] at hp
  exact hp.1

/-- B∈B(x) 且 x≥1 ⇒ 1∈B（覆盖 1 的唯一表示是 0+1 或 1+0）。 -/
lemma mem_one_of_basis {B : Finset ℕ} {x : ℕ} (hB : IsBasisFinset B x) (hx : 1 ≤ x) :
    1 ∈ B := by
  have hcov : 1 ≤ repPairs B 1 := hB.2 1 hx
  unfold repPairs at hcov
  rcases Finset.card_pos.mp hcov with ⟨p, hp⟩
  rw [mem_repPairsSet] at hp
  have hp_cases : (p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 0) := by omega
  rcases hp_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2] at hp
    exact hp.2.1
  · rw [h1] at hp
    exact hp.1

/-- 0∈B 且 1∈B ⇒ repPairs B 1 = 2。 -/
lemma repPairs_one_eq_two {B : Finset ℕ} (h0 : 0 ∈ B) (h1 : 1 ∈ B) : repPairs B 1 = 2 := by
  have hset : repPairsSet B 1 = {(0, 1), (1, 0)} := by
    ext p
    constructor
    · intro hp
      rw [mem_repPairsSet] at hp
      rcases hp with ⟨hp1, hp2, hsum⟩
      have hc : (p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 0) := by omega
      rcases hc with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · have hp_eq : p = (0, 1) := Prod.ext h1' h2'
        subst p
        simp
      · have hp_eq : p = (1, 0) := Prod.ext h1' h2'
        subst p
        simp
    · intro hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with h | h
      · have ha : p.1 = 0 := congrArg Prod.fst h
        have hb : p.2 = 1 := congrArg Prod.snd h
        rw [mem_repPairsSet]
        exact ⟨by simpa [ha] using h0, by simpa [hb] using h1, by omega⟩
      · have ha : p.1 = 1 := congrArg Prod.fst h
        have hb : p.2 = 0 := congrArg Prod.snd h
        rw [mem_repPairsSet]
        exact ⟨by simpa [ha] using h1, by simpa [hb] using h0, by omega⟩
  unfold repPairs
  rw [hset]
  norm_num

/-! ### Lemma 6.11 / 6.12 -/

/-- **Lemma 6.11**：τ(x)=ρ(x) ⇒ O(τ,x)⊆O(ρ,x)。
    若 s(B)=τ(x) 且 τ(x)=ρ(x)，则 ρ(x)≤ρ(B,x)≤s(B)=ρ(x)。 -/
lemma lemma_6_11 {x : ℕ} (heq : tauVal x = rhoVal x) :
    ∀ {B : Finset ℕ}, IsBasisFinset B x → sOf B = tauVal x → rhoOf B x = rhoVal x := by
  intro B hB hsB
  have h1 : rhoVal x ≤ rhoOf B x := rhoVal_le_rhoOf hB
  have h2 : rhoOf B x ≤ sOf B := rhoOf_le_sOf hB.1
  omega

/-- **Lemma 6.12**：B∈B(x)\O(ρ,x) ⇒ ρ(x)<s(B)。
    非 ρ-最优 ⇒ ρ(x)<ρ(B,x)；又 ρ(B,x)≤s(B)。 -/
lemma lemma_6_12 {x : ℕ} :
    ∀ {B : Finset ℕ}, IsBasisFinset B x → rhoOf B x ≠ rhoVal x → rhoVal x < sOf B := by
  intro B hB hne
  have hle : rhoVal x ≤ rhoOf B x := rhoVal_le_rhoOf hB
  have hlt : rhoVal x < rhoOf B x := lt_of_le_of_ne hle (Ne.symm hne)
  exact lt_of_lt_of_le hlt (rhoOf_le_sOf hB.1)

/-! ### Lemma 6.13 -/

/-- **Lemma 6.13**：ρ(x)<τ(x) ↔ ∀B∈O(ρ,x), ρ(x)<s(B)。
    (⇒) τ≤s(B)；(⇐) 用 6.12 覆盖非最优部分，再取 τ-见证。 -/
lemma lemma_6_13 (x : ℕ) :
    rhoVal x < tauVal x ↔
      (∀ {B : Finset ℕ}, IsBasisFinset B x → rhoOf B x = rhoVal x → rhoVal x < sOf B) := by
  constructor
  · intro hlt B hB hBopt
    exact lt_of_lt_of_le hlt (tauVal_le_sOf hB)
  · intro hall
    obtain ⟨P, hP, hPs⟩ := tauVal_spec_basis x
    by_cases hPopt : rhoOf P x = rhoVal x
    · have h := hall hP hPopt
      omega
    · have hrho_lt := lemma_6_12 hP hPopt
      omega

/-! ### Lemma 6.14 -/

/-- **Lemma 6.14**：x≥1 且 ρ(x+1)>ρ(x) ⇒ O(ρ,x)⊆B(x+1)。
    反证：若 ρ-最优 B 不覆盖 x+1，则 C=B∪{x+1} 是 [0,x+1] 基且
    ρ(C,x+1)=max(ρ(x),2)=ρ(x)（用 ρ(x)≥2），得 ρ(x+1)≤ρ(x)，矛盾。 -/
lemma lemma_6_14 {x : ℕ} (hxpos : 0 < x) (hjump : rhoVal x < rhoVal (x + 1)) :
    ∀ {B : Finset ℕ}, IsBasisFinset B x → rhoOf B x = rhoVal x → IsBasisFinset B (x + 1) := by
  intro B hB hBopt
  constructor
  · intro a ha
    exact Nat.le_trans (hB.1 a ha) (Nat.le_succ x)
  · intro n hn
    by_cases hnle : n ≤ x
    · exact hB.2 n hnle
    · have hn_eq : n = x + 1 := by omega
      subst n
      by_contra hnot
      have hrB : repPairs B (x + 1) = 0 := by omega
      have hrB_zero : repPairsSet B (x + 1) = ∅ := by
        unfold repPairs at hrB
        exact Finset.card_eq_zero.mp hrB
      have h0B : 0 ∈ B := mem_zero_of_basis hB
      let C : Finset ℕ := B ∪ {x + 1}
      -- repPairsSet C (x+1) = {(0,x+1),(x+1,0)}
      have hC_eq : repPairsSet C (x + 1) = {(0, x + 1), (x + 1, 0)} := by
        ext p
        rcases p with ⟨a, b⟩
        constructor
        · intro hp
          rw [mem_repPairsSet] at hp
          rcases hp with ⟨haC, hbC, hab⟩
          have ha_cases : a ∈ B ∨ a = x + 1 := by simpa [C, or_comm] using haC
          have hb_cases : b ∈ B ∨ b = x + 1 := by simpa [C, or_comm] using hbC
          rcases ha_cases with haB | haeq
          · rcases hb_cases with hbB | hbeq
            · have hpB : (a, b) ∈ repPairsSet B (x + 1) := by
                rw [mem_repPairsSet]
                exact ⟨haB, hbB, hab⟩
              rw [hrB_zero] at hpB
              simp at hpB
            · have hazero : a = 0 := by omega
              rw [hazero, hbeq]
              simp
          · rcases hb_cases with hbB | hbeq
            · have hbzero : b = 0 := by omega
              rw [haeq, hbzero]
              simp
            · exfalso
              omega
        · intro hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with h | h
          · have ha : a = 0 := congrArg Prod.fst h
            have hb : b = x + 1 := congrArg Prod.snd h
            rw [mem_repPairsSet]
            exact ⟨by simpa [C, ha] using h0B, by simp [C, hb], by omega⟩
          · have ha : a = x + 1 := congrArg Prod.fst h
            have hb : b = 0 := congrArg Prod.snd h
            rw [mem_repPairsSet]
            exact ⟨by simp [C, ha], by simpa [C, hb] using h0B, by omega⟩
      have hrC : repPairs C (x + 1) = 2 := by
        unfold repPairs
        rw [hC_eq]
        norm_num
      have hC_basis : IsBasisFinset C (x + 1) := by
        constructor
        · intro a ha
          have hc : a ∈ B ∨ a = x + 1 := by simpa [C, or_comm] using ha
          rcases hc with haB | haeq
          · exact Nat.le_trans (hB.1 a haB) (Nat.le_succ x)
          · omega
        · intro m hm
          by_cases hmx : m = x + 1
          · subst m
            rw [hrC]
            norm_num
          · have hmle : m ≤ x := by omega
            have hmono := repPairs_mono_set (Q := B) (P := C) (by
              intro a ha
              simp [C, ha]) m
            exact le_trans (hB.2 m hmle) hmono
      -- rhoOf C x = rhoOf B x（C 在 [0,x] 与 B 一致）
      have hrhoC_x : rhoOf C x = rhoOf B x := by
        unfold rhoOf
        apply Finset.sup_congr rfl
        intro m hm
        have hmle : m ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hcongr : ∀ a ≤ m, (a ∈ (C : Set ℕ)) = (a ∈ (B : Set ℕ)) := by
          intro a hale
          apply propext
          constructor
          · intro haC
            have hc : a ∈ B ∨ a = x + 1 := by simpa [C, or_comm] using haC
            rcases hc with haB | haeq
            · exact haB
            · omega
          · intro haB
            simp [C, haB]
        have hrep := repCountOrdered_congr_on hcongr (n := m)
        rw [repCountOrdered_eq_repPairs, repCountOrdered_eq_repPairs] at hrep
        exact hrep
      -- ρ(x) ≥ 2（B 覆盖 1）
      have h1B : 1 ∈ B := mem_one_of_basis hB hxpos
      have hrB1 : repPairs B 1 = 2 := repPairs_one_eq_two h0B h1B
      have htwo_le : 2 ≤ rhoVal x := by
        rw [← hBopt]
        calc
          2 = repPairs B 1 := hrB1.symm
          _ ≤ rhoOf B x := rhoOf_spec B x 1 hxpos
      -- rhoOf C (x+1) = rhoVal x
      have hrhoC : rhoOf C (x + 1) = rhoVal x := by
        rw [rhoOf_succ, hrhoC_x, hBopt, hrC]
        exact max_eq_left htwo_le
      have hcontr : rhoVal (x + 1) ≤ rhoVal x := by
        calc
          rhoVal (x + 1) ≤ rhoOf C (x + 1) := rhoVal_le_rhoOf hC_basis
          _ = rhoVal x := hrhoC
      omega

/-! ### Proposition 6.15 -/

/-- **Proposition 6.15**：x≥1 且 ρ(x+1)>ρ(x) ⇒ τ(x)>ρ(x)。
    由 6.14，ρ-最优 B 也是 [0,x+1] 基，故 ρ(x+1)≤max(ρ(x),r(B,x+1))，
    从而 r(B,x+1)>ρ(x) 且 s(B)≥r(B,x+1)；再由 6.13 得证。 -/
theorem prop_6_15 {x : ℕ} (hxpos : 0 < x) (hjump : rhoVal x < rhoVal (x + 1)) :
    rhoVal x < tauVal x := by
  rw [lemma_6_13]
  intro B hB hBopt
  have hBx1 : IsBasisFinset B (x + 1) := lemma_6_14 hxpos hjump hB hBopt
  have hrle : rhoVal (x + 1) ≤ rhoOf B (x + 1) := rhoVal_le_rhoOf hBx1
  rw [rhoOf_succ, hBopt] at hrle
  have hrgt : rhoVal x < repPairs B (x + 1) := by
    by_contra hnot
    have hle : repPairs B (x + 1) ≤ rhoVal x := Nat.le_of_not_gt hnot
    have hmax : max (rhoVal x) (repPairs B (x + 1)) = rhoVal x := max_eq_left hle
    rw [hmax] at hrle
    omega
  exact lt_of_lt_of_le hrgt (repPairs_le_sOf B (x + 1))

end ErdosTuran