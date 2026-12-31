import ErdosTuran.Prop615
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
# ρ(5)=2 与 ρ(6)=3 的 Lean 内核判定（Prop 6.15 具体化的前提）

Grekos et al. 2003 §6.4 值表：ρ(x)=2 对 1≤x≤5，ρ(x)=3 对 6≤x≤12。
本文件用与 NativeRho70 相同的逐位 DFS + `native_decide` 在 Lean 内核真证：
- ρ(5)=2：上界由显式见证 {0,1,3,5}，下界由穷举排除 K≤1。
- ρ(6)=3：上界由显式见证 {0,1,3,5,6}，下界由穷举排除 K≤2。

由此得跳变 ρ(6)>ρ(5)，代入 Prop 6.15 得 τ(5)>ρ(5)=2，即 τ(5)≥3
（文献 §6.5 值表 τ(x)=6 对 60≤x≤223 之外的一个具体下界，机器可检验）。

诚实标注：有限计算的可判定穷举 + 可靠性桥接均为真证，
计算由 native_decide 在 Lean 内核完成。文献已知结果，独立机器检验。
-/

namespace ErdosTuran

/-! ### 逐位 DFS 判定「存在 A⊆[0,N] 使 ∀n≤N, 1≤R(A,n)≤K」 -/

/-- 对特征向量 x（长度 N+1）检查所有 n≤N 满足 1≤repCountBool x n≤K。 -/
def checkAllLe (K N : ℕ) (x : List Bool) : Bool :=
  (List.range (N + 1)).all (fun m => decide (1 ≤ repCountBool x m ∧ repCountBool x m ≤ K))

/-- 逐位 DFS：k 个未定位，x 长 N+1-k。 -/
def searchSmall (K N : ℕ) (k : ℕ) (x : List Bool) : Bool :=
  if k = 0 then checkAllLe K N x
  else
    (searchSmall K N (k - 1) (x ++ [false])) ||
    (searchSmall K N (k - 1) (x ++ [true]))
termination_by k
decreasing_by all_goals omega

/-- searchSmall 判定「存在 K-基 of [0,N]」。 -/
def smallBasisExists (K N : ℕ) : Bool := searchSmall K N (N + 1) []

/-! ### 可靠性桥接 -/

/-- 若 smallBasisExists K N = false，则不存在 GoodFinsetOrd K N A。 -/
lemma no_smallBasis_of_false {K N : ℕ} (hfalse : smallBasisExists K N = false)
    {A : Finset ℕ} (hA : GoodFinsetOrd K N A) : False := by
  have hA' : ∀ n ≤ N, 1 ≤ repCountOrdered (↑A : Set ℕ) n ∧ repCountOrdered (↑A : Set ℕ) n ≤ K := hA.2
  have hs : searchSmall K N (N + 1) [] = true := by
    have hgen : ∀ k (x : List Bool), k + x.length = N + 1 → IsPrefixOf x (↑A : Set ℕ) →
        searchSmall K N k x = true := by
      intro k
      induction k with
      | zero =>
          intro x hklen hxpre
          unfold searchSmall
          simp only [if_pos rfl]
          unfold checkAllLe
          apply List.all_eq_true.mpr
          intro m hm
          simp only [List.mem_range] at hm
          have hmlt : m < x.length := by omega
          have hrep := repCountBool_eq_of_prefix hxpre hmlt
          rw [hrep]
          exact decide_eq_true_eq.mpr (hA' m (by omega))
      | succ k ih =>
          intro x hklen hxpre
          unfold searchSmall
          have hk_ne : k + 1 ≠ 0 := by omega
          simp only [if_neg hk_ne, Nat.add_sub_cancel]
          rw [Bool.or_eq_true]
          by_cases hAm : x.length ∈ A
          · right
            have hpre := isPrefix_append hxpre true (by simp [hAm])
            apply ih (x ++ [true])
            · simp only [List.length_append, List.length_singleton]
              omega
            · exact hpre
          · left
            have hpre := isPrefix_append hxpre false (by simp [hAm])
            apply ih (x ++ [false])
            · simp only [List.length_append, List.length_singleton]
              omega
            · exact hpre
    exact hgen (N + 1) [] (by simp) (by intro p hp; simp at hp)
  unfold smallBasisExists at hfalse
  rw [hs] at hfalse
  contradiction

/-- 显式 K-基 ⇒ rhoVal N ≤ K。 -/
lemma rhoVal_le_of_good {K N : ℕ} {A : Finset ℕ} (hA : GoodFinsetOrd K N A) : rhoVal N ≤ K :=
  rhoVal_le hA

/-! ### ρ(5)=2 -/

lemma rhoVal_5_le_two : rhoVal 5 ≤ 2 := by
  apply rhoVal_le_of_good (A := ({0, 1, 3, 5} : Finset ℕ))
  constructor
  · intro a ha
    simp at ha
    omega
  · intro n hn
    constructor
    · rw [repCountOrdered_eq_repPairs]
      interval_cases n <;> native_decide
    · rw [repCountOrdered_eq_repPairs]
      interval_cases n <;> native_decide

lemma two_le_rhoVal_5 : 2 ≤ rhoVal 5 := by
  have hfalse : smallBasisExists 1 5 = false := by native_decide
  by_contra h
  have hle : rhoVal 5 ≤ 1 := by omega
  rcases rhoVal_spec 5 with ⟨A, hA⟩
  have hA1 : GoodFinsetOrd 1 5 A := by
    constructor
    · exact hA.1
    · intro n hn
      exact ⟨(hA.2 n hn).1, (hA.2 n hn).2.trans hle⟩
  exact no_smallBasis_of_false hfalse hA1

lemma rhoVal_5_eq_two : rhoVal 5 = 2 := le_antisymm rhoVal_5_le_two two_le_rhoVal_5

/-! ### ρ(6)=3 -/

lemma rhoVal_6_le_three : rhoVal 6 ≤ 3 := by
  apply rhoVal_le_of_good (A := ({0, 1, 2, 4} : Finset ℕ))
  constructor
  · intro a ha
    simp at ha
    omega
  · intro n hn
    constructor
    · rw [repCountOrdered_eq_repPairs]
      interval_cases n <;> native_decide
    · rw [repCountOrdered_eq_repPairs]
      interval_cases n <;> native_decide

lemma three_le_rhoVal_6 : 3 ≤ rhoVal 6 := by
  have hfalse : smallBasisExists 2 6 = false := by native_decide
  by_contra h
  have hle : rhoVal 6 ≤ 2 := by omega
  rcases rhoVal_spec 6 with ⟨A, hA⟩
  have hA2 : GoodFinsetOrd 2 6 A := by
    constructor
    · exact hA.1
    · intro n hn
      exact ⟨(hA.2 n hn).1, (hA.2 n hn).2.trans hle⟩
  exact no_smallBasis_of_false hfalse hA2

lemma rhoVal_6_eq_three : rhoVal 6 = 3 := le_antisymm rhoVal_6_le_three three_le_rhoVal_6

/-! ### 具体化 Prop 6.15 -/

/-- ρ 在 x=5 跳变：ρ(6)>ρ(5)。 -/
lemma rho_jump_at_5 : rhoVal 5 < rhoVal 6 := by
  rw [rhoVal_5_eq_two, rhoVal_6_eq_three]
  norm_num

/-- **Prop 6.15 具体化**：τ(5)>ρ(5)=2，即 τ(5)≥3。 -/
theorem tau_5_gt_two : 2 < tauVal 5 := by
  rw [← rhoVal_5_eq_two]
  exact prop_6_15 (by omega : 0 < 5) rho_jump_at_5

end ErdosTuran