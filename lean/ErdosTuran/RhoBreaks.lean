import ErdosTuran.RhoSmall
import ErdosTuran.Theorem69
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
# ρ 断点 13/56/70 的 Lean 内核判定——Grekos §6.4 值表完整断点

Grekos et al. 2003 §6.4 值表（有序计数）明确记载 ρ 的断点是 x=1,6,13,56,70：
  ρ(0)=1；ρ(x)=2 (1≤x≤5)；=3 (6≤x≤12)；=4 (13≤x≤55)；=5 (56≤x≤69)；=6 (70≤x≤233)。

本文件补齐仓库尚未覆盖的三个断点（`RhoSmall.lean` 已证 ρ(5)=2、ρ(6)=3，
`NativeRho70.lean`+`Theorem69.lean` 已证 ρ(70)≥6）：
- ρ(13)=4：上界见证 A={0,1,3,4,9,11}，下界由穷举排除 K≤3。
- ρ(56)=5：上界见证 A={0,1,3,5,6,8,14,18,24,25,34,40,44,50}，下界由穷举排除 K≤4。
- ρ(70)=6：上界见证 A={0,1,3,5,7,8,17,19,20,29,30,35,41,45,51,56,66}
  补上 `NativeRho70` 已有的下界 ρ(70)≥6，得精确等式。

穷举用 `NativeRho70` 的带剪枝逐位 DFS（每步检查当前位 R(x.length)∈[1,K]，
关键恒等式 R(A,n)=2·x_n+S_n 使空间从 2^{N+1} 骤减），参数化为通用 (K,N)。

诚实标注：有限穷举 + 可靠性桥接均为真证，计算由 native_decide 在内核完成，
文献已知结果的独立机器检验，非新数学，不证明/证伪猜想。
-/

namespace ErdosTuran

/-! ### 通用带剪枝 DFS（复制 NativeRho70.searchSteps 的模式，参数化 K,N） -/

/-- 逐位搜索通用版：k=剩余待定位，已定位 x；每步检查新位 R(x.length)∈[1,K]，
    k=0 时检查全部 [0,N)。 -/
def searchStepsG (K N : ℕ) (k : ℕ) (x : List Bool) : Bool :=
  if k = 0 then
    (List.range (N + 1)).all (fun m => decide (1 ≤ repCountBool x m ∧ repCountBool x m ≤ K))
  else
    (decide (1 ≤ repCountBool (x ++ [false]) x.length ∧ repCountBool (x ++ [false]) x.length ≤ K) &&
       searchStepsG K N (k - 1) (x ++ [false])) ||
    (decide (1 ≤ repCountBool (x ++ [true]) x.length ∧ repCountBool (x ++ [true]) x.length ≤ K) &&
       searchStepsG K N (k - 1) (x ++ [true]))
termination_by k
decreasing_by all_goals omega

/-- 若 `searchStepsG K N (N+1) [] = false`，则不存在 GoodFinsetOrd K N A。 -/
lemma no_good_of_searchFalse {K N : ℕ}
    (hfalse : searchStepsG K N (N + 1) [] = false) {A : Finset ℕ}
    (hA : GoodFinsetOrd K N A) : False := by
  have hA' : ∀ n ≤ N, 1 ≤ repCountOrdered (↑A : Set ℕ) n ∧ repCountOrdered (↑A : Set ℕ) n ≤ K := hA.2
  have hs : ∀ k (x : List Bool), k + x.length = N + 1 → IsPrefixOf x (↑A : Set ℕ) →
      searchStepsG K N k x = true := by
    intro k
    induction k with
    | zero =>
        intro x hklen hxpre
        unfold searchStepsG
        simp only [if_pos rfl]
        apply List.all_eq_true.mpr
        intro m hm
        simp only [List.mem_range] at hm
        have hmlt : m < x.length := by omega
        have hrep := repCountBool_eq_of_prefix hxpre hmlt
        rw [hrep]
        exact decide_eq_true_eq.mpr (hA' m (by omega))
    | succ k ih =>
        intro x hklen hxpre
        unfold searchStepsG
        have hk_ne : k + 1 ≠ 0 := by omega
        have hxlen_le_N : x.length ≤ N := by omega
        simp only [if_neg hk_ne, Nat.add_sub_cancel]
        by_cases hAm : x.length ∈ A
        · have hpref_true : IsPrefixOf (x ++ [true]) (↑A : Set ℕ) := by
            apply isPrefix_append hxpre true
            simp [hAm]
          have hrep := repCountBool_eq_of_prefix hpref_true
            (n := x.length) (by simp)
          have hsat : decide (1 ≤ repCountBool (x ++ [true]) x.length ∧
                              repCountBool (x ++ [true]) x.length ≤ K) = true := by
            rw [hrep]
            exact decide_eq_true_eq.mpr (hA' x.length hxlen_le_N)
          rw [hsat]
          simp only [Bool.true_and, Bool.or_eq_true]
          right
          apply ih (x ++ [true])
          · simp only [List.length_append, List.length_singleton]; omega
          · exact hpref_true
        · have hxpre_false := isPrefix_append hxpre false (by simp [hAm])
          have hrep2 := repCountBool_eq_of_prefix hxpre_false (n := x.length) (by simp)
          have hsat_false : decide (1 ≤ repCountBool (x ++ [false]) x.length ∧
                                   repCountBool (x ++ [false]) x.length ≤ K) = true := by
            rw [hrep2]
            exact decide_eq_true_eq.mpr (hA' x.length hxlen_le_N)
          rw [hsat_false]
          simp only [Bool.true_and, Bool.or_eq_true]
          left
          apply ih (x ++ [false])
          · simp only [List.length_append, List.length_singleton]; omega
          · exact hxpre_false
  have hs0 := hs (N + 1) [] (by simp) (by intro p hp; simp at hp)
  rw [hs0] at hfalse
  contradiction

/-! ### ρ(13) = 4 -/

/-- 见证 {0,1,3,4,9,11} 覆盖 [0,13] 且有序表示数 ≤ 4，故 ρ(13)≤4。 -/
lemma rhoVal_13_le_four : rhoVal 13 ≤ 4 := by
  apply rhoVal_le_of_good (A := ({0, 1, 3, 4, 9, 11} : Finset ℕ))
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

/-- K=3 无 13-基，故 ρ(13)≥4。 -/
lemma four_le_rhoVal_13 : 4 ≤ rhoVal 13 := by
  have hfalse : searchStepsG 3 13 14 [] = false := by native_decide
  by_contra h
  have hle : rhoVal 13 ≤ 3 := by omega
  rcases rhoVal_spec 13 with ⟨A, hA⟩
  have hA3 : GoodFinsetOrd 3 13 A := by
    constructor
    · exact hA.1
    · intro n hn
      exact ⟨(hA.2 n hn).1, (hA.2 n hn).2.trans hle⟩
  exact no_good_of_searchFalse hfalse hA3

/-- ρ(13)=4。 -/
lemma rhoVal_13_eq_four : rhoVal 13 = 4 := le_antisymm rhoVal_13_le_four four_le_rhoVal_13

/-! ### ρ(56) = 5 -/

/-- 见证覆盖 [0,56] 且有序表示数 ≤ 5，故 ρ(56)≤5。 -/
lemma rhoVal_56_le_five : rhoVal 56 ≤ 5 := by
  apply rhoVal_le_of_good
    (A := ({0, 1, 3, 5, 6, 8, 14, 18, 24, 25, 34, 40, 44, 50} : Finset ℕ))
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

/-- K=4 无 56-基，故 ρ(56)≥5。 -/
lemma five_le_rhoVal_56 : 5 ≤ rhoVal 56 := by
  have hfalse : searchStepsG 4 56 57 [] = false := by native_decide
  by_contra h
  have hle : rhoVal 56 ≤ 4 := by omega
  rcases rhoVal_spec 56 with ⟨A, hA⟩
  have hA4 : GoodFinsetOrd 4 56 A := by
    constructor
    · exact hA.1
    · intro n hn
      exact ⟨(hA.2 n hn).1, (hA.2 n hn).2.trans hle⟩
  exact no_good_of_searchFalse hfalse hA4

/-- ρ(56)=5。 -/
lemma rhoVal_56_eq_five : rhoVal 56 = 5 := le_antisymm rhoVal_56_le_five five_le_rhoVal_56

/-! ### ρ(70) = 6（补上界） -/

/-- 见证覆盖 [0,70] 且有序表示数 ≤ 6，故 ρ(70)≤6。 -/
lemma rhoVal_70_le_six : rhoVal 70 ≤ 6 := by
  apply rhoVal_le_of_good
    (A := ({0, 1, 3, 5, 7, 8, 17, 19, 20, 29, 30, 35, 41, 45, 51, 56, 66} : Finset ℕ))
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

/-- ρ(70)=6：下界来自 Theorem69.rho_70_ge_six（NativeRho70 内核穷举）。 -/
lemma rhoVal_70_eq_six : rhoVal 70 = 6 := le_antisymm rhoVal_70_le_six rho_70_ge_six

/-! ### 断点序列整体陈述 -/

/-- Grekos §6.4 五个断点全部内核真证。 -/
lemma rho_breakpoints_complete :
    rhoVal 5 = 2 ∧ rhoVal 6 = 3 ∧ rhoVal 13 = 4 ∧ rhoVal 56 = 5 ∧ rhoVal 70 = 6 := by
  exact ⟨rhoVal_5_eq_two, rhoVal_6_eq_three, rhoVal_13_eq_four,
    rhoVal_56_eq_five, rhoVal_70_eq_six⟩

end ErdosTuran