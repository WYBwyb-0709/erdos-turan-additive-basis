import ErdosTuran.Sigma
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

/-!
# Sigma.lean 的交叉验证

sigmaVal/tauVal 用 Nat.find（Classical.choice），不可 #eval；
故验证**证明链的可计算环节**：sOf/rhoOf/alphaOf（经传递依赖用 #eval! 求值），
以及 sigma 见证有限基 sOf ≤ n 的具体实例。关键定理用 #check 确认就位。
-/

namespace ErdosTuran

/-! ## 1. σ 见证基 [0,n−1] 的 sOf ≤ n（可计算验证） -/

/-- sOf (range n) ≤ n 的具体数值检查（n=1..8）。 -/
def checkSigmaWitness (n : ℕ) : Bool := decide (sOf (Finset.range n) ≤ n)

#eval! checkSigmaWitness 1
#eval! checkSigmaWitness 2
#eval! checkSigmaWitness 3
#eval! checkSigmaWitness 4
#eval! checkSigmaWitness 5
#eval! checkSigmaWitness 6
#eval! checkSigmaWitness 7
#eval! checkSigmaWitness 8

/-! ## 2. Lemma 3.16 下界的可计算环节：截断保持覆盖、s 不增 -/

-- 有限基 P={0,1,3,5}（sup=5），截断到 [0,3] 仍是 [0,3] 基
def checkTruncCover (P : Finset ℕ) (N : ℕ) : Bool :=
  let P' := P.filter (fun a => a ≤ N)
  (((Finset.range (N + 1)).filter (fun n => decide (1 ≤ repPairs P' n))).card = N + 1)

#eval! checkTruncCover ({0, 1, 3, 5} : Finset ℕ) 3
#eval! checkTruncCover ({0, 1, 3, 5} : Finset ℕ) 5
#eval! checkTruncCover ({0, 2, 5, 9} : Finset ℕ) 4

-- sOf 截断不增
def checkTruncSOf (P : Finset ℕ) (N : ℕ) : Bool :=
  decide (sOf (P.filter (fun a => a ≤ N)) ≤ sOf P)

#eval! checkTruncSOf ({0, 1, 3, 5} : Finset ℕ) 3
#eval! checkTruncSOf ({0, 1, 3, 5} : Finset ℕ) 5

/-! ## 3. 上界算术恒等式：8·tri(n)+1 = (2n+1)² -/

-- eight_tri_minus 的可计算验证（n=1..10）
def checkTriArith (n : ℕ) : Bool :=
  decide (8 * (n * (n + 1) / 2 - 1) + 9 = (2 * n + 1) ^ 2)

#eval! (List.range 10).tail.all checkTriArith

/-! ## 4. repPairs_range_le（σ 见证 base 的计数上界） -/

def checkRangeCount (n m : ℕ) : Bool := decide (repPairs (Finset.range n) m ≤ n)

#eval! checkRangeCount 5 5
#eval! checkRangeCount 5 8
#eval! checkRangeCount 6 6

/-! ## 5. 关键定理就位确认 -/

#check sigmaVal_spec_basis
#check sigmaVal_le_sOf
#check one_le_sigmaVal
#check sigmaVal_le_self
#check tau_pred_le_sigmaVal
#check sigmaVal_le_tau_tri
#check sigmaVal_mono
#check sigma_bounded_iff_tau_bounded
#check conjecture_iff_sigma_unbounded

end ErdosTuran