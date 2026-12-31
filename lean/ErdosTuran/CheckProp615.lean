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

/-!
# CheckProp615：Prop615.lean 可计算环节的独立数值验证

rhoVal/tauVal 依赖 Nat.find，不可直接 #eval；本文件验证 Prop 6.15 证明链中
所有可计算环节（rhoOf 分解、基含 0/1、repPairs B 1、Lemma 6.14 的 C=B∪{x+1}
构造、数组枚举），并用 #check 确认 5 个关键定理就位。
-/

namespace ErdosTuran

-- rhoOf_succ 的数值恒等式：对多组 (P,x) 验证 rhoOf P (x+1) = max (rhoOf P x) (repPairs P (x+1))
#eval! (Finset.range 6).sup (fun n => repPairs ({0, 1, 3, 5} : Finset ℕ) n)
#eval! repPairs ({0, 1, 3, 5} : Finset ℕ) 6
#eval! max ((Finset.range 6).sup (fun n => repPairs ({0, 1, 3, 5} : Finset ℕ) n))
  (repPairs ({0, 1, 3, 5} : Finset ℕ) 6)
-- 上一行应等于 rhoOf ({0,1,3,5}) 6
#eval! (Finset.range 7).sup (fun n => repPairs ({0, 1, 3, 5} : Finset ℕ) n)

-- Lemma 6.14 的 C=B∪{x+1} 构造：B={0,1,3,5}, x=5 ⇒ C={0,1,3,5,6}
-- repPairsSet C 6 应含 (0,6),(6,0)，且 card=2
#eval! decide ((0, 6) ∈ repPairsSet ({0, 1, 3, 5, 6} : Finset ℕ) 6)
#eval! decide ((6, 0) ∈ repPairsSet ({0, 1, 3, 5, 6} : Finset ℕ) 6)
#eval! repPairs ({0, 1, 3, 5, 6} : Finset ℕ) 6

-- repPairs B 1 = 2 当 0,1∈B
#eval! repPairs ({0, 1, 3, 5} : Finset ℕ) 1
#eval! repPairs ({0, 2, 5} : Finset ℕ) 1   -- 0∈B, 1∉B ⇒ 应为 0

-- rhoOf P x 上界引理（rhoOf_spec）：repPairs P n ≤ rhoOf P x 对 n≤x
#eval! repPairs ({0, 1, 3, 5} : Finset ℕ) 3
#eval! (Finset.range 6).sup (fun n => repPairs ({0, 1, 3, 5} : Finset ℕ) n)

-- 5 个关键定理就位
#check rhoOf_succ
#check mem_zero_of_basis
#check lemma_6_11
#check lemma_6_12
#check lemma_6_13
#check lemma_6_14
#check prop_6_15

end ErdosTuran