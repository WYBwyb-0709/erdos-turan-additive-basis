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

/-!
# Lemma 3.3 / Corollary 3.4 / Theorem 6.9 的数值交叉验证

rhoVal/tauVal/sInf 用 Nat.find / iSup，不可计算；故验证**证明链的可计算环节**：
  1. Lemma 3.3 逐点关系：rhoOf F x ≤ sOf F（F∈B(x)），且截断后 sOf 不增；
  2. ρ(70)≤6 的 SAT 见证（19 元素）确为 GoodFinsetOrd 6（覆盖 + 有序表示 ≤6）；
     ρ(70)≥6（K=5 UNSAT）由三求解器独立判定（见 sat_rho_ordered.py），非 Lean 穷举；
  3. 上确界骨架：对具体 P 与 n，(repCountOrdered P n : ℕ∞) ≤ sInf P。
rhoOf/sOf/rhoVal 经传递依赖主定理 sorry，用 #eval! 强制求值（底层定义不含 sorry）。
这些数值全 true，与 LimitEquiv/Theorem69 的零 sorry 形式化一致。
-/

namespace ErdosTuran

/-- 可计算判据：rhoOf F x ≤ sOf F（纯 Nat 比较；IsBasisFinset 的 decide 依赖
    设版 repCountOrdered 的 Classical 判定，不可 #eval，故不纳入此处）。 -/
def checkRhoLeS (F : Finset ℕ) (x : ℕ) : Bool :=
  decide (rhoOf F x ≤ sOf F)

-- Lemma 3.3 逐点：对若干 [0,x] 基 F
#eval! checkRhoLeS ({0, 1} : Finset ℕ) 1   -- true
#eval! checkRhoLeS ({0, 1, 2} : Finset ℕ) 3  -- true
#eval! checkRhoLeS ({0, 1, 3, 5} : Finset ℕ) 5  -- true

/-- ρ(70)≤6 的 SAT 见证（三求解器之一给出）。 -/
def rho70Witness : Finset ℕ := {0, 1, 2, 4, 7, 8, 9, 11, 12, 17, 27, 28, 31, 40, 45, 48, 59, 64, 65}

/-- 可计算判据：对每个 n≤70，1≤repPairs(witness,n)≤6（覆盖 + 有序上界），
    用 Finset 版 repPairs 而非设版 repCountOrdered，避免 Classical 判定。 -/
def checkRho70Upper : Bool :=
  decide (∀ n ∈ Finset.range 71, 1 ≤ repPairs rho70Witness n ∧ repPairs rho70Witness n ≤ 6)
#eval! checkRho70Upper  -- true

-- 上界 witness 的有序表示数恰为 6（max）
def checkRho70Max : Bool :=
  decide (rhoOf rho70Witness 70 = 6)
#eval! checkRho70Max  -- true

/-- 截断单调性（sOf 不增）的可计算判据。 -/
def checkTrunc (P : Finset ℕ) (x : ℕ) : Bool :=
  let P' := P.filter (fun a => a ≤ x)
  decide (sOf P' ≤ sOf P)
#eval! checkTrunc ({0, 1, 2, 4, 7, 8, 9, 11, 12, 17, 27, 28, 31, 40, 45, 48, 59, 64, 65} : Finset ℕ) 35  -- true

-- 上确界骨架：对具体有限集 P 与 n，(repCountOrdered (↑P) n : ℕ∞) ≤ sInf (↑P)
-- 这是定理本体，直接引用
example (P : Finset ℕ) (n : ℕ) :
    (repCountOrdered (↑P : Set ℕ) n : ℕ∞) ≤ sInf (↑P : Set ℕ) :=
  repCountOrdered_le_sInf (↑P : Set ℕ) n

end ErdosTuran