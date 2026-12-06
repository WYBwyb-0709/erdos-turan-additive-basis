import Mathlib
import ErdosTuran.MixRadix

noncomputable section
open Classical

/-!
# Lemma 5.4 的数值交叉验证

对若干具体 (A,B,d,q,e) 用 #eval 直接计算恒等式两边：
  repPairs (mixRadix A B d) (d*q+e) = repPairs A e * repPairs B q
                                    + repPairs A (d+e) * repPairs B (q-1)
全为 true 则确认形式化定义与论文恒等式一致。repPairs/mixRadix 均可计算。
-/

namespace ErdosTuran

-- A = {0,1,2}, B = {0,1,3}, d = 4 (> max A = 2)
def testA : Finset ℕ := {0, 1, 2}
def testB : Finset ℕ := {0, 1, 3}

def checkLemma (A B : Finset ℕ) (d q e : ℕ) : Bool :=
  decide (repPairs (mixRadix A B d) (d * q + e) =
    repPairs A e * repPairs B q + repPairs A (d + e) * repPairs B (q - 1))

-- q=1, e=0..3
#eval checkLemma testA testB 4 1 0   -- true
#eval checkLemma testA testB 4 1 1   -- true
#eval checkLemma testA testB 4 1 2   -- true
#eval checkLemma testA testB 4 1 3   -- true
-- q=2,3
#eval checkLemma testA testB 4 2 0   -- true
#eval checkLemma testA testB 4 3 2   -- true
-- 另一组参数 A={0,2}, B={0,1,2}, d=5
#eval checkLemma ({0,2} : Finset ℕ) ({0,1,2} : Finset ℕ) 5 2 1  -- true

end ErdosTuran
