import Mathlib
import ErdosTuran.NoLongAP

/-!
# NoLongAP.lean (bounded representation forbids long AP) numeric cross-check

1. Computable Finset unordered/ordered representation counts verify the AP anchor bound:
   for A containing the chain a, a+d, ..., a+2Md, at n=2a+2Md we have
   r_A(n) >= M+1 and R_A(n) >= 2M+1.
2. Three concrete AP chains checked (even, odd, step-3).
3. Key theorem #check and zero-axiom check.
-/

namespace ErdosTuran

def unordRep (A : Finset ℕ) (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun a => a ∈ A ∧ n - a ∈ A ∧ a ≤ n - a)).card

def ordRep2 (A : Finset ℕ) (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun a => a ∈ A ∧ n - a ∈ A)).card

/-- All anchors i=0..M land in A and satisfy a+i*d <= a+(2M-i)*d. -/
def checkAnchors (A : Finset ℕ) (a d M : ℕ) : Bool :=
  decide (∀ i ∈ Finset.range (M + 1),
    a + i * d ∈ A ∧ a + (2 * M - i) * d ∈ A ∧ a + i * d ≤ a + (2 * M - i) * d)

/-- r_A(2a+2Md) >= M+1 and R_A(2a+2Md) >= 2M+1. -/
def checkAPLower (A : Finset ℕ) (a d M : ℕ) : Bool :=
  let n := 2 * a + 2 * M * d
  decide (M + 1 ≤ unordRep A n ∧ 2 * M + 1 ≤ ordRep2 A n)

-- even chain a=0,d=2,M=4: {0,2,...,16}, n=16, r=5, R=9
def Ev : Finset ℕ := {0, 2, 4, 6, 8, 10, 12, 14, 16}
#eval! checkAnchors Ev 0 2 4
#eval! checkAPLower Ev 0 2 4
#eval! unordRep Ev 16
#eval! ordRep2 Ev 16

-- odd chain a=1,d=2,M=3: {1,3,...,13}, n=14, r=4, R=7
def Od : Finset ℕ := {1, 3, 5, 7, 9, 11, 13}
#eval! checkAnchors Od 1 2 3
#eval! checkAPLower Od 1 2 3
#eval! unordRep Od 14
#eval! ordRep2 Od 14

-- step-3 chain a=1,d=3,M=2: {1,4,7,10,13}, n=14, r=3, R=5
def A3 : Finset ℕ := {1, 4, 7, 10, 13}
#eval! checkAnchors A3 1 3 2
#eval! checkAPLower A3 1 3 2
#eval! unordRep A3 14
#eval! ordRep2 A3 14

#check ap_ordered_repCount_lower
#check ap_repCount_lower
#check bounded_repCount_no_long_ap
#check bounded_repCount_no_long_run
#check isBounded_no_long_ap
#check arbitrarily_long_ap_not_bounded
#check long_ap_forces_large_repCount

#print axioms bounded_repCount_no_long_ap
#print axioms ap_repCount_lower

end ErdosTuran
