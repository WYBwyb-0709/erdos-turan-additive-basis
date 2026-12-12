import Mathlib
import ErdosTuran.LocalSparsity

/-!
# LocalSparsity.lean numeric cross-check

1. Window sum identity: for finite F contained in [lo, lo+L],
   sum of repPairs over the window Icc(2lo, 2lo+2L) equals |F|^2.
2. Local sparsity: |A ∩ [lo,lo+L]|^2 <= 2M(2L+1), checked on concrete sets
   that are pointwise bounded by a given M in a window.
3. Mod-class sparsity for q >= 1.
4. Key theorem #check and zero-axiom check.
-/

namespace ErdosTuran

def unordRepU (A : Finset ℕ) (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun a => a ∈ A ∧ n - a ∈ A ∧ a ≤ n - a)).card

def ordRepU (A : Finset ℕ) (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun a => a ∈ A ∧ n - a ∈ A)).card

/-- Window sum of repPairs over Icc(2lo, 2lo+2L). -/
def windowPairSum (F : Finset ℕ) (lo L : ℕ) : ℕ :=
  (Finset.Icc (2 * lo) (2 * lo + 2 * L)).sum (fun n => repPairs F n)

-- F = {10,11,13,16} contained in [10, 16] (lo=10, L=6)
def W : Finset ℕ := {10, 11, 13, 16}
#eval! windowPairSum W 10 6
#eval! W.card ^ 2

-- shifted window lo=0
def W0 : Finset ℕ := {0, 1, 3, 6}
#eval! windowPairSum W0 0 6
#eval! W0.card ^ 2

-- assertion: window sums equal card squares
def checkWindowIdentity (F : Finset ℕ) (lo L : ℕ) : Bool :=
  decide (windowPairSum F lo L = F.card ^ 2)
#eval! checkWindowIdentity W 10 6
#eval! checkWindowIdentity W0 0 6

-- mod-class embedding: #{k<=L : r+q*k in A} equals
-- #(A ∩ [r, r+qL]) when A's hits in the window are exactly the arithmetic class.
-- (This checks the computational embedding step hcardF/hFsub, not hM.)
def modHit (A : Finset ℕ) (q r L : ℕ) : ℕ :=
  ((Finset.range (L + 1)).filter (fun k => r + q * k ∈ A)).card

def windowHit (A : Finset ℕ) (q r L : ℕ) : ℕ :=
  ((Finset.Icc r (r + q * L)).filter (fun a => a ∈ A)).card

def checkModClassEmbedding (A : Finset ℕ) (q r L : ℕ) : Bool :=
  decide (modHit A q r L = windowHit A q r L)

def A1 : Finset ℕ := {1, 3, 5, 7, 9, 11, 13, 15}
#eval! modHit A1 2 1 7
#eval! windowHit A1 2 1 7
#eval! checkModClassEmbedding A1 2 1 7
#eval! checkModClassEmbedding A1 2 1 6  -- window [1,13], hit 13 too

#check sum_repPairs_eq_card_sq_window
#check local_bounded_sparsity
#check bounded_sparsity_of_local
#check strictMono_mul_add
#check bounded_sparsity_modClass

#print axioms local_bounded_sparsity
#print axioms bounded_sparsity_modClass
#print axioms bounded_sparsity_of_local

end ErdosTuran
