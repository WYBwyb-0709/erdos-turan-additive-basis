import ErdosTuran.TwoBoundedRead

/-!
# 窗口模式之和的二进制支撑（M3 第七阶段 D0）

由于 `apF` 的窗口两两不交，各窗口模式值之和的二进制支撑恰为各支撑之并。
本文件给出 `binSupport_sum_valPattern` 与若干配套引理。
-/

namespace ErdosTuran

open scoped BigOperators
open Finset

/-- 窗口模式值的支撑落在对应窗口内。 -/
lemma binSupport_valPattern_subset {B k : ℕ} (hk : B ≤ k)
    (p : Finset (Fin (B + 1))) :
    binSupport (valPattern B k p) ⊆ apInterval B k := by
  rw [binSupport_valPattern]
  intro t ht
  rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
  have hjlt := j.isLt
  exact mem_apInterval.mpr ⟨by omega, by omega⟩

/-- 非空模式的支撑非空。 -/
lemma binSupport_valPattern_nonempty {B k : ℕ} {p : Finset (Fin (B + 1))} (hp : p ≠ ∅) :
    (binSupport (valPattern B k p)).Nonempty := by
  rw [binSupport_valPattern]
  obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hp
  exact ⟨_, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩

/-- 不交窗口上一族模式值之和的二进制支撑等于各支撑之并。 -/
lemma binSupport_sum_valPattern {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : ℕ} (k : ι → ℕ) (p : ι → Finset (Fin (B + 1)))
    (hdisj : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint (fun i => apInterval B (k i)))
    (hk : ∀ i, B ≤ k i) :
    binSupport (∑ i : ι, valPattern B (k i) (p i)) =
      Finset.univ.biUnion (fun i => binSupport (valPattern B (k i) (p i))) := by
  classical
  set S : ι → Finset ℕ := fun i => binSupport (valPattern B (k i) (p i)) with hS
  have hval : ∀ i, valPattern B (k i) (p i) = (S i).sum (fun t => 2 ^ t) := by
    intro i
    have h : (S i).sum (fun t => 2 ^ t) = valPattern B (k i) (p i) := by
      simp [hS, binSupport]
    exact h.symm
  have hSdisj : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint S := by
    intro i _ j _ hij
    change Disjoint (binSupport (valPattern B (k i) (p i)))
      (binSupport (valPattern B (k j) (p j)))
    rw [Finset.disjoint_left]
    intro t hti htj
    have h1 := binSupport_valPattern_subset (hk i) (p i) hti
    have h2 := binSupport_valPattern_subset (hk j) (p j) htj
    have hd := hdisj (by simp : i ∈ ((Finset.univ : Finset ι) : Set ι))
      (by simp : j ∈ ((Finset.univ : Finset ι) : Set ι)) hij
    exact Finset.disjoint_left.mp hd h1 h2
  calc binSupport (∑ i : ι, valPattern B (k i) (p i))
      = binSupport (∑ i : ι, (S i).sum (fun t => 2 ^ t)) := by
          simp only [hval]
    _ = binSupport ((Finset.univ.biUnion S).sum (fun t => 2 ^ t)) := by
          rw [Finset.sum_biUnion hSdisj]
    _ = Finset.univ.biUnion S := by
          rw [binSupport_sum_two_pow]

/-- 窗口不交时，`t` 落入某窗口的指标唯一。 -/
lemma apInterval_index_unique {B R : ℕ} (i j : Fin R) (t : ℕ)
    (hti : t ∈ apInterval B (apF B R i)) (htj : t ∈ apInterval B (apF B R j)) : i = j := by
  by_contra hne
  have hd := apFInterval_pairwise_disjoint B R (by simp : i ∈ ((Finset.univ : Finset (Fin R)) : Set (Fin R)))
    (by simp : j ∈ ((Finset.univ : Finset (Fin R)) : Set (Fin R))) hne
  exact Finset.disjoint_left.mp hd hti htj

/-- 某个数在 `apF` 窗口中的命中集合。 -/
noncomputable def hitSet (B R : ℕ) (x : ℕ) : Finset (Fin R) :=
  Finset.univ.filter (fun i : Fin R => ∃ t ∈ binSupport x, t ∈ apInterval B (apF B R i))

end ErdosTuran
