import ErdosTuran.TwoBoundedFill

/-!
# 2-bounded 着色的读回值（M3 第七阶段 C）

对有限颜色 `pat : Fin N → Finset (Fin (B+1))` 与 `N` 元集 `U ⊆ Fin R`，定义
`readVal N B R pat U hU = ∑ i, valPattern B (apF B R (u_i)) (pat i)`，
其中 `u_i = U.orderEmbOfFin hU i`。

若 `pat` 来自 `twoBoundedColor`（即 `U` 的 2-bounded 分解所给的窗口位模式），
则 `readVal` 恰等于该分解中被选出的那个 `a ∈ A`（`colorA`），特别地在 `A` 中。

零 sorry、零自定义 axiom。
-/

namespace ErdosTuran

open scoped BigOperators
open Finset

/-- 读回值：按颜色 `pat` 从 `U` 的窗口位置重建整数。 -/
noncomputable def readVal (N B R : ℕ) (pat : Fin N → Finset (Fin (B + 1)))
    (U : Finset (Fin R)) (hU : U.card = N) : ℕ :=
  ∑ i : Fin N, valPattern B (apF B R (U.orderEmbOfFin hU i)) (pat i)

lemma readVal_def (N B R : ℕ) (pat : Fin N → Finset (Fin (B + 1)))
    (U : Finset (Fin R)) (hU : U.card = N) :
    readVal N B R pat U hU =
      ∑ i : Fin N, valPattern B (apF B R (U.orderEmbOfFin hU i)) (pat i) := rfl

lemma valPattern_empty (B k : ℕ) : valPattern B k ∅ = 0 := by
  simp [valPattern]

/-- `twoBoundedColor` 第一分量（选择 x 或 y 的布尔位）。 -/
noncomputable def colorBit {A : Set ℕ} {f : ℕ → ℕ} (h2f : IsBoundedBy A f)
    (B R : ℕ) (U : Finset (Fin R)) : Bool :=
  decide (hitCount B (pickX h2f (U.sum (fun i => 2 ^ (apF B R i)))) U ≥
          hitCount B (pickY h2f (U.sum (fun i => 2 ^ (apF B R i)))) U)

/-- `twoBoundedColor` 选出的 `a ∈ A`。 -/
noncomputable def colorA {A : Set ℕ} {f : ℕ → ℕ} (h2f : IsBoundedBy A f)
    (B R : ℕ) (U : Finset (Fin R)) : ℕ :=
  if colorBit h2f B R U then pickX h2f (U.sum (fun i => 2 ^ (apF B R i)))
    else pickY h2f (U.sum (fun i => 2 ^ (apF B R i)))

lemma twoBoundedColor_fst {A : Set ℕ} {f : ℕ → ℕ} (h2f : IsBoundedBy A f)
    {N B R : ℕ} (hB : f N + 1 = B) (U : Finset (Fin R)) (hU : U.card = N) :
    (twoBoundedColor h2f N B R hB U hU).1 = colorBit h2f B R U := by
  unfold twoBoundedColor colorBit
  rfl

lemma twoBoundedColor_snd {A : Set ℕ} {f : ℕ → ℕ} (h2f : IsBoundedBy A f)
    {N B R : ℕ} (hB : f N + 1 = B) (U : Finset (Fin R)) (hU : U.card = N)
    (i : Fin N) :
    (twoBoundedColor h2f N B R hB U hU).2 i =
      patternAt B (apF B R (U.orderEmbOfFin hU i)) (colorA h2f B R U) := by
  unfold twoBoundedColor colorA colorBit
  rfl

lemma colorA_mem {A : Set ℕ} {f : ℕ → ℕ} (h2f : IsBoundedBy A f)
    (B R : ℕ) (U : Finset (Fin R)) : colorA h2f B R U ∈ A := by
  unfold colorA colorBit
  split_ifs with h
  · exact pickX_mem h2f _
  · exact pickY_mem h2f _

/-- 关键恒等式：`readVal` 读回 `colorA`。 -/
lemma readVal_twoBoundedColor {A : Set ℕ} {f : ℕ → ℕ} (h2f : IsBoundedBy A f)
    {N B R : ℕ} (hB : f N + 1 = B) (U : Finset (Fin R)) (hU : U.card = N) :
    readVal N B R (twoBoundedColor h2f N B R hB U hU).2 U hU = colorA h2f B R U := by
  classical
  set a : ℕ := colorA h2f B R U with ha
  set nU : ℕ := U.sum (fun i => 2 ^ (apF B R i)) with hnU
  -- 目标：Σ_i valPattern (u_i) (patternAt (u_i) a) = a
  have hgoal : readVal N B R (twoBoundedColor h2f N B R hB U hU).2 U hU =
      ∑ i : Fin N, valPattern B (apF B R (U.orderEmbOfFin hU i))
        (patternAt B (apF B R (U.orderEmbOfFin hU i)) a) := by
    unfold readVal
    apply Finset.sum_congr rfl
    intro i _
    rw [twoBoundedColor_snd h2f hB U hU i]
  rw [hgoal]
  -- 局部化：binSupport a ⊆ ⋃ 窗口
  have hsup : binSupport nU = U.image (apF B R) := by
    rw [hnU]
    exact binSupport_sum_two_pow_image (apF B R) (apF_injective B R) U
  have hbd : (binSupport (pickX h2f nU) ∪ binSupport (pickY h2f nU)).card ≤ f N := by
    have hb := pick_bd h2f nU
    have hcard : (U.image (apF B R)).card = N := by
      rw [Finset.card_image_of_injective _ (apF_injective B R), hU]
    rw [hsup, hcard] at hb
    exact hb
  have hloc := two_bounded_localization h2f hB U hU
    (pickX_mem h2f nU) (pickY_mem h2f nU)
    (by rw [hnU]; exact pick_sum h2f nU) hbd
  have hsub : binSupport a ⊆ U.biUnion (fun i => apInterval B (apF B R i)) := by
    intro t ht
    have ha' : a = pickX h2f nU ∨ a = pickY h2f nU := by
      rw [ha]
      unfold colorA
      split_ifs with h
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases ha' with h | h <;> rw [h] at ht
    · exact hloc.1 (Finset.mem_union_left _ ht)
    · exact hloc.1 (Finset.mem_union_right _ ht)
  -- 用窗口分解引理
  have hdecomp := eq_sum_valPattern_of_support_subset (P := apF B R)
    (apF_ge B R) (apFInterval_pairwise_disjoint B R) U a hsub
  rw [← sum_orderEmb U hU
    (fun i => valPattern B (apF B R i) (patternAt B (apF B R i) a))]
  exact hdecomp.symm

/-- 读回值属于 `A`。 -/
lemma readVal_twoBoundedColor_mem {A : Set ℕ} {f : ℕ → ℕ} (h2f : IsBoundedBy A f)
    {N B R : ℕ} (hB : f N + 1 = B) (U : Finset (Fin R)) (hU : U.card = N) :
    readVal N B R (twoBoundedColor h2f N B R hB U hU).2 U hU ∈ A := by
  rw [readVal_twoBoundedColor h2f hB U hU]
  exact colorA_mem h2f B R U

end ErdosTuran
