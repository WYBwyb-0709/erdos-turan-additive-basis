import ErdosTuran.TwoBoundedSetup

/-!
# 2-bounded 分解的区间局部化与 Ramsey 着色（M3 第六阶段）

固定 `N`、令 `B = f N + 1`，指数取自等差列 `apF B R i = (i+1)(B+2)`。
对任意 `N` 元子集 `U ⊆ Fin R`，令 `n_U = ∑_{i∈U} 2^{apF B R i}`，
由 2-bounded 性取 `x, y ∈ A`、`n_U = x + y`、`|S(x) ∪ S(y)| ≤ f N = B-1`。

结合 `BinaryCarry` 得：
* `S(x) ∪ S(y)` 落入 `⋃_{i∈U} apInterval B (apF B R i)`，且每个窗口都被命中；
* 因而 `x` 或 `y` 至少命中 `N/2` 个窗口；
* 选取命中数较多者并编码窗口位模式，得到有限着色 `twoBoundedColor`。

零 sorry、零自定义 axiom。
-/

namespace ErdosTuran

/-- `Fin R` 上的等差指数列。 -/
def apF (B R : ℕ) (i : Fin R) : ℕ := ap B (i : ℕ)

lemma apF_strictMono (B R : ℕ) : StrictMono (apF B R) := by
  intro i j hij
  exact ap_strictMono B hij

lemma apF_injective (B R : ℕ) : Function.Injective (apF B R) := (apF_strictMono B R).injective

lemma apF_ge (B R : ℕ) (i : Fin R) : B + 2 ≤ apF B R i := ap_ge B (i : ℕ)

lemma apFInterval_pairwise_disjoint (B R : ℕ) :
    Set.PairwiseDisjoint ((Finset.univ : Finset (Fin R)) : Set (Fin R))
      (fun i => apInterval B (apF B R i)) := by
  intro i hi j hj hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact apInterval_disjoint hlt
  · exact (apInterval_disjoint hgt).symm

/-! #### 局部化推论 -/

lemma hitWindow_iff_patternAt_ne_empty {B k x : ℕ} (hk : B ≤ k) :
    (∃ t ∈ binSupport x, t ∈ apInterval B k) ↔ patternAt B k x ≠ ∅ := by
  constructor
  · rintro ⟨t, htS, htI⟩
    have htge := (mem_apInterval.mp htI).1
    have htle := (mem_apInterval.mp htI).2
    let j : Fin (B + 1) := ⟨t - (k - B), by omega⟩
    have hjval : k - B + (j : ℕ) = t := by dsimp [j]; omega
    intro hempty
    have hj : j ∈ patternAt B k x := by
      simp only [patternAt, Finset.mem_filter, Finset.mem_univ, true_and, hjval]
      exact htS
    simp [hempty] at hj
  · intro hne
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hjS : k - B + (j : ℕ) ∈ binSupport x := (Finset.mem_filter.mp hj).2
    refine ⟨k - B + (j : ℕ), hjS, ?_⟩
    have hjlt := j.isLt
    exact mem_apInterval.mpr ⟨by omega, by omega⟩

/-- 对 `n = ∑_{i∈U} 2^{apF B R i}` 的 2-bounded 分解，把 `BinaryCarry` 的局部化
    翻译成窗口覆盖与窗口命中。 -/
lemma two_bounded_localization {A : Set ℕ} {f : ℕ → ℕ} (_h2f : IsBoundedBy A f)
    {N B R : ℕ} (hB : f N + 1 = B)
    (U : Finset (Fin R)) (_hUcard : U.card = N)
    {x y : ℕ} (_hx : x ∈ A) (_hy : y ∈ A)
    (hsum : U.sum (fun i => 2 ^ (apF B R i)) = x + y)
    (hbd : (binSupport x ∪ binSupport y).card ≤ f N) :
    (binSupport x ∪ binSupport y ⊆
        U.biUnion (fun i => apInterval B (apF B R i))) ∧
    (∀ i ∈ U, ∃ t ∈ binSupport x ∪ binSupport y, t ∈ apInterval B (apF B R i)) := by
  classical
  let T := binSupport x ∪ binSupport y
  have hK : binSupport (x + y) = U.image (apF B R) := by
    rw [← hsum]
    exact binSupport_sum_two_pow_image (apF B R) (apF_injective B R) U
  constructor
  · intro t ht
    obtain ⟨k, hkK, htk, hdist⟩ := support_localized ht
    have hkimg : k ∈ U.image (apF B R) := by rwa [← hK]
    rcases Finset.mem_image.mp hkimg with ⟨i, hiU, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨i, hiU, ?_⟩
    have hbd' : T.card ≤ f N := by simpa [T] using hbd
    have hBcard : T.card ≤ B - 1 := by omega
    have htle : apF B R i - t ≤ B - 1 := by
      have : apF B R i - t ≤ T.card := hdist
      omega
    exact mem_apInterval.mpr ⟨by omega, htk⟩
  · intro i hiU
    have hkK : apF B R i ∈ binSupport (x + y) := by
      rw [hK]
      exact Finset.mem_image.mpr ⟨i, hiU, rfl⟩
    obtain ⟨t, htT, hcase⟩ := support_hits_interval hkK
    refine ⟨t, htT, ?_⟩
    rcases hcase with rfl | ⟨_, rfl⟩
    · exact mem_apInterval.mpr ⟨by
        have := apF_ge B R ⟨i, by omega⟩
        omega, by omega⟩
    · exact mem_apInterval.mpr ⟨by
        have := apF_ge B R ⟨i, by omega⟩
        omega, by omega⟩

/-! #### 命中计数与有限着色 -/

/-- 窗口 `apInterval B (apF B R i)` 被 `x` 命中。 -/
def HitWindow (B : ℕ) (x : ℕ) (i : ℕ) : Prop :=
  ∃ t ∈ binSupport x, t ∈ apInterval B i

lemma hitWindow_or_of_localization {B R : ℕ} (U : Finset (Fin R)) (x y : ℕ)
    (hhit : ∀ i ∈ U, ∃ t ∈ binSupport x ∪ binSupport y, t ∈ apInterval B (apF B R i)) :
    ∀ i ∈ U, HitWindow B x (apF B R i) ∨ HitWindow B y (apF B R i) := by
  intro i hiU
  obtain ⟨t, htT, hti⟩ := hhit i hiU
  rcases Finset.mem_union.mp htT with htx | hty
  · exact Or.inl ⟨t, htx, hti⟩
  · exact Or.inr ⟨t, hty, hti⟩

noncomputable def hitCount {R : ℕ} (B : ℕ) (x : ℕ) (U : Finset (Fin R)) : ℕ := by
  classical
  exact (U.filter (fun i => HitWindow B x (apF B R i))).card

lemma hitCount_add_ge_card {B R : ℕ} (U : Finset (Fin R)) (x y : ℕ)
    (hhit : ∀ i ∈ U, ∃ t ∈ binSupport x ∪ binSupport y, t ∈ apInterval B (apF B R i)) :
    U.card ≤ hitCount B x U + hitCount B y U := by
  classical
  have hsub : U ⊆ (U.filter (fun i => HitWindow B x (apF B R i))) ∪
      (U.filter (fun i => HitWindow B y (apF B R i))) := by
    intro i hiU
    rcases hitWindow_or_of_localization U x y hhit i hiU with hx | hy
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hiU, hx⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hiU, hy⟩))
  have hcard := Finset.card_le_card hsub
  simpa [hitCount] using hcard.trans (Finset.card_union_le _ _)

/-! #### 2-bounded 分解的典范选择 -/

noncomputable def pickX {A : Set ℕ} {f : ℕ → ℕ} (h2f : IsBoundedBy A f) (n : ℕ) : ℕ :=
  Classical.choose (h2f n)

noncomputable def pickY {A : Set ℕ} {f : ℕ → ℕ} (h2f : IsBoundedBy A f) (n : ℕ) : ℕ :=
  Classical.choose (Classical.choose_spec (h2f n)).2

lemma pickX_mem {A : Set ℕ} {f : ℕ → ℕ} (h2f : IsBoundedBy A f) (n : ℕ) :
    pickX h2f n ∈ A := (Classical.choose_spec (h2f n)).1

lemma pickY_mem {A : Set ℕ} {f : ℕ → ℕ} (h2f : IsBoundedBy A f) (n : ℕ) :
    pickY h2f n ∈ A := (Classical.choose_spec (Classical.choose_spec (h2f n)).2).1

lemma pick_sum {A : Set ℕ} {f : ℕ → ℕ} (h2f : IsBoundedBy A f) (n : ℕ) :
    n = pickX h2f n + pickY h2f n :=
  (Classical.choose_spec (Classical.choose_spec (h2f n)).2).2.1

lemma pick_bd {A : Set ℕ} {f : ℕ → ℕ} (h2f : IsBoundedBy A f) (n : ℕ) :
    (binSupport (pickX h2f n) ∪ binSupport (pickY h2f n)).card ≤ f (binSupport n).card :=
  (Classical.choose_spec (Classical.choose_spec (h2f n)).2).2.2

/-- 2-bounded 着色的颜色类型：选择 x/y 与 N 个窗口位模式。 -/
abbrev ColorType (N B : ℕ) := Bool × (Fin N → Finset (Fin (B + 1)))

/-- 由 2-bounded 分解定义的 N-子集着色。 -/
noncomputable def twoBoundedColor {A : Set ℕ} {f : ℕ → ℕ} (h2f : IsBoundedBy A f)
    (N B R : ℕ) (hB : f N + 1 = B) (U : Finset (Fin R)) (hUcard : U.card = N) :
    ColorType N B :=
  let nU := U.sum (fun i => 2 ^ (apF B R i))
  let x := pickX h2f nU
  let y := pickY h2f nU
  have hsup : binSupport nU = U.image (apF B R) :=
    binSupport_sum_two_pow_image (apF B R) (apF_injective B R) U
  have hbd : (binSupport x ∪ binSupport y).card ≤ f N := by
    have := pick_bd h2f nU
    have hcard : (U.image (apF B R)).card = N := by
      rw [Finset.card_image_of_injective _ (apF_injective B R), hUcard]
    simpa [x, y, hsup, hcard] using this
  let hloc := two_bounded_localization h2f hB U hUcard (pickX_mem h2f nU) (pickY_mem h2f nU)
    (by simpa [nU, x, y] using pick_sum h2f nU) hbd
  let useX : Bool := decide (hitCount B x U ≥ hitCount B y U)
  let a := if useX then x else y
  (useX, fun i : Fin N => patternAt B (apF B R (U.orderEmbOfFin hUcard i)) a)

end ErdosTuran
