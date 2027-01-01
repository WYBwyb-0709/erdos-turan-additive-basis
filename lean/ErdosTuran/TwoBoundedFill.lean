import ErdosTuran.TwoBoundedRamsey

/-!
# 齐次集中的“按位填充”引理（M3 第七阶段 B）

给定 `Z ⊆ Fin L`、锚点 `q 0 < ... < q (s-1) ∈ Z`（在 `Z` 中的秩 `P t` 满足
相邻差至少 `N+1`、首尾余量至少 `N`），以及任意 `s` 元位置集 `J ⊆ Fin N`，
构造 `U ⊆ Z`、`U.card = N`，使得 `q t` 恰好位于 `U` 的第 `J.orderEmbOfFin t` 位。

证明思路：把 `Z` 按锚点切成 `s+1` 个“带”
`(-∞, q 0)`, `(q 0, q 1)`, …, `(q (s-1), +∞)`，
在每个带中任取 `g_t` 个元素（`g_0 = j_0`, `g_t = j_t - j_{t-1} - 1`, `g_s = N-1-j_{s-1}`），
与锚点一起构成 `U`。带足够大由秩间距假设保证，计数由望远镜求和保证。

零 sorry、零自定义 axiom。
-/

namespace ErdosTuran

open scoped BigOperators
open Finset

/-- 填充引理（秩形式）。 -/
lemma exists_fill_in_Z
    {L : ℕ} {Z : Finset (Fin L)} {nRow : ℕ} (hZ : Z.card = nRow)
    {N s : ℕ} (hs : s ≤ N) (hN : 0 < N) (hspos : 0 < s)
    (q : ℕ → Fin L) (hqZ : ∀ t, t < s → q t ∈ Z)
    (hqmono : ∀ {a b : ℕ}, a < b → b < s → q a < q b)
    (P : ℕ → ℕ) (hrank : ∀ t, t < s → (Z.filter (fun x => x < q t)).card = P t)
    (hgap : ∀ t, t + 1 < s → P t + N + 1 ≤ P (t + 1))
    (hhead : N ≤ P 0)
    (htail : P (s - 1) + N + 1 ≤ nRow)
    (J : Finset (Fin N)) (hJ : J.card = s) :
    ∃ U : Finset (Fin L), ∃ hU : U.card = N, U ⊆ Z ∧
      (∀ t, t < s → q t ∈ U) ∧
      (∀ t (ht : t < s), (U.filter (fun x => x < q t)).card =
        (J.orderEmbOfFin hJ ⟨t, ht⟩ : ℕ)) := by
  classical
  -- 升序排名函数
  let j : ℕ → ℕ := fun t => if h : t < s then (J.orderEmbOfFin hJ ⟨t, h⟩ : ℕ) else 0
  have hj_def : ∀ t (ht : t < s), j t = (J.orderEmbOfFin hJ ⟨t, ht⟩ : ℕ) := by
    intro t ht; simp [j, ht]
  have hjmono : ∀ {a b : ℕ}, a < b → b < s → j a < j b := by
    intro a b hab hb
    have ha : a < s := by omega
    rw [hj_def a ha, hj_def b hb]
    have hlt : (⟨a, ha⟩ : Fin s) < ⟨b, hb⟩ := by
      simp only [Fin.lt_def]; exact hab
    exact (J.orderEmbOfFin hJ).lt_iff_lt.mpr hlt
  have hjN : ∀ t (ht : t < s), j t < N := by
    intro t ht; rw [hj_def t ht]; exact (J.orderEmbOfFin hJ ⟨t, ht⟩).isLt
  have hjle : ∀ t, t < s → t ≤ j t := by
    intro t
    induction t with
    | zero => intro _; exact Nat.zero_le _
    | succ t ih =>
        intro ht
        have ht' : t < s := by omega
        have h1 := ih ht'
        have h2 : j t < j (t + 1) := hjmono (by omega) ht
        omega
  -- 相邻差
  let g : ℕ → ℕ := fun t =>
    if t = 0 then j 0 else if t < s then j t - j (t - 1) - 1 else N - 1 - j (s - 1)
  have hg0 : g 0 = j 0 := by simp [g]
  have hgt : ∀ t, 0 < t → t < s → g t = j t - j (t - 1) - 1 := by
    intro t ht0 hts
    have hne : t ≠ 0 := by omega
    simp [g, hne, hts]
  have hgs : g s = N - 1 - j (s - 1) := by
    have hne : s ≠ 0 := by omega
    have hns : ¬ (s < s) := Nat.lt_irrefl s
    simp [g, hne, hns]
  -- 部分望远镜求和
  have hgsum_part : ∀ t, t < s → ∑ u ∈ Finset.Icc 0 t, g u = j t - t := by
    intro t ht
    have hIcc : Finset.Icc 0 t = insert 0 (Finset.Ico 1 (t + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hIcc, Finset.sum_insert (by simp), hg0]
    have hsumg : ∑ u ∈ Finset.Ico 1 (t + 1), g u =
        ∑ u ∈ Finset.Ico 1 (t + 1), (j u - j (u - 1) - 1) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.mem_Ico] at hu
      exact hgt u (by omega) (by omega)
    rw [hsumg]
    have hpre := telescope_gap (a := j) t (fun u hu => hjmono (by omega) (by omega))
    exact hpre
  -- 全体求和
  have hgsum_all : ∑ u ∈ Finset.Icc 0 s, g u = N - s := by
    have hIcc : Finset.Icc 0 s = insert 0 (Finset.Ico 1 (s + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hIcc, Finset.sum_insert (by simp), hg0]
    have hIco : Finset.Ico 1 (s + 1) = insert s (Finset.Ico 1 s) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp)]
    have h1 : ∑ u ∈ Finset.Ico 1 s, g u = ∑ u ∈ Finset.Ico 1 s, (j u - j (u - 1) - 1) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.mem_Ico] at hu
      exact hgt u (by omega) (by omega)
    rw [h1, hgs]
    have hpre : j 0 + ∑ u ∈ Finset.Ico 1 s, (j u - j (u - 1) - 1) = j (s - 1) - (s - 1) := by
      have h := telescope_gap (a := j) (s - 1) (fun u hu => hjmono (by omega) (by omega))
      have heq : s - 1 + 1 = s := by omega
      rw [heq] at h
      exact h
    have hNle := hjN (s - 1) (by omega)
    have hle := hjle (s - 1) (by omega)
    omega
  -- 带
  let G : ℕ → Finset (Fin L) := fun t =>
    if t = 0 then Z.filter (fun x => x < q 0)
    else if t < s then Z.filter (fun x => q (t - 1) < x ∧ x < q t)
    else Z.filter (fun x => q (s - 1) < x)
  have hG0_eq : G 0 = Z.filter (fun x => x < q 0) := by simp [G]
  have hGt_eq : ∀ t, 0 < t → t < s →
      G t = Z.filter (fun x => q (t - 1) < x ∧ x < q t) := by
    intro t ht0 hts
    have hne : t ≠ 0 := by omega
    simp [G, hne, hts]
  have hGs_eq : G s = Z.filter (fun x => q (s - 1) < x) := by
    have hne : s ≠ 0 := by omega
    have hns : ¬ (s < s) := Nat.lt_irrefl s
    simp [G, hne, hns]
  have hGsub : ∀ t, G t ⊆ Z := by
    intro t
    by_cases h : t = 0
    · subst h; rw [hG0_eq]; exact Finset.filter_subset _ _
    · by_cases hlt : t < s
      · rw [hGt_eq t (by omega) hlt]; exact Finset.filter_subset _ _
      · rw [show G t = G s from by
            have h1 : t ≠ 0 := h
            have h2 : ¬ t < s := hlt
            have h3 : s ≠ 0 := by omega
            have h4 : ¬ s < s := Nat.lt_irrefl s
            simp [G, h1, h2, h3, h4]]
        rw [hGs_eq]; exact Finset.filter_subset _ _
  -- 带基数的说明
  have hG0card : (G 0).card = P 0 := by
    rw [hG0_eq]; exact hrank 0 hspos
  have hGtcard : ∀ t, 0 < t → t < s → (G t).card = P t - P (t - 1) - 1 := by
    intro t ht0 hts
    rw [hGt_eq t ht0 hts]
    let A := Z.filter (fun x => x < q t)
    let B := Z.filter (fun x => x ≤ q (t - 1))
    have hset : Z.filter (fun x => q (t - 1) < x ∧ x < q t) = A \ B := by
      ext x
      simp only [A, B, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨hxZ, hgt, hlt⟩
        exact ⟨⟨hxZ, hlt⟩, fun h => absurd h.2 (by omega)⟩
      · rintro ⟨⟨hxZ, hlt⟩, hnot⟩
        exact ⟨hxZ, by by_contra hle; exact hnot ⟨hxZ, (not_lt.mp hle)⟩, hlt⟩
    rw [hset]
    have hBA : B ⊆ A := by
      intro x hx
      simp only [A, B, Finset.mem_filter] at hx ⊢
      refine ⟨hx.1, ?_⟩
      have : q (t - 1) < q t := hqmono (by omega) hts
      omega
    have hAcard : A.card = P t := hrank t hts
    have hBcard : B.card = P (t - 1) + 1 := by
      have hBeq : B = insert (q (t - 1)) (Z.filter (fun x => x < q (t - 1))) := by
        ext x
        simp only [B, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hxZ, hle⟩
          by_cases hx : x = q (t - 1)
          · exact Or.inl hx
          · exact Or.inr ⟨hxZ, by omega⟩
        · rintro (rfl | ⟨hxZ, hlt⟩)
          · exact ⟨hqZ (t - 1) (by omega), le_refl _⟩
          · exact ⟨hxZ, by omega⟩
      have hnotmem : q (t - 1) ∉ Z.filter (fun x => x < q (t - 1)) := by simp
      rw [hBeq, Finset.card_insert_of_notMem hnotmem, hrank (t - 1) (by omega)]
    rw [Finset.card_sdiff_of_subset hBA, hAcard, hBcard]
    omega
  have hGscard : (G s).card = nRow - (P (s - 1) + 1) := by
    rw [hGs_eq]
    let B := Z.filter (fun x => x ≤ q (s - 1))
    have hset : Z.filter (fun x => q (s - 1) < x) = Z \ B := by
      ext x
      simp only [B, Finset.mem_sdiff, Finset.mem_filter]
      constructor
      · rintro ⟨hxZ, hgt⟩; exact ⟨hxZ, fun h => absurd h.2 (by omega)⟩
      · rintro ⟨hxZ, hnot⟩
        exact ⟨hxZ, by by_contra hle; exact hnot ⟨hxZ, (not_lt.mp hle)⟩⟩
    have hBsubZ : B ⊆ Z := fun x hx => (Finset.mem_filter.mp hx).1
    rw [hset, Finset.card_sdiff_of_subset hBsubZ]
    have hBcard : B.card = P (s - 1) + 1 := by
      have hBeq : B = insert (q (s - 1)) (Z.filter (fun x => x < q (s - 1))) := by
        ext x
        simp only [B, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hxZ, hle⟩
          by_cases hx : x = q (s - 1)
          · exact Or.inl hx
          · exact Or.inr ⟨hxZ, by omega⟩
        · rintro (rfl | ⟨hxZ, hlt⟩)
          · exact ⟨hqZ (s - 1) (by omega), le_refl _⟩
          · exact ⟨hxZ, by omega⟩
      have hnotmem : q (s - 1) ∉ Z.filter (fun x => x < q (s - 1)) := by simp
      rw [hBeq, Finset.card_insert_of_notMem hnotmem, hrank (s - 1) (by omega)]
    rw [hBcard, hZ]
  -- 带容量足够
  have hg_le : ∀ t, t ≤ s → g t ≤ (G t).card := by
    intro t ht
    by_cases h0 : t = 0
    · subst h0
      rw [hg0, hG0card]
      have := hjN 0 hspos
      omega
    · by_cases hlt : t < s
      · rw [hgt t (by omega) hlt, hGtcard t (by omega) hlt]
        have hN := hjN t hlt
        have hgap' := hgap (t - 1) (by omega)
        have heq : t - 1 + 1 = t := by omega
        rw [heq] at hgap'
        have hle := hjle t hlt
        omega
      · have hts : t = s := by omega
        rw [hts, hgs, hGscard]
        have hN := hjN (s - 1) (by omega)
        omega
  -- 选取每个带内的填充
  have hT_ex : ∀ t : ℕ, ∃ T0 : Finset (Fin L), t ≤ s → T0 ⊆ G t ∧ T0.card = g t := by
    intro t
    by_cases hts : t ≤ s
    · obtain ⟨T0, hsub, hcard⟩ := Finset.exists_subset_card_eq (hg_le t hts)
      exact ⟨T0, fun _ => ⟨hsub, hcard⟩⟩
    · exact ⟨∅, fun h => absurd h hts⟩
  let T : ℕ → Finset (Fin L) := fun t => Classical.choose (hT_ex t)
  have hTsub : ∀ t, t ≤ s → T t ⊆ G t := fun t ht =>
    (Classical.choose_spec (hT_ex t) ht).1
  have hTcard : ∀ t, t ≤ s → (T t).card = g t := fun t ht =>
    (Classical.choose_spec (hT_ex t) ht).2
  -- 关键比较：带内元素与锚点的位置关系
  have hGu_lt : ∀ {u v : ℕ}, u ≤ v → v < s → ∀ x ∈ G u, x < q v := by
    intro u v huv hvs x hx
    rcases lt_or_eq_of_le huv with hlt | heq
    · rcases Nat.eq_zero_or_pos u with hu0 | hu0
      · subst hu0
        have hx0 : x < q 0 := by
          rw [hG0_eq] at hx; exact (Finset.mem_filter.mp hx).2
        exact lt_trans hx0 (hqmono hlt hvs)
      · have hus : u < s := by omega
        have hxu : x < q u := by
          rw [hGt_eq u hu0 hus] at hx
          exact (Finset.mem_filter.mp hx).2.2
        exact lt_trans hxu (hqmono hlt hvs)
    · subst heq
      rcases Nat.eq_zero_or_pos u with hu0 | hu0
      · subst hu0
        rw [hG0_eq] at hx; exact (Finset.mem_filter.mp hx).2
      · rw [hGt_eq u hu0 hvs] at hx
        exact (Finset.mem_filter.mp hx).2.2
  have hGs_gt : ∀ x ∈ G s, q (s - 1) < x := by
    intro x hx
    rw [hGs_eq] at hx
    exact (Finset.mem_filter.mp hx).2
  have hGu_gt : ∀ {u : ℕ}, 0 < u → u ≤ s → ∀ x ∈ G u, q (u - 1) < x := by
    intro u hu0 hus x hx
    by_cases hlt : u < s
    · rw [hGt_eq u hu0 hlt] at hx
      exact (Finset.mem_filter.mp hx).2.1
    · have hus_eq : u = s := by omega
      rw [hus_eq] at hx ⊢
      exact hGs_gt x hx
  -- 带之间的不交性（函数形式）
  have hGdisj : ∀ {u v : ℕ}, u < v → v ≤ s → ∀ x, x ∈ G u → x ∈ G v → False := by
    intro u v huv hvs x hu hv
    have h1 : x < q (v - 1) := hGu_lt (by omega) (by omega) x hu
    have h2 : q (v - 1) < x := hGu_gt (by omega) hvs x hv
    exact absurd h2 (not_lt.mpr (le_of_lt h1))
  -- U 的定义
  let Q : Finset (Fin L) := (Finset.Ico 0 s).image q
  let TS : Finset (Fin L) := (Finset.Icc 0 s).biUnion T
  let U : Finset (Fin L) := Q ∪ TS
  have hQsub : Q ⊆ Z := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_Ico] at hu
    exact hqZ u hu.2
  have hTSsub : TS ⊆ Z := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.mp hx
    rw [Finset.mem_Icc] at hu
    exact hGsub u (hTsub u hu.2 hxu)
  have hUsub : U ⊆ Z := fun x hx => by
    rcases Finset.mem_union.mp hx with h | h
    · exact hQsub h
    · exact hTSsub h
  -- Q 的基数
  have hqinj : Set.InjOn q (Finset.Ico 0 s : Set ℕ) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_Ico] at ha hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hqmono h hb.2; rw [hab] at this; exact lt_irrefl _ this
    · have := hqmono h ha.2; rw [hab] at this; exact lt_irrefl _ this
  have hQcard : Q.card = s := by
    have h := Finset.card_image_of_injOn (s := Finset.Ico 0 s) (f := q) hqinj
    rw [show Q = (Finset.Ico 0 s).image q from rfl]
    simpa using h
  -- 锚点不在自己的带中
  have hG_no_self : ∀ u, u < s → q u ∉ G u := by
    intro u hu hmem
    rcases Nat.eq_zero_or_pos u with h0 | hpos
    · subst h0
      rw [hG0_eq] at hmem
      exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
    · rw [hGt_eq u hpos hu] at hmem
      exact lt_irrefl _ (Finset.mem_filter.mp hmem).2.2
  -- Q 与 TS 不交
  have hQdisj : ∀ x, x ∈ Q → x ∈ TS → False := by
    intro x hxQ hxTS
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hxQ
    rw [Finset.mem_Ico] at hu
    obtain ⟨v, hv, hxv⟩ := Finset.mem_biUnion.mp hxTS
    rw [Finset.mem_Icc] at hv
    have hvG : q u ∈ G v := hTsub v hv.2 hxv
    rcases lt_trichotomy v u with hlt | heq | hgt
    · have h1 : q u < q v := hGu_lt (le_refl v) (by omega) (q u) hvG
      have h2 : q v < q u := hqmono hlt hu.2
      omega
    · rw [heq] at hvG
      exact hG_no_self u hu.2 hvG
    · have h1 : q (v - 1) < q u := hGu_gt (by omega) hv.2 (q u) hvG
      have h2 : q u ≤ q (v - 1) := by
        rcases eq_or_lt_of_le (by omega : u ≤ v - 1) with h | h
        · rw [h]
        · exact le_of_lt (hqmono h (by omega))
      omega
  have hQdisjD : Disjoint Q TS := by
    rw [Finset.disjoint_left]
    intro x hxQ hxTS
    exact hQdisj x hxQ hxTS
  -- T 两两不交
  have hTdisj : (Finset.Icc 0 s : Set ℕ).PairwiseDisjoint T := by
    intro u hu v hv hne
    change Disjoint (T u) (T v)
    rw [Finset.disjoint_left]
    intro x hxu hxv
    rw [Finset.mem_coe, Finset.mem_Icc] at hu hv
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hGdisj hlt hv.2 x (hTsub u hu.2 hxu) (hTsub v hv.2 hxv)
    · exact hGdisj hgt hu.2 x (hTsub v hv.2 hxv) (hTsub u hu.2 hxu)
  -- U 的基数
  have hTScard : TS.card = N - s := by
    rw [show TS = (Finset.Icc 0 s).biUnion T from rfl, Finset.card_biUnion hTdisj]
    have hcongr : ∑ u ∈ Finset.Icc 0 s, (T u).card = ∑ u ∈ Finset.Icc 0 s, g u := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.mem_Icc] at hu
      exact hTcard u hu.2
    rw [hcongr, hgsum_all]
  have hUcard : U.card = N := by
    rw [show U = Q ∪ TS from rfl, Finset.card_union_of_disjoint hQdisjD, hQcard, hTScard]
    omega
  -- 过滤计数：Q 部分
  have hQfilter : ∀ t, t < s → (Q.filter (fun x => x < q t)).card = t := by
    intro t ht
    have hQeq : Q = (Finset.Ico 0 s).image q := rfl
    rw [hQeq, Finset.filter_image]
    have hfilter : (Finset.Ico 0 s).filter (fun u => q u < q t) = Finset.Ico 0 t := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨_, hus⟩, hlt⟩
        by_contra hnot
        have hge : q t ≤ q u := by
          rcases eq_or_lt_of_le (by omega : t ≤ u) with heq | hlt2
          · rw [heq]
          · exact le_of_lt (hqmono hlt2 hus)
        omega
      · intro hu
        exact ⟨⟨hu.1, by omega⟩, hqmono hu.2 ht⟩
    rw [hfilter]
    have hinj : Set.InjOn q (Finset.Ico 0 t : Set ℕ) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_Ico] at ha hb
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := hqmono h (by omega); rw [hab] at this; exact lt_irrefl _ this
      · have := hqmono h (by omega); rw [hab] at this; exact lt_irrefl _ this
    rw [Finset.card_image_of_injOn hinj]
    simp
  -- 过滤计数：TS 部分
  have hTSfilter_eq : ∀ t, t < s →
      TS.filter (fun x => x < q t) = (Finset.Icc 0 t).biUnion T := by
    intro t ht
    ext x
    simp only [TS, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨u, ⟨hu0, hus⟩, hxu⟩, hlt⟩
      refine ⟨u, ⟨hu0, ?_⟩, hxu⟩
      by_contra hnot
      have hgt : q t < x := by
        have h1 : q (u - 1) < x := hGu_gt (u := u) (by omega) hus x (hTsub u hus hxu)
        have h2 : q t ≤ q (u - 1) := by
          rcases eq_or_lt_of_le (by omega : t ≤ u - 1) with heq | hlt2
          · rw [heq]
          · exact le_of_lt (hqmono hlt2 (by omega))
        omega
      omega
    · rintro ⟨u, ⟨hu0, hut⟩, hxu⟩
      refine ⟨⟨u, ⟨hu0, by omega⟩, hxu⟩, ?_⟩
      exact hGu_lt hut ht x (hTsub u (by omega) hxu)
  have hTSfilter : ∀ t, t < s →
      (TS.filter (fun x => x < q t)).card = j t - t := by
    intro t ht
    rw [hTSfilter_eq t ht, Finset.card_biUnion]
    · have hcongr : ∑ u ∈ Finset.Icc 0 t, (T u).card = ∑ u ∈ Finset.Icc 0 t, g u := by
        apply Finset.sum_congr rfl
        intro u hu
        rw [Finset.mem_Icc] at hu
        exact hTcard u (by omega)
      rw [hcongr, hgsum_part t ht]
    · intro u hu v hv hne
      apply hTdisj
      · rw [Finset.mem_coe, Finset.mem_Icc] at hu ⊢; omega
      · rw [Finset.mem_coe, Finset.mem_Icc] at hv ⊢; omega
      · exact hne
  -- 合并
  have hUfilter : ∀ t, t < s → (U.filter (fun x => x < q t)).card = j t := by
    intro t ht
    have hUf : U.filter (fun x => x < q t) =
        (Q.filter (fun x => x < q t)) ∪ (TS.filter (fun x => x < q t)) := by
      rw [show U = Q ∪ TS from rfl, Finset.filter_union]
    rw [hUf, Finset.card_union_of_disjoint]
    · rw [hQfilter t ht, hTSfilter t ht]
      have := hjle t ht
      omega
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_filter] at hx1 hx2
      exact hQdisj x hx1.1 hx2.1
  refine ⟨U, hUcard, hUsub, ?_, ?_⟩
  · intro t ht
    rw [show U = Q ∪ TS from rfl]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, Finset.mem_Ico.mpr ⟨Nat.zero_le t, ht⟩, rfl⟩)
  · intro t ht
    rw [hUfilter t ht, hj_def t ht]

end ErdosTuran
