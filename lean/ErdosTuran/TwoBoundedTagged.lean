import ErdosTuran.TwoBoundedExtract
import ErdosTuran.TwoBoundedSupport
import ErdosTuran.TwoBoundedRamsey

set_option maxHeartbeats 1000000

/-!
# 2-bounded 基的定量主定理（带标签泛化版）

`twoBounded_tagged_repCount_lower`：若 `A` 以 `f` 为 2-bounded，`Tag` 是有限标签类型，
且存在 `P : Tag → Set ℕ` 与 `tag : ℕ → Tag` 满足「每个 `a ∈ A` 落在 `P (tag a)` 中」，
则对每个 `N ≥ 2` 存在 `t ∈ Tag`、`m, s` 使 `N ≤ 2 s` 且 `2^(s-1) ≤ repCount (P t) m`。

这正是 Nešetřil–Serra 2004 Theorem 3（划分版）所需的机制：NS 在着色里追加一维
`α(n) = i if a₁ ∈ A_i`，齐次性保证所有被读回的元素都落在同一块 `A_α` 中，
于是 `m` 有 `2^(s-1)` 种「两个元素同在 `A_α`」的表示。
取 `Tag = Unit`、`P := fun _ => A` 即得 Theorem 2（`d = 2, h = 2`）的定量形式。

证明结构（对应 NS 2004 Proof of Theorem 2）：
1. 有限 Ramsey：`N`-子集按 `ColorType N B` 着色，得齐次集 `Z`（基数 `nRow`）。
2. `β` 为公共颜色；`J` 为非空模式窗口集，`s = |J| ≥ N/2`。
3. 每对 `j < s` 放两个锚点 `anch false/true j`（齐次集内不同位置）。
4. 对每个选取向量 `σ : ℕ → Bool`，构造 `N`-子集 `Uσ`：
   第 `i` 个（升序）元素取 `Z` 的第 `rk σ i` 号元素，其中 `i ∈ J` 时落在锚点行
   （由 `σ` 决定真假），`i ∉ J` 时落在同一「块」内的填充行。
5. 齐次性给出 `readVal β.1.2 (Uσ σ) = X σ ∈ A`，且 `X σ + X σ̄ = m` 与 `σ` 无关。
6. `σ ↦ X σ` 单射、`X σ ≠ X σ̄`，故 `repCount A m ≥ 2^(s-1)`。

行布局（块 `j = jx i` 为 `i` 之前非空模式窗口的个数）：
* 锚点行 = `2 * j * (N+1) + (N+1) + σ j`（真假相差 1）；
* 填充行 = `2 * j * (N+1) + i`（块内偏移 `≤ N-1`，严格小于锚点偏移 `N+1`）。
该布局保证 `rk σ` 随 `i` 严格递增，从而 `Uσ` 的升序枚举即按位置 `i` 对齐。

零 sorry、零自定义 axiom。
-/

namespace ErdosTuran

open scoped BigOperators
open Finset

/-- 严格单调序列之像集中，小于第 `i` 个像的元素恰有 `i` 个。 -/
lemma card_filter_lt_image {α : Type*} [LinearOrder α] [DecidableEq α]
    {k : ℕ} (g : Fin k → α) (hg : ∀ a b : Fin k, (a : ℕ) < (b : ℕ) → g a < g b)
    (i : Fin k) :
    (((Finset.univ : Finset (Fin k)).image g).filter (fun x => x < g i)).card = (i : ℕ) := by
  have hinj : Function.Injective g := by
    intro a b hab
    rcases lt_trichotomy (a : ℕ) (b : ℕ) with h | h | h
    · have h1 := hg a b h
      rw [hab] at h1
      exact absurd h1 (lt_irrefl _)
    · exact Fin.ext h
    · have h1 := hg b a h
      rw [← hab] at h1
      exact absurd h1 (lt_irrefl _)
  have hset : (((Finset.univ : Finset (Fin k)).image g).filter (fun x => x < g i)) =
      ((Finset.univ : Finset (Fin k)).filter (fun a : Fin k => (a : ℕ) < (i : ℕ))).image g := by
    ext x
    constructor
    · intro hx
      have hx' := Finset.mem_filter.mp hx
      obtain ⟨a, ha, hag⟩ := Finset.mem_image.mp hx'.1
      have hxlt : g a < g i := by rw [hag]; exact hx'.2
      refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, ?_⟩, hag⟩
      rcases Nat.lt_trichotomy (a : ℕ) (i : ℕ) with h | h | h
      · exact h
      · exfalso
        have hEq : a = i := Fin.ext h
        have hga : g a = g i := congrArg g hEq
        rw [hga] at hxlt
        exact lt_irrefl _ hxlt
      · exfalso
        have h1 := hg i a h
        exact lt_irrefl _ (h1.trans hxlt)
    · intro hx
      obtain ⟨a, ha, hag⟩ := Finset.mem_image.mp hx
      have hlt : (a : ℕ) < (i : ℕ) := (Finset.mem_filter.mp ha).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, Finset.mem_univ _, hag⟩, ?_⟩
      rw [← hag]
      exact hg a i hlt
  rw [hset, Finset.card_image_of_injective _ hinj]
  have he : (Finset.univ.filter (fun a : Fin k => (a : ℕ) < (i : ℕ))) = Finset.Iio i := by
    ext x; simp
  rw [he]; simp

/-- 由 `min` 与和决定无序对。 -/
lemma pair_min_determines {a b a' b' M : ℕ} (h1 : a + b = M) (h2 : a' + b' = M)
    (h3 : min a b = min a' b') : a = a' ∨ a = b' := by
  rcases le_total a b with hab | hab
  · have ha : a = min a b := (min_eq_left hab).symm
    rcases le_total a' b' with hab' | hab'
    · have ha' : a' = min a b := (min_eq_left hab').symm.trans h3.symm
      exact Or.inl (ha.trans ha'.symm)
    · have hb' : b' = min a b := (min_eq_right hab').symm.trans h3.symm
      exact Or.inr (ha.trans hb'.symm)
  · have hb : b = min a b := (min_eq_right hab).symm
    rcases le_total a' b' with hab' | hab'
    · have ha' : a' = min a b := (min_eq_left hab').symm.trans h3.symm
      exact Or.inr (by omega)
    · have hb' : b' = min a b := (min_eq_right hab').symm.trans h3.symm
      exact Or.inl (by omega)

/-- 带标签的着色：窗口模式 + 一个标签坐标（对应 NS 2004 的 `α(n)`）。 -/
noncomputable def taggedColTotal {A : Set ℕ} {f : ℕ → ℕ} {Tag : Type} [DecidableEq Tag]
    (h2f : IsBoundedBy A f) (tag : ℕ → Tag) (N B R : ℕ) (hB : f N + 1 = B)
    (U : Finset (Fin R)) : ColorType N B × Tag :=
  ((if hU : U.card = N then twoBoundedColor h2f N B R hB U hU else (true, fun _ => ∅)),
   tag (colorA h2f B R U))

lemma taggedColTotal_eq {A : Set ℕ} {f : ℕ → ℕ} {Tag : Type} [DecidableEq Tag]
    (h2f : IsBoundedBy A f) (tag : ℕ → Tag) {N B R : ℕ} (hB : f N + 1 = B)
    (U : Finset (Fin R)) (hU : U.card = N) :
    taggedColTotal h2f tag N B R hB U =
      (twoBoundedColor h2f N B R hB U hU, tag (colorA h2f B R U)) := by
  simp [taggedColTotal, hU]

/-- **2-bounded 基的定量抽取定理（带标签泛化）**。

    设 `A` 以 `f` 为 2-bounded，`Tag` 为有限标签类型，`P : Tag → Set ℕ` 与
    `tag : ℕ → Tag` 满足「每个 `a ∈ A` 都落在 `P (tag a)` 中」。则对每个 `N ≥ 2`
    存在 `t ∈ Tag`、`m, s` 使 `N ≤ 2 s` 且 `2^(s-1) ≤ repCount (P t) m`。

    这是 Nešetřil–Serra 2004 Theorem 2（`d = 2, h = 2`）与 Theorem 3（划分版）
    的统一形式：标签坐标即 NS 原文的 `α(n)`。 -/
theorem twoBounded_tagged_repCount_lower {A : Set ℕ} {f : ℕ → ℕ} {Tag : Type}
    [Fintype Tag] [DecidableEq Tag] (h2f : IsBoundedBy A f) (N : ℕ) (hN : 2 ≤ N)
    (P : Tag → Set ℕ) (tag : ℕ → Tag) (htag : ∀ a ∈ A, a ∈ P (tag a)) :
    ∃ (t : Tag) (m s : ℕ), N ≤ 2 * s ∧ 2 ^ (s - 1) ≤ repCount (P t) m := by
  classical
  have hNpos : 0 < N := by omega
  set B : ℕ := f N + 1 with hBdef
  have hB : f N + 1 = B := hBdef.symm
  set nRow : ℕ := (2 * N + 2) * (N + 1) with hnRow
  -- 行号上界：锚点行 ≤ `2 * N * (N+1) + N + 2`，填充行更小。
  have hrow : ∀ k : ℕ, k ≤ 2 * N * (N + 1) + N + 2 → k < nRow := by
    intro k hk
    rw [hnRow]
    have h1 : (2 * N + 2) * (N + 1) = 2 * N * (N + 1) + 2 * (N + 1) := by ring
    omega
  have hNle : N ≤ nRow := by
    have h2 : (1:ℕ) * (N + 1) ≤ (2 * N + 2) * (N + 1) :=
      Nat.mul_le_mul_right (N + 1) (show (1:ℕ) ≤ 2 * N + 2 by omega)
    have h3 : (1:ℕ) * (N + 1) = N + 1 := by simp
    omega
  -- 锚点行与填充行的上界（把乘积原子对齐，便于 omega 推理）
  have hrowA : ∀ (j c : ℕ), j ≤ N → c ≤ 1 →
      2 * j * (N + 1) + (N + 1) + c ≤ 2 * N * (N + 1) + N + 2 := by
    intro j c hj hc
    have hA : 2 * j * (N + 1) ≤ 2 * N * (N + 1) := Nat.mul_le_mul_right (N + 1) (by omega)
    omega
  have hrowB : ∀ (j i : ℕ), j ≤ N → i ≤ N →
      2 * j * (N + 1) + i ≤ 2 * N * (N + 1) + N + 2 := by
    intro j i hj hi
    have hA : 2 * j * (N + 1) ≤ 2 * N * (N + 1) := Nat.mul_le_mul_right (N + 1) (by omega)
    omega
  -- 第 1 步：有限 Ramsey
  obtain ⟨L, hL⟩ := finiteRamsey_fintype N (ColorType N B × Tag) nRow
  obtain ⟨Z, hZcard, hZhom⟩ := hL (taggedColTotal h2f tag N B L hB)
  have hZc : N ≤ Z.card := by
    rw [hZcard]; exact hNle
  obtain ⟨U0, hU0sub, hU0card⟩ :=
    Finset.exists_subset_card_eq (s := Z) hZc
  set β : ColorType N B × Tag := taggedColTotal h2f tag N B L hB U0 with hβdef
  have hβeq : β = (twoBoundedColor h2f N B L hB U0 hU0card, tag (colorA h2f B L U0)) := by
    rw [hβdef]; exact taggedColTotal_eq h2f tag hB U0 hU0card
  -- 第 2 步：非空模式窗口集 `J` 及其大小 `s`
  set J : Finset (Fin N) := Finset.univ.filter (fun i => β.1.2 i ≠ ∅) with hJdef
  set s : ℕ := J.card with hsdef
  have hJc : J.card = s := hsdef.symm
  have hsleN : s ≤ N := by
    have h := Finset.card_le_univ J
    simpa using h
  have hmemJ : ∀ i : Fin N, i ∈ J ↔ β.1.2 i ≠ ∅ := by
    intro i; simp [hJdef]
  have hs_eq : s = hitCount B (colorA h2f B L U0) U0 := by
    have hβ2 : ∀ i : Fin N, β.1.2 i =
        patternAt B (apF B L (U0.orderEmbOfFin hU0card i)) (colorA h2f B L U0) := by
      intro i
      rw [hβeq]
      exact twoBoundedColor_snd h2f hB U0 hU0card i
    have hmem : ∀ i : Fin N, (β.1.2 i ≠ ∅) ↔
        HitWindow B (colorA h2f B L U0) (apF B L (U0.orderEmbOfFin hU0card i)) := by
      intro i
      rw [hβ2 i]
      have hk : B ≤ apF B L (U0.orderEmbOfFin hU0card i) := by
        have h1 := apF_ge B L (U0.orderEmbOfFin hU0card i)
        omega
      exact (hitWindow_iff_patternAt_ne_empty hk).symm
    have h1 : J = Finset.univ.filter (fun i : Fin N =>
        HitWindow B (colorA h2f B L U0) (apF B L (U0.orderEmbOfFin hU0card i))) := by
      ext i
      simp only [hJdef, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hmem i
    rw [show s = J.card from hsdef.symm, h1]
    have h2 := card_filter_orderEmb U0 hU0card
      (fun i : Fin L => HitWindow B (colorA h2f B L U0) (apF B L i))
    rw [h2]
    simp [hitCount]
  have hs_ge : N ≤ 2 * s := by
    rw [hs_eq]
    exact hitCount_ge_half h2f hB U0 hU0card
  have hspos : 0 < s := by omega
  -- 第 3 步：齐次集的升序枚举与锚点
  set zemb : Fin nRow ↪o Fin L := Z.orderEmbOfFin hZcard with hzdef
  have hzmem : ∀ j : Fin nRow, zemb j ∈ Z := fun j => Finset.orderEmbOfFin_mem Z hZcard j
  set idx : Fin s ↪o Fin N := J.orderEmbOfFin hJc with hidxdef
  have hidxmem : ∀ j : Fin s, idx j ∈ J := fun j => Finset.orderEmbOfFin_mem J hJc j
  have hidxrange : ∀ i : Fin N, i ∈ J → ∃ j, idx j = i := by
    intro i hi
    have hmem : i ∈ Set.range (idx : Fin s → Fin N) := by
      rw [Finset.range_orderEmbOfFin]
      exact hi
    obtain ⟨j, hj⟩ := hmem
    exact ⟨j, hj⟩
  set anch : Bool → Fin s → Fin L := fun b j =>
    zemb ⟨2 * (j : ℕ) * (N + 1) + (N + 1) + b.toNat,
      hrow _ (hrowA (j : ℕ) b.toNat (by have hj := j.isLt; have hs := hsleN; omega)
        (by cases b <;> simp))⟩ with hanodef
  have hancheinj : ∀ b b' : Bool, ∀ j j' : Fin s,
      anch b j = anch b' j' → j = j' ∧ b = b' := by
    intro b b' j j' heq
    have hz := zemb.injective heq
    have hv := congrArg Fin.val hz
    simp only at hv
    have hb0 : b.toNat ≤ 1 := by cases b <;> simp
    have hb0' : b'.toNat ≤ 1 := by cases b' <;> simp
    have hb1 : (0:ℕ) ≤ b'.toNat := by cases b' <;> simp
    have hsN := hsleN
    have hjlt := j.isLt
    have hj'lt := j'.isLt
    by_cases hj : (j : ℕ) < (j' : ℕ)
    · exfalso
      have h1 : 2 * (j : ℕ) * (N + 1) + 2 ≤ 2 * (j' : ℕ) * (N + 1) := by
        have hA : 2 * (j : ℕ) + 2 ≤ 2 * (j' : ℕ) := by omega
        have hB := Nat.mul_le_mul_right (N + 1) hA
        have e : (2 * (j : ℕ) + 2) * (N + 1) =
            2 * (j : ℕ) * (N + 1) + 2 * (N + 1) := by ring
        omega
      omega
    · by_cases hj2 : (j' : ℕ) < (j : ℕ)
      · exfalso
        have h1 : 2 * (j' : ℕ) * (N + 1) + 2 ≤ 2 * (j : ℕ) * (N + 1) := by
          have hA : 2 * (j' : ℕ) + 2 ≤ 2 * (j : ℕ) := by omega
          have hB := Nat.mul_le_mul_right (N + 1) hA
          have e : (2 * (j' : ℕ) + 2) * (N + 1) =
              2 * (j' : ℕ) * (N + 1) + 2 * (N + 1) := by ring
          omega
        omega
      · have hje : j = j' := Fin.ext (by omega)
        subst hje
        have hcc : b.toNat = b'.toNat := by omega
        refine ⟨rfl, ?_⟩
        cases b <;> cases b' <;> simp at hcc ⊢
  have hdisj_anch : ∀ σ : ℕ → Bool,
      ((Finset.univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint
        (fun j => apInterval B (apF B L (anch (σ (j : ℕ)) j))) := by
    intro σ i _ j _ hij
    exact apFInterval_pairwise_disjoint B L
      (Finset.mem_coe.mpr (Finset.mem_univ _)) (Finset.mem_coe.mpr (Finset.mem_univ _))
      (fun h => hij (hancheinj _ _ _ _ h).1)
  -- `jx i`：位置 `i` 之前的非空模式窗口个数（块号）
  set jx : Fin N → ℕ := fun i =>
    ((Finset.univ : Finset (Fin s)).filter (fun j => (idx j : ℕ) < (i : ℕ))).card with hjxdef
  have hjx_idx : ∀ j : Fin s, jx (idx j) = j := by
    intro j
    have hset : ((Finset.univ : Finset (Fin s)).filter
        (fun j' => (idx j' : ℕ) < (idx j : ℕ))) =
      (Finset.univ.filter (fun j' : Fin s => (j' : ℕ) < (j : ℕ))) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        exact Fin.lt_def.mp ((idx.lt_iff_lt).mp (Fin.lt_def.mpr h))
      · intro h
        exact Fin.lt_def.mpr ((idx.lt_iff_lt).mpr (Fin.lt_def.mp h))
    have hcard : ((Finset.univ : Finset (Fin s)).filter
        (fun j' : Fin s => (j' : ℕ) < (j : ℕ))).card = (j : ℕ) := by
      have he : (Finset.univ.filter (fun j' : Fin s => (j' : ℕ) < (j : ℕ))) =
          Finset.Iio j := by
        ext x; simp
      rw [he]; simp
    simp only [hjxdef]
    rw [hset, hcard]
  have hjx_le_s : ∀ i : Fin N, jx i ≤ s := by
    intro i
    have h1 : (Finset.univ.filter (fun j : Fin s => (idx j : ℕ) < (i : ℕ))).card ≤
        (Finset.univ : Finset (Fin s)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : (Finset.univ : Finset (Fin s)).card = s := by simp
    simp only [hjxdef]
    omega
  have hjx_le : ∀ a b : Fin N, (a : ℕ) ≤ (b : ℕ) → jx a ≤ jx b := by
    intro a b h
    have hsub : (Finset.univ.filter (fun j => (idx j : ℕ) < (a : ℕ))) ⊆
        (Finset.univ.filter (fun j => (idx j : ℕ) < (b : ℕ))) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact lt_of_lt_of_le hx h
    simp only [hjxdef]
    exact Finset.card_le_card hsub
  have hjx_lt_s_of_mem : ∀ i : Fin N, i ∈ J → jx i < s := by
    intro i hi
    obtain ⟨j, rfl⟩ := hidxrange i hi
    rw [hjx_idx]
    exact j.isLt
  -- 块号之间的行距：`2 * j0 * (N+1) + 2 * (N+1) ≤ 2 * j1 * (N+1)`
  have hblk : ∀ j₀ j₁ : ℕ, j₀ < j₁ →
      2 * j₀ * (N + 1) + 2 * (N + 1) ≤ 2 * j₁ * (N + 1) := by
    intro j₀ j₁ h
    have h1 : 2 * j₀ + 2 ≤ 2 * j₁ := by omega
    have h2 := Nat.mul_le_mul_right (N + 1) h1
    have e : (2 * j₀ + 2) * (N + 1) = 2 * j₀ * (N + 1) + 2 * (N + 1) := by ring
    omega
  -- 第 4 步：行号 `rk σ i` 与子集 `Uσ`
  set rk : (ℕ → Bool) → Fin N → ℕ := fun σ i =>
    if i ∈ J then 2 * jx i * (N + 1) + (N + 1) + (σ (jx i)).toNat
    else 2 * jx i * (N + 1) + (i : ℕ) with hrkdef
  have hrkJ : ∀ (σ : ℕ → Bool) (i : Fin N) (hi : i ∈ J),
      rk σ i = 2 * jx i * (N + 1) + (N + 1) + (σ (jx i)).toNat := by
    intro σ i hi
    simp only [hrkdef]
    exact if_pos hi
  have hrkF : ∀ (σ : ℕ → Bool) (i : Fin N), i ∉ J →
      rk σ i = 2 * jx i * (N + 1) + (i : ℕ) := by
    intro σ i hi
    simp only [hrkdef]
    exact if_neg hi
  have hrk_anchor : ∀ (σ : ℕ → Bool) (j : Fin s),
      rk σ (idx j) = 2 * (j : ℕ) * (N + 1) + (N + 1) + (σ j).toNat := by
    intro σ j
    have hi : idx j ∈ J := hidxmem j
    rw [hrkJ σ (idx j) hi, hjx_idx j]
  have hrk_mono : ∀ (σ : ℕ → Bool) (a b : Fin N), (a : ℕ) < (b : ℕ) → rk σ a < rk σ b := by
    intro σ a b hab
    have hm : (0:ℕ) < N + 1 := by omega
    by_cases ha : a ∈ J <;> by_cases hb : b ∈ J
    · -- 锚点 < 锚点
      obtain ⟨j₀, rfl⟩ := hidxrange a ha
      obtain ⟨j₁, rfl⟩ := hidxrange b hb
      rw [hrkJ σ (idx j₀) ha, hrkJ σ (idx j₁) hb, hjx_idx j₀, hjx_idx j₁]
      have hj : (j₀ : ℕ) < (j₁ : ℕ) :=
        Fin.lt_def.mp ((idx.lt_iff_lt).mp (Fin.lt_def.mpr hab))
      have hb := hblk (j₀ : ℕ) (j₁ : ℕ) hj
      have hc0 : (σ j₀).toNat ≤ 1 := by cases σ j₀ <;> simp
      have hc1 : (0:ℕ) ≤ (σ j₁).toNat := by cases σ j₁ <;> simp
      omega
    · -- 锚点 < 填充
      obtain ⟨j₀, rfl⟩ := hidxrange a ha
      rw [hrkJ σ (idx j₀) ha, hrkF σ b hb, hjx_idx j₀]
      have hjj : jx b ≥ jx (idx j₀) + 1 := by
        rw [hjx_idx j₀]
        have hsub : insert j₀ ((Finset.univ : Finset (Fin s)).filter
              (fun j' : Fin s => (j' : ℕ) < (j₀ : ℕ))) ⊆
            (Finset.univ.filter (fun j' : Fin s => (idx j' : ℕ) < (b : ℕ))) := by
          intro j' hj'
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
          rcases hj' with h | h
          · subst h
            exact hab
          · have h1 : (idx j' : Fin N) < (idx j₀ : Fin N) := (idx.lt_iff_lt).mpr h
            calc (idx j' : ℕ) < (idx j₀ : ℕ) := Fin.lt_def.mp h1
            _ < (b : ℕ) := hab
        have hcard : (insert j₀ ((Finset.univ : Finset (Fin s)).filter
              (fun j' : Fin s => (j' : ℕ) < (j₀ : ℕ)))).card = (j₀ : ℕ) + 1 := by
          have h2 : j₀ ∉ (Finset.univ.filter (fun j' : Fin s => (j' : ℕ) < (j₀ : ℕ))) := by
            simp
          have h3 : (Finset.univ.filter (fun j' : Fin s => (j' : ℕ) < (j₀ : ℕ))).card =
              (j₀ : ℕ) := by
            have he : (Finset.univ.filter (fun j' : Fin s => (j' : ℕ) < (j₀ : ℕ))) =
                Finset.Iio j₀ := by ext x; simp
            rw [he]; simp
          rw [Finset.card_insert_of_notMem h2, h3]
        have h1 := Finset.card_le_card hsub
        rw [hcard] at h1
        simp only [hjxdef]
        omega
      rw [hjx_idx j₀] at hjj
      have hb := hblk (j₀ : ℕ) (jx b) (by omega)
      have hc0 : (σ j₀).toNat ≤ 1 := by cases σ j₀ <;> simp
      omega
    · -- 填充 < 锚点
      obtain ⟨j₁, rfl⟩ := hidxrange b hb
      rw [hrkF σ a ha, hrkJ σ (idx j₁) hb, hjx_idx j₁]
      have hjle : jx a ≤ jx (idx j₁) := hjx_le a (idx j₁) (Nat.le_of_lt hab)
      rw [hjx_idx j₁] at hjle
      rcases lt_or_eq_of_le hjle with h | h
      · have hb := hblk (jx a) (j₁ : ℕ) h
        omega
      · rw [h]
        have haN := a.isLt
        omega
    · -- 填充 < 填充
      rw [hrkF σ a ha, hrkF σ b hb]
      have hjle : jx a ≤ jx b := hjx_le a b (Nat.le_of_lt hab)
      rcases lt_or_eq_of_le hjle with h | h
      · have hb := hblk (jx a) (jx b) h
        omega
      · rw [h]
        omega
  have hrk_lt : ∀ (σ : ℕ → Bool) (i : Fin N), rk σ i < nRow := by
    intro σ i
    by_cases hi : i ∈ J
    · rw [hrkJ σ i hi]
      have hc : (σ (jx i)).toNat ≤ 1 := by cases σ (jx i) <;> simp
      exact hrow _ (hrowA (jx i) (σ (jx i)).toNat (by have := hjx_le_s i; omega) hc)
    · rw [hrkF σ i hi]
      have haN := i.isLt
      exact hrow _ (hrowB (jx i) (i : ℕ) (by have := hjx_le_s i; omega) (by omega))
  set Uσ : (ℕ → Bool) → Finset (Fin L) := fun σ =>
    (Finset.univ : Finset (Fin N)).image
      (fun i => zemb ⟨rk σ i, hrk_lt σ i⟩) with hUσdef
  have hgmono : ∀ (σ : ℕ → Bool) (a b : Fin N), (a : ℕ) < (b : ℕ) →
      (zemb ⟨rk σ a, hrk_lt σ a⟩ : Fin L) < zemb ⟨rk σ b, hrk_lt σ b⟩ :=
    fun σ a b h => zemb.lt_iff_lt.2 (Fin.lt_def.2 (hrk_mono σ a b h))
  have hUσsub : ∀ σ : ℕ → Bool, Uσ σ ⊆ Z := by
    intro σ x hx
    simp only [hUσdef, Finset.mem_image] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact hzmem _
  have hUσcard : ∀ σ : ℕ → Bool, (Uσ σ).card = N := by
    intro σ
    have hinj : Function.Injective (fun i : Fin N => zemb ⟨rk σ i, hrk_lt σ i⟩) := by
      intro i j hij
      have h1 : rk σ i = rk σ j := congrArg Fin.val (zemb.injective hij)
      rcases lt_trichotomy (i : ℕ) (j : ℕ) with h | h | h
      · have h2 := hrk_mono σ i j h
        rw [h1] at h2
        exact absurd h2 (lt_irrefl _)
      · exact Fin.ext h
      · have h2 := hrk_mono σ j i h
        rw [h1] at h2
        exact absurd h2 (lt_irrefl _)
    simp only [hUσdef, Finset.card_image_of_injective _ hinj]
    simp
  have hUσord : ∀ (σ : ℕ → Bool) (i : Fin N),
      (Uσ σ).orderEmbOfFin (hUσcard σ) i = zemb ⟨rk σ i, hrk_lt σ i⟩ := by
    intro σ i
    exact orderEmbOfFin_eq_of_card_filter_lt (Uσ σ) (hUσcard σ)
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      (card_filter_lt_image (fun i => zemb ⟨rk σ i, hrk_lt σ i⟩) (hgmono σ) i)
      i.isLt
  -- 第 5 步：读回值 `X σ` 与无关和 `m`
  set Xv : (ℕ → Bool) → ℕ := fun σ =>
    (Finset.univ : Finset (Fin s)).sum (fun j =>
      valPattern B (apF B L (anch (σ (j : ℕ)) j)) (β.1.2 (idx j))) with hXdef
  set m : ℕ := (Finset.univ : Finset (Fin s)).sum (fun j =>
      valPattern B (apF B L (anch false j)) (β.1.2 (idx j)) +
      valPattern B (apF B L (anch true j)) (β.1.2 (idx j))) with hmdef
  have hcolσ : ∀ σ : ℕ → Bool,
      taggedColTotal h2f tag N B L hB (Uσ σ) = β := by
    intro σ
    have hcol := hZhom (Uσ σ) (mem_kSubsets.mpr (hUσcard σ)) (hUσsub σ)
      U0 (mem_kSubsets.mpr hU0card) hU0sub
    have hcol' : (twoBoundedColor h2f N B L hB (Uσ σ) (hUσcard σ),
        tag (colorA h2f B L (Uσ σ))) =
      (twoBoundedColor h2f N B L hB U0 hU0card, tag (colorA h2f B L U0)) := by
      rw [taggedColTotal_eq h2f tag hB (Uσ σ) (hUσcard σ),
          taggedColTotal_eq h2f tag hB U0 hU0card] at hcol
      exact hcol
    rw [taggedColTotal_eq h2f tag hB (Uσ σ) (hUσcard σ)]
    rw [hβdef, taggedColTotal_eq h2f tag hB U0 hU0card]
    exact hcol'
  have hzz : ∀ (σ : ℕ → Bool) (j : Fin s),
      zemb ⟨rk σ (idx j), hrk_lt σ (idx j)⟩ = anch (σ (j : ℕ)) j := by
    intro σ j
    have hrk := hrk_anchor σ j
    simp only [hanodef]
    apply congrArg zemb
    apply Fin.ext
    exact hrk
  have hF0 : ∀ (σ : ℕ → Bool) (i : Fin N), i ∉ J →
      valPattern B (apF B L (zemb ⟨rk σ i, hrk_lt σ i⟩)) (β.1.2 i) = 0 := by
    intro σ i hi
    have hE : β.1.2 i = ∅ := by
      by_contra hne
      exact hi ((hmemJ i).mpr hne)
    rw [hE, valPattern_empty]
  have hreadX : ∀ σ : ℕ → Bool, readVal N B L β.1.2 (Uσ σ) (hUσcard σ) = Xv σ := by
    intro σ
    rw [readVal_def]
    simp only [hXdef]
    have hpoint : ∀ i : Fin N, (Uσ σ).orderEmbOfFin (hUσcard σ) i = zemb ⟨rk σ i, hrk_lt σ i⟩ :=
      hUσord σ
    have hsum0 : (∑ i : Fin N,
          valPattern B (apF B L ((Uσ σ).orderEmbOfFin (hUσcard σ) i)) (β.1.2 i)) =
        ∑ i : Fin N, valPattern B (apF B L (zemb ⟨rk σ i, hrk_lt σ i⟩)) (β.1.2 i) :=
      Finset.sum_congr rfl (fun i _ => by rw [hpoint i])
    have h1 : (∑ i : Fin N, valPattern B (apF B L (zemb ⟨rk σ i, hrk_lt σ i⟩)) (β.1.2 i))
        = ∑ i ∈ J, valPattern B (apF B L (zemb ⟨rk σ i, hrk_lt σ i⟩)) (β.1.2 i) := by
      symm
      exact Finset.sum_subset (Finset.filter_subset _ _) (fun i _ hi => hF0 σ i hi)
    have h2 : (∑ i ∈ J, valPattern B (apF B L (zemb ⟨rk σ i, hrk_lt σ i⟩)) (β.1.2 i))
        = ∑ j : Fin s, valPattern B (apF B L (zemb ⟨rk σ (idx j), hrk_lt σ (idx j)⟩)) (β.1.2 (idx j)) := by
      simpa [hidxdef] using (sum_orderEmb J hJc
        (fun i => valPattern B (apF B L (zemb ⟨rk σ i, hrk_lt σ i⟩)) (β.1.2 i)))
    have h3 : (∑ j : Fin s, valPattern B (apF B L (zemb ⟨rk σ (idx j), hrk_lt σ (idx j)⟩)) (β.1.2 (idx j)))
        = ∑ j : Fin s, valPattern B (apF B L (anch (σ (j : ℕ)) j)) (β.1.2 (idx j)) :=
      Finset.sum_congr rfl (fun j _ => by rw [hzz σ j])
    rw [hsum0, h1, h2, h3]
  have hxmem : ∀ σ : ℕ → Bool, Xv σ ∈ P β.2 := by
    intro σ
    have hpat : (twoBoundedColor h2f N B L hB (Uσ σ) (hUσcard σ)).2 = β.1.2 := by
      have h := congrArg (fun p : ColorType N B × Tag => p.1.2) (hcolσ σ)
      rw [taggedColTotal_eq h2f tag hB (Uσ σ) (hUσcard σ)] at h
      exact h
    have hread : readVal N B L β.1.2 (Uσ σ) (hUσcard σ) = colorA h2f B L (Uσ σ) := by
      rw [← hpat]
      exact readVal_twoBoundedColor h2f hB (Uσ σ) (hUσcard σ)
    have htag' : tag (colorA h2f B L (Uσ σ)) = β.2 := by
      have h := congrArg (fun p : ColorType N B × Tag => p.2) (hcolσ σ)
      rw [taggedColTotal_eq h2f tag hB (Uσ σ) (hUσcard σ)] at h
      exact h
    have hmem : colorA h2f B L (Uσ σ) ∈ P (tag (colorA h2f B L (Uσ σ))) :=
      htag _ (colorA_mem h2f B L (Uσ σ))
    rw [← hreadX σ, hread, ← htag']
    exact hmem
  have hXsup : ∀ (σ : ℕ → Bool),
      binSupport (Xv σ) =
      (Finset.univ : Finset (Fin s)).biUnion (fun j =>
        (β.1.2 (idx j)).image (fun t : Fin (B + 1) =>
          apF B L (anch (σ (j : ℕ)) j) - B + (t : ℕ))) := by
    intro σ
    simp only [hXdef]
    rw [binSupport_sum_valPattern
      (fun j : Fin s => apF B L (anch (σ (j : ℕ)) j)) (fun j : Fin s => β.1.2 (idx j))
      (hdisj_anch σ)
      (fun j : Fin s => by have h1 := apF_ge B L (anch (σ (j : ℕ)) j); omega)]
    ext u
    simp only [Finset.mem_biUnion, binSupport_valPattern]
  have hSsub : ∀ (σ : ℕ → Bool) (j' : Fin s) (t : ℕ),
      t ∈ (β.1.2 (idx j')).image (fun w : Fin (B + 1) =>
        apF B L (anch (σ (j' : ℕ)) j') - B + (w : ℕ)) →
      t ∈ apInterval B (apF B L (anch (σ (j' : ℕ)) j')) := by
    intro σ j' t ht
    rcases Finset.mem_image.mp ht with ⟨w, hw, rfl⟩
    have h1 := apF_ge B L (anch (σ (j' : ℕ)) j')
    have h2 : (w : ℕ) ≤ B := by have := w.isLt; omega
    exact mem_apInterval.mpr ⟨by omega, by omega⟩
  have hint : ∀ (σ : ℕ → Bool) (j : Fin s) (b : Bool),
      (∃ t ∈ binSupport (Xv σ), t ∈ apInterval B (apF B L (anch b j))) ↔ σ (j : ℕ) = b := by
    intro σ j b
    constructor
    · rintro ⟨t, ht1, ht2⟩
      rw [hXsup σ] at ht1
      obtain ⟨j', _, htj'⟩ := Finset.mem_biUnion.mp ht1
      have ht3 : t ∈ apInterval B (apF B L (anch (σ (j' : ℕ)) j')) := hSsub σ j' t htj'
      by_contra hne
      have hdisj : Disjoint (apInterval B (apF B L (anch (σ (j' : ℕ)) j')))
          (apInterval B (apF B L (anch b j))) := by
        rcases ne_or_eq (anch (σ (j' : ℕ)) j') (anch b j) with h | h
        · exact apFInterval_pairwise_disjoint B L
            (Finset.mem_coe.mpr (Finset.mem_univ _)) (Finset.mem_coe.mpr (Finset.mem_univ _)) h
        · exfalso
          obtain ⟨hj', hb⟩ := hancheinj _ _ _ _ h
          subst hj'
          exact hne hb
      exact Finset.disjoint_left.mp hdisj ht3 ht2
    · intro hσ
      rw [← hσ]
      have hne : β.1.2 (idx j) ≠ ∅ := (hmemJ (idx j)).mp (hidxmem j)
      obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      refine ⟨apF B L (anch (σ (j : ℕ)) j) - B + (w : ℕ), ?_, ?_⟩
      · rw [hXsup σ]
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨w, hw, rfl⟩⟩
      · have h1 := apF_ge B L (anch (σ (j : ℕ)) j)
        have h2 : (w : ℕ) ≤ B := by have := w.isLt; omega
        exact mem_apInterval.mpr ⟨by omega, by omega⟩
  have hXinj : ∀ σ σ' : ℕ → Bool, Xv σ = Xv σ' →
      ∀ j : Fin s, σ (j : ℕ) = σ' (j : ℕ) := by
    intro σ σ' hX j
    have h1 : (∃ t ∈ binSupport (Xv σ), t ∈ apInterval B (apF B L (anch (σ (j : ℕ)) j))) :=
      (hint σ j (σ (j : ℕ))).2 rfl
    rw [hX] at h1
    exact ((hint σ' j (σ (j : ℕ))).mp h1).symm
  have hxyne : ∀ σ : ℕ → Bool, Xv σ ≠ Xv (fun j => !(σ j)) := by
    intro σ hX
    exfalso
    have h3 := hXinj σ (fun j => !(σ j)) hX ⟨0, hspos⟩
    have h4 : σ 0 = !σ 0 := h3
    cases hσ0 : σ 0 with
    | false =>
      rw [hσ0, Bool.not_false] at h4
      exact absurd h4 (by decide)
    | true =>
      rw [hσ0, Bool.not_true] at h4
      exact absurd h4 (by decide)
  have hsum : ∀ σ : ℕ → Bool, Xv σ + Xv (fun j => !(σ j)) = m := by
    intro σ
    set g1 : Fin s → ℕ := fun j =>
      valPattern B (apF B L (anch (σ (j : ℕ)) j)) (β.1.2 (idx j)) with hg1def
    set g2 : Fin s → ℕ := fun j =>
      valPattern B (apF B L (anch (!(σ (j : ℕ))) j)) (β.1.2 (idx j)) with hg2def
    set g3 : Fin s → ℕ := fun j =>
      valPattern B (apF B L (anch false j)) (β.1.2 (idx j)) with hg3def
    set g4 : Fin s → ℕ := fun j =>
      valPattern B (apF B L (anch true j)) (β.1.2 (idx j)) with hg4def
    have hper : ∀ j : Fin s, g1 j + g2 j = g3 j + g4 j := by
      intro j
      show valPattern B (apF B L (anch (σ (j : ℕ)) j)) (β.1.2 (idx j)) +
          valPattern B (apF B L (anch (!(σ (j : ℕ))) j)) (β.1.2 (idx j)) =
          valPattern B (apF B L (anch false j)) (β.1.2 (idx j)) +
          valPattern B (apF B L (anch true j)) (β.1.2 (idx j))
      cases hσ : σ (j : ℕ) <;> simp only [Bool.not_true, Bool.not_false] <;>
        first | rfl | (rw [add_comm])
    show (∑ j : Fin s, g1 j) + (∑ j : Fin s, g2 j) = ∑ j : Fin s, (g3 j + g4 j)
    calc
      (∑ j : Fin s, g1 j) + (∑ j : Fin s, g2 j) = ∑ j : Fin s, (g1 j + g2 j) :=
        (Finset.sum_add_distrib (s := (Finset.univ : Finset (Fin s))) (f := g1) (g := g2)).symm
      _ = ∑ j : Fin s, (g3 j + g4 j) := by
        apply Finset.sum_congr rfl
        intro j _
        exact hper j
  -- 第 6 步：由选取向量族计数
  refine ⟨β.2, m, s, hs_ge, ?_⟩
  set σOf : (Fin (s - 1) → Bool) → (ℕ → Bool) := fun τ j =>
    if h : (j : ℕ) < s - 1 then τ ⟨(j : ℕ), h⟩ else false with hσOfdef
  have hσOf_val : ∀ (τ : Fin (s - 1) → Bool) (j : ℕ) (hj : (j : ℕ) < s - 1),
      σOf τ j = τ ⟨(j : ℕ), hj⟩ := by
    intro τ j hj
    simp only [hσOfdef, dif_pos hj]
  have hσOf_last : ∀ (τ : Fin (s - 1) → Bool) (j : ℕ), (j : ℕ) = s - 1 →
      σOf τ j = false := by
    intro τ j hj
    have hne : ¬((j : ℕ) < s - 1) := by
      rw [hj]
      exact Nat.lt_irrefl (s - 1)
    simp only [hσOfdef, dif_neg hne]
  have hσOf_inj : Function.Injective (fun τ : Fin (s - 1) → Bool => σOf τ) := by
    intro τ τ' h
    funext j
    have hjlt : (j : ℕ) < s - 1 := j.isLt
    have h1 : σOf τ (j : ℕ) = σOf τ' (j : ℕ) := congrFun h (j : ℕ)
    rw [hσOf_val τ (j : ℕ) hjlt, hσOf_val τ' (j : ℕ) hjlt] at h1
    exact h1
  have hinjT : Function.Injective (fun τ : Fin (s - 1) → Bool =>
      min (Xv (σOf τ)) (Xv (fun j => !(σOf τ j)))) := by
    intro τ τ' hmin
    have h1 := hsum (σOf τ)
    have h2 := hsum (σOf τ')
    have hmin' : min (Xv (σOf τ)) (Xv (fun j => !(σOf τ j))) =
        min (Xv (σOf τ')) (Xv (fun j => !(σOf τ' j))) := hmin
    have h4 := pair_min_determines h1 h2 hmin'
    rcases h4 with h | h
    · have hinj := hXinj (σOf τ) (σOf τ') h
      funext j
      have hjlt : (j : ℕ) < s - 1 := j.isLt
      have hj : σOf τ (j : ℕ) = σOf τ' (j : ℕ) := hinj ⟨(j : ℕ), by omega⟩
      rw [hσOf_val τ (j : ℕ) hjlt, hσOf_val τ' (j : ℕ) hjlt] at hj
      exact hj
    · exfalso
      have heq := hXinj (σOf τ) (fun j => !(σOf τ' j)) h
      have hlast := heq ⟨s - 1, by omega⟩
      rw [hσOf_last τ _ rfl, hσOf_last τ' _ rfl] at hlast
      simp at hlast
  set T : Finset ℕ := (Finset.univ : Finset (Fin (s - 1) → Bool)).image
    (fun τ => min (Xv (σOf τ)) (Xv (fun j => !(σOf τ j)))) with hTdef
  have hTcard : T.card = 2 ^ (s - 1) := by
    rw [hTdef, Finset.card_image_of_injective _ hinjT, Finset.card_univ]
    simp [Fintype.card_fun]
  have hTsub : T ⊆ (Finset.range (m + 1)).filter
      (fun a => a ∈ P β.2 ∧ m - a ∈ P β.2 ∧ a ≤ m - a) := by
    intro a ha
    rw [hTdef, Finset.mem_image] at ha
    obtain ⟨τ, _, rfl⟩ := ha
    have hxm : Xv (σOf τ) ∈ P β.2 := hxmem (σOf τ)
    have hym : Xv (fun j : ℕ => !(σOf τ j)) ∈ P β.2 := hxmem (fun j : ℕ => !(σOf τ j))
    have hxy : Xv (σOf τ) + Xv (fun j : ℕ => !(σOf τ j)) = m := hsum (σOf τ)
    have hmin_le : min (Xv (σOf τ)) (Xv (fun j : ℕ => !(σOf τ j))) ≤ Xv (σOf τ) :=
      min_le_left _ _
    have hmin_le2 : min (Xv (σOf τ)) (Xv (fun j : ℕ => !(σOf τ j))) ≤
        Xv (fun j : ℕ => !(σOf τ j)) := min_le_right _ _
    refine Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩
    · refine Finset.mem_range.mpr (by omega)
    · by_cases h : Xv (σOf τ) ≤ Xv (fun j : ℕ => !(σOf τ j))
      · rw [min_eq_left h]; exact hxm
      · rw [min_eq_right (by omega)]; exact hym
    · by_cases h : Xv (σOf τ) ≤ Xv (fun j : ℕ => !(σOf τ j))
      · rw [min_eq_left h]
        have h2 : m - Xv (σOf τ) = Xv (fun j : ℕ => !(σOf τ j)) := by omega
        rw [h2]; exact hym
      · rw [min_eq_right (by omega)]
        have h2 : m - Xv (fun j : ℕ => !(σOf τ j)) = Xv (σOf τ) := by omega
        rw [h2]; exact hxm
    · omega
  calc
    2 ^ (s - 1) = T.card := hTcard.symm
    _ ≤ repCount (P β.2) m := Finset.card_le_card hTsub

end ErdosTuran
