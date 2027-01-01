import ErdosTuran.TwoBoundedRead

/-!
# 2-bounded 基的定量抽取（M3 第七阶段 D）

主定理 `twoBounded_repCount_lower`：若 `A` 以 `f` 为 2-bounded，则对每个 `N ≥ 2`，
存在 `m` 与 `s` 使 `N ≤ 2 s` 且 `2^(s-1) ≤ repCount A m`。

本文件先实现 Ramsey 设定与 `N ≤ 2 s`（`s = |J|` 为齐次颜色中非空窗口数）。
-/

namespace ErdosTuran

open scoped BigOperators
open Finset

/-- 补全为全定义的颜色函数：当 `U.card = N` 时取 `twoBoundedColor`，否则取默认色。 -/
noncomputable def colTotal {A : Set ℕ} {f : ℕ → ℕ} (h2f : IsBoundedBy A f)
    (N B R : ℕ) (hB : f N + 1 = B) (U : Finset (Fin R)) : ColorType N B :=
  if hU : U.card = N then twoBoundedColor h2f N B R hB U hU
  else (true, fun _ => ∅)

lemma colTotal_eq {A : Set ℕ} {f : ℕ → ℕ} (h2f : IsBoundedBy A f)
    {N B R : ℕ} (hB : f N + 1 = B) (U : Finset (Fin R)) (hU : U.card = N) :
    colTotal h2f N B R hB U = twoBoundedColor h2f N B R hB U hU := by
  simp [colTotal, hU]

/-- `univ` 上按 `orderEmbOfFin` 重排过滤计数。 -/
lemma card_filter_orderEmb {α : Type*} [LinearOrder α] [DecidableEq α]
    (U : Finset α) {k : ℕ} (hU : U.card = k) (p : α → Prop) [DecidablePred p] :
    ((Finset.univ : Finset (Fin k)).filter (fun i => p (U.orderEmbOfFin hU i))).card =
      (U.filter p).card := by
  have hset : (U.filter p) =
      (Finset.univ.filter (fun i : Fin k => p (U.orderEmbOfFin hU i))).image (U.orderEmbOfFin hU) := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_filter] at hx
      have hxrange : x ∈ Set.range (U.orderEmbOfFin hU) := by
        rw [Finset.range_orderEmbOfFin]; exact hx.1
      obtain ⟨i, hi⟩ := hxrange
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hi]; exact hx.2⟩, hi⟩
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_filter] at hi
      exact Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem U hU i, hi.2⟩
  rw [hset, Finset.card_image_of_injective _ (U.orderEmbOfFin hU).injective]

/-- 某个 `a ∈ A` 是 `U` 的 2-bounded 分解中被选出的那个元素。 -/
lemma hitCount_ge_half {A : Set ℕ} {f : ℕ → ℕ} (h2f : IsBoundedBy A f)
    {N B R : ℕ} (hB : f N + 1 = B)
    (U : Finset (Fin R)) (hU : U.card = N) :
    N ≤ 2 * hitCount B (colorA h2f B R U) U := by
  classical
  set nU : ℕ := U.sum (fun i => 2 ^ (apF B R i)) with hnU
  set x : ℕ := pickX h2f nU with hx
  set y : ℕ := pickY h2f nU with hy
  have hsup : binSupport nU = U.image (apF B R) := by
    rw [hnU]
    exact binSupport_sum_two_pow_image (apF B R) (apF_injective B R) U
  have hbd : (binSupport x ∪ binSupport y).card ≤ f N := by
    have hb := pick_bd h2f nU
    have hcard : (U.image (apF B R)).card = N := by
      rw [Finset.card_image_of_injective _ (apF_injective B R), hU]
    rw [hsup, hcard] at hb
    exact hb
  have hloc := two_bounded_localization h2f hB U hU
    (pickX_mem h2f nU) (pickY_mem h2f nU)
    (by rw [hnU]; exact pick_sum h2f nU) hbd
  have hadd := hitCount_add_ge_card (B := B) U x y hloc.2
  have hcard : U.card = N := hU
  -- colorA 是 x、y 中命中数较大者
  have hca : colorA h2f B R U = if hitCount B x U ≥ hitCount B y U then x else y := by
    unfold colorA colorBit
    rw [← hx, ← hy]
    by_cases h : hitCount B x U ≥ hitCount B y U <;> simp [h]
  rw [hca]
  split_ifs with h
  · omega
  · omega

end ErdosTuran
