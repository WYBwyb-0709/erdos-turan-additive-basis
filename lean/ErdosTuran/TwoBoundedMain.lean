import ErdosTuran.TwoBoundedTagged

/-!
# 2-bounded 基的定量主定理（M3 第七阶段 E）

`twoBounded_repCount_lower`：若 `A` 以 `f` 为 2-bounded，则对每个 `N ≥ 2`，
存在 `m, s` 使 `N ≤ 2 s` 且 `2^(s-1) ≤ repCount A m`。
这是 Nešetřil–Serra 2004 Theorem 2 在 `d = 2, h = 2` 情形的定量形式。

本文件是 `TwoBoundedTagged` 中泛化定理 `twoBounded_tagged_repCount_lower`
（带标签版本）的推论层，并附两个精确化增量：

* `twoBounded_repCount_ge_two_pow`：论文精确形式 `2^(N/2 - 1) ≤ repCount A m`
  （对应 NS 2004 原文的 `2^{N/h-1}`，`h = 2`）；
* `IsBoundedBy_isAsymptoticBasis`：2-bounded 分解蕴含二阶渐近基。

证明主体（含锚点行布局、Ramsey 齐次化、读回值与无序对计数）在
`TwoBoundedTagged.lean` 中，零 sorry、零自定义 axiom。
-/

namespace ErdosTuran

/-- **2-bounded 基的定量抽取定理**（Nešetřil–Serra 2004 Theorem 2，`d = 2, h = 2`）：
    若 `A` 以 `f` 为 2-bounded，则对每个 `N ≥ 2` 存在 `m, s` 使
    `N ≤ 2 s` 且 `2^(s-1) ≤ repCount A m`。 -/
theorem twoBounded_repCount_lower {A : Set ℕ} {f : ℕ → ℕ} (h2f : IsBoundedBy A f)
    (N : ℕ) (hN : 2 ≤ N) :
    ∃ m s : ℕ, N ≤ 2 * s ∧ 2 ^ (s - 1) ≤ repCount A m := by
  obtain ⟨t, m, s, h1, h2⟩ :=
    twoBounded_tagged_repCount_lower h2f N hN (fun _ => A) (fun _ => ())
      (fun _ ha => ha)
  exact ⟨m, s, h1, h2⟩

/-- **论文精确形式的定量推论**（NS 2004 原文 `2^{N/h-1}`，`h = 2`）：
    若 `A` 以 `f` 为 2-bounded，则对每个 `N ≥ 2` 存在 `m` 使
    `2^(N/2 - 1) ≤ repCount A m`。 -/
theorem twoBounded_repCount_ge_two_pow {A : Set ℕ} {f : ℕ → ℕ} (h2f : IsBoundedBy A f)
    (N : ℕ) (hN : 2 ≤ N) : ∃ m, 2 ^ (N / 2 - 1) ≤ repCount A m := by
  obtain ⟨m, s, h1, h2⟩ := twoBounded_repCount_lower h2f N hN
  refine ⟨m, ?_⟩
  have hdiv : N / 2 ≤ s := by omega
  have hexp : N / 2 - 1 ≤ s - 1 := by omega
  have hpow : 2 ^ (N / 2 - 1) ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by omega) hexp
  omega

/-- **2-bounded 分解蕴含二阶渐近基**：`IsBoundedBy A f` 给出每个 `n` 的
    `A` 中分解 `n = x + y`，故 `A` 是（渐近）二阶加法基。 -/
lemma IsBoundedBy_isAsymptoticBasis {A : Set ℕ} {f : ℕ → ℕ} (h2f : IsBoundedBy A f) :
    IsAsymptoticBasis A := by
  classical
  refine ⟨0, ?_⟩
  intro n _
  obtain ⟨x, hxA, y, hyA, hsum, hbd⟩ := h2f n
  have hmin : min x y ∈ A := by
    by_cases hxy : x ≤ y
    · rw [min_eq_left hxy]; exact hxA
    · rw [min_eq_right (by omega)]; exact hyA
  have hmax : max x y ∈ A := by
    by_cases hxy : x ≤ y
    · rw [max_eq_right hxy]; exact hyA
    · rw [max_eq_left (by omega)]; exact hxA
  have hmm : min x y ≤ max x y := min_le_max
  have hnm : n = min x y + max x y := by omega
  unfold repCount
  refine Finset.card_pos.mpr ⟨min x y, ?_⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
  refine ⟨hmin, ?_, ?_⟩
  · have h1 : n - min x y = max x y := by omega
    rw [h1]; exact hmax
  · omega

end ErdosTuran
