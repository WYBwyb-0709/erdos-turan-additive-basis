import ErdosTuran.TwoBoundedPairs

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

**本文件自第 35 轮起是薄层**：全部构造性工作（有限 Ramsey、齐次化、锚点行布局、
读回值 `X σ`、单射性）都在 `TwoBoundedPairs.lean` 中，本文件只保留
NS 2004 Proof of Theorem 2 的**最后一步：由选取向量族计数**。

`TwoBoundedPairs.twoBounded_pairs_exists` 给出的骨架（记 `Xv σ = ∑_j (if σ j then v j else u j)`）：

1. `N ≤ 2 s`（命中窗口数 `s` 至少占 `N` 的一半）；
2. `∀ σ`, `X σ ∈ P t`（公共标签 `t` 对应 NS 原文的 `α(n)`）；
3. `∀ σ`, `X σ + X(¬σ) = m`（与 `σ` 无关的常数）；
4. `σ ↦ X σ` 单射；
5. `∀ j`, `u j < v j`（同一模式读自两个不同窗口，NS 2008 Hilbert 立方所需）。

零 sorry、零自定义 axiom。
-/

namespace ErdosTuran

open scoped BigOperators
open Finset

/-- **NS 2004 Theorem 2/3 的定量抽取定理**（带标签泛化版）：

    若 `A` 以 `f` 为 2-bounded，且 `P : Tag → Set ℕ`、`tag : ℕ → Tag` 满足
    「每个 `a ∈ A` 落在 `P (tag a)` 中」，则对每个 `N ≥ 2` 存在 `t ∈ Tag`、`m, s` 使
    `N ≤ 2 s` 且 `2^(s-1) ≤ repCount (P t) m`。 -/
theorem twoBounded_tagged_repCount_lower {A : Set ℕ} {f : ℕ → ℕ} {Tag : Type}
    [Fintype Tag] [DecidableEq Tag] (h2f : IsBoundedBy A f) (N : ℕ) (hN : 2 ≤ N)
    (P : Tag → Set ℕ) (tag : ℕ → Tag) (htag : ∀ a ∈ A, a ∈ P (tag a)) :
    ∃ (t : Tag) (m s : ℕ), N ≤ 2 * s ∧ 2 ^ (s - 1) ≤ repCount (P t) m := by
  classical
  obtain ⟨t, s, u, v, m, hs_ge, hmem, hsum, hinj, huv⟩ :=
    twoBounded_pairs_exists h2f N hN P tag htag
  -- 骨架给出的选取向量求和
  let Xv : (ℕ → Bool) → ℕ := fun σ => ∑ j : Fin s, if σ (j : ℕ) then v j else u j
  have hxmem : ∀ σ : ℕ → Bool, Xv σ ∈ P t := by
    intro σ
    exact hmem σ
  have hsum : ∀ σ : ℕ → Bool, Xv σ + Xv (fun j => !(σ j)) = m := by
    intro σ
    exact hsum σ
  have hXinj : ∀ σ σ' : ℕ → Bool, Xv σ = Xv σ' →
      ∀ j : Fin s, σ (j : ℕ) = σ' (j : ℕ) := by
    intro σ σ' h
    exact hinj σ σ' h
  -- 第 6 步：由选取向量族计数
  refine ⟨t, m, s, hs_ge, ?_⟩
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
      (fun a => a ∈ P t ∧ m - a ∈ P t ∧ a ≤ m - a) := by
    intro a ha
    rw [hTdef, Finset.mem_image] at ha
    obtain ⟨τ, _, rfl⟩ := ha
    have hxm : Xv (σOf τ) ∈ P t := hxmem (σOf τ)
    have hym : Xv (fun j : ℕ => !(σOf τ j)) ∈ P t := hxmem (fun j : ℕ => !(σOf τ j))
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
    _ ≤ repCount (P t) m := Finset.card_le_card hTsub

end ErdosTuran
