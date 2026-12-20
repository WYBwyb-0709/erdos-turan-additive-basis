import Mathlib
import ErdosTuran.Syndetic

noncomputable section
open Classical

/-!
# 空隙的定量定位：有界表示集的空窗出现在明确范围内

第 25 轮 `bounded_has_arbitrarily_long_gaps` 只证明：有界表示集对每个 g 都存在
长度 g+1 的空窗，但**没有说明空窗在哪里**。本轮把它定量定位：

    若 ∀n, r_A(n) ≤ M，则对每个 g，存在空窗起点 x 满足
        x ≤ (4M(g+1)+1)(g+1)，
    即窗口 [x, x+g] 完全避开 A。

## 证明结构（反证 + 局部单射计数）

1. 假设所有起点 x ≤ Bound := K(g+1) 的窗口 [x, x+g] 都命中 A（K = 4M(g+1)+1）。
2. 特别地，对每个 k=0..K，窗口 [k(g+1), k(g+1)+g] 命中 A，取见证 a_k。
3. 这些窗口两两不交 ⟹ a_k 互不相同 ⟹ K+1 ≤ |A∩[0, K(g+1)+g]|（局部单射计数）。
4. 由第 17 轮 bounded_sparsity：|A∩[0,N]|² ≤ 2M(2N+1)，N = K(g+1)+g。
5. 由第 25 轮同一不等式 (K+1)² > 2M(2N+1)，矛盾。

## 逻辑地位

这是第 25 轮存在性结果的**定量加强**（给出空窗位置的显式上界），
初等、独立形式化，非新数学，不证明/证伪 Erdős–Turán 猜想。
-/

namespace ErdosTuran

/-- 局部窗口见证计数下界：若对每个 k=0..K，窗口 [k(g+1), k(g+1)+g] 都命中 A，
    则 K+1 ≤ |A ∩ [0, K(g+1)+g]|。这是 syndetic_card_lower 的局部化版本。 -/
lemma window_witness_card_lower (g K : ℕ) (A : Set ℕ)
    (hw : ∀ k ≤ K, ∃ a ∈ A, k * (g + 1) ≤ a ∧ a ≤ k * (g + 1) + g) :
    K + 1 ≤ ((Finset.range (K * (g + 1) + g + 1)).filter (fun a => a ∈ A)).card := by
  let pick : ℕ → ℕ := fun k => if hk : k ≤ K then Classical.choose (hw k hk) else 0
  have pick_mem (k : ℕ) (hk : k ≤ K) : pick k ∈ A := by
    simp only [pick, hk, dite_true]
    exact (Classical.choose_spec (hw k hk)).1
  have pick_ge (k : ℕ) (hk : k ≤ K) : k * (g + 1) ≤ pick k := by
    simp only [pick, hk, dite_true]
    exact (Classical.choose_spec (hw k hk)).2.1
  have pick_le (k : ℕ) (hk : k ≤ K) : pick k ≤ k * (g + 1) + g := by
    simp only [pick, hk, dite_true]
    exact (Classical.choose_spec (hw k hk)).2.2
  have hinj : Set.InjOn pick (Finset.range (K + 1) : Set ℕ) := by
    intro k1 hk1 k2 hk2 heq
    simp only [Finset.mem_coe, Finset.mem_range] at hk1 hk2
    have hk1K : k1 ≤ K := by omega
    have hk2K : k2 ≤ K := by omega
    by_cases hlt : k1 < k2
    · have hk12 : k1 + 1 ≤ k2 := by omega
      have hmul : (k1 + 1) * (g + 1) ≤ k2 * (g + 1) :=
        Nat.mul_le_mul_right (g + 1) hk12
      have hexp : (k1 + 1) * (g + 1) = k1 * (g + 1) + (g + 1) := by ring
      have hmono : k1 * (g + 1) + g < k2 * (g + 1) := by
        rw [hexp] at hmul
        omega
      have hp1 : pick k2 ≤ k1 * (g + 1) + g := by
        rw [← heq]
        exact pick_le k1 hk1K
      have hp2 : k2 * (g + 1) ≤ pick k2 := pick_ge k2 hk2K
      omega
    · by_cases hgt : k2 < k1
      · have hk21 : k2 + 1 ≤ k1 := by omega
        have hmul : (k2 + 1) * (g + 1) ≤ k1 * (g + 1) :=
          Nat.mul_le_mul_right (g + 1) hk21
        have hexp : (k2 + 1) * (g + 1) = k2 * (g + 1) + (g + 1) := by ring
        have hmono : k2 * (g + 1) + g < k1 * (g + 1) := by
          rw [hexp] at hmul
          omega
        have hp1 : pick k1 ≤ k2 * (g + 1) + g := by
          simpa [heq] using pick_le k2 hk2K
        have hp2 : k1 * (g + 1) ≤ pick k1 := pick_ge k1 hk1K
        omega
      · omega
  let S : Finset ℕ := (Finset.range (K + 1)).image pick
  have hScard : S.card = K + 1 := by
    calc
      S.card = (Finset.range (K + 1)).card := by
        unfold S
        exact Finset.card_image_of_injOn hinj
      _ = K + 1 := by simp
  have hSsub : S ⊆ (Finset.range (K * (g + 1) + g + 1)).filter (fun a => a ∈ A) := by
    intro x hx
    simp only [S, Finset.mem_image] at hx
    rcases hx with ⟨k, hk, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · have hklt : k < K + 1 := by simpa only [Finset.mem_range] using hk
      have hkK : k ≤ K := by omega
      have hkg : k * (g + 1) ≤ K * (g + 1) := Nat.mul_le_mul_right (g + 1) hkK
      have hp := pick_le k hkK
      omega
    · have hklt : k < K + 1 := by simpa only [Finset.mem_range] using hk
      exact pick_mem k (by omega)
  rw [← hScard]
  exact Finset.card_le_card hSsub

/-- **主定理（定量定位）**：若 ∀n, r_A(n) ≤ M，则对每个 g，存在空窗起点
    x ≤ (4M(g+1)+1)(g+1) 使窗口 [x, x+g] 完全避开 A。 -/
theorem bounded_has_gap_in_range (A : Set ℕ) (M : ℕ) (hM : ∀ n, repCount A n ≤ M) (g : ℕ) :
    ∃ x : ℕ, x ≤ (4 * M * (g + 1) + 1) * (g + 1) ∧ ∀ a ∈ A, ¬(x ≤ a ∧ a ≤ x + g) := by
  let K : ℕ := 4 * M * (g + 1) + 1
  let Bound : ℕ := K * (g + 1)
  let N : ℕ := K * (g + 1) + g
  by_contra h
  push Not at h
  have hw : ∀ k ≤ K, ∃ a ∈ A, k * (g + 1) ≤ a ∧ a ≤ k * (g + 1) + g := by
    intro k hk
    apply h (k * (g + 1))
    change k * (g + 1) ≤ K * (g + 1)
    exact Nat.mul_le_mul_right (g + 1) hk
  have hlower : K + 1 ≤ ((Finset.range (N + 1)).filter (fun a => a ∈ A)).card := by
    dsimp [N]
    exact window_witness_card_lower g K A hw
  have hsparse := bounded_sparsity A M hM N
  have hsq : (K + 1) ^ 2 ≤ ((Finset.range (N + 1)).filter (fun a => a ∈ A)).card ^ 2 := by
    exact pow_le_pow_left₀ (by positivity) hlower 2
  have hchain : (K + 1) ^ 2 ≤ 2 * M * (2 * N + 1) := hsq.trans hsparse
  have hbad : 2 * M * (2 * N + 1) < (K + 1) ^ 2 := by
    dsimp [N, K]
    nlinarith
  exact (not_lt_of_ge hchain) hbad

/-- **推论（区间内空窗）**：若 N ≥ (4M(g+1)+1)(g+1)+g，则 [0,N] 内存在长度 g+1 的空窗。 -/
theorem bounded_has_gap_in_interval (A : Set ℕ) (M : ℕ) (hM : ∀ n, repCount A n ≤ M)
    (g N : ℕ) (hN : (4 * M * (g + 1) + 1) * (g + 1) + g ≤ N) :
    ∃ x : ℕ, x ≤ N ∧ x + g ≤ N ∧ ∀ a ∈ A, ¬(x ≤ a ∧ a ≤ x + g) := by
  rcases bounded_has_gap_in_range A M hM g with ⟨x, hxB, hxempty⟩
  refine ⟨x, ?_, ?_, hxempty⟩
  · exact hxB.trans (by omega)
  · omega

end ErdosTuran
