import Mathlib
import ErdosTuran.Sparsity

noncomputable section
open Classical

/-!
# 有界间隙（Syndetic）集不可能表示有界

设 A ⊆ ℕ₀。称 A **有界间隙（syndetic，间隙 ≤ g）**，若每个长度 g+1 的
窗口 [n, n+g] 都至少含一个 A 的元素。直观上 A 在数轴上"没有太长的空洞"。

本文件证明：若 A 有界间隙，则 A 的（无序）表示函数必无界。等价地，
若 A 表示有界（∃M, ∀n, r_A(n) ≤ M），则 A 有**任意长的空隙**：
对每个 g，存在长度 g+1 的窗口完全避开 A。

## 证明结构（纯有限组合，零外部输入）

1. syndetic 计数下界：把 [0, K(g+1)+g] 分成 K+1 个两两不交的窗口
   [k(g+1), k(g+1)+g]（k=0..K），每个窗口取一个 A 见证，得单射
   k ↦ a_k，故 |A ∩ [0, K(g+1)+g]| ≥ K+1（线性下界）。
2. 稀疏性上界（第 17 轮 bounded_sparsity）：|A ∩ [0,N]|² ≤ 2M(2N+1)。
3. 取 K = 4M(g+1)+1，N = K(g+1)+g，则 (K+1)² > 2M(2N+1)，矛盾。

## 逻辑地位

这是 Erdős–Turán 稀疏观察与 syndetic 线性密度的直接结合，初等、独立形式化，
非新数学。它与"正下密度集表示无界"互补（后者要求密度常数 c ≥ 1，而 syndetic
只保证密度 ≥ 1/(g+1)，不被前者覆盖），不证明/证伪 Erdős–Turán 猜想。
-/

namespace ErdosTuran

/-- 有界间隙（syndetic，间隙 ≤ g）：每个窗口 [n, n+g] 都遇到 A。 -/
def IsSyndeticWith (g : ℕ) (A : Set ℕ) : Prop :=
  ∀ n : ℕ, ∃ a ∈ A, n ≤ a ∧ a ≤ n + g

/-- syndetic 在超集下保持。 -/
lemma syndetic_mono {A B : Set ℕ} (hsub : A ⊆ B) (g : ℕ) (hA : IsSyndeticWith g A) :
    IsSyndeticWith g B := by
  intro n
  rcases hA n with ⟨a, haA, hna, han⟩
  exact ⟨a, hsub haA, hna, han⟩

/-- 有界表示在子集下保持（表示函数关于底集合单调）。 -/
lemma isBounded_subset {A B : Set ℕ} (hsub : A ⊆ B) (hB : IsBounded B) : IsBounded A := by
  rcases hB with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  intro n
  exact (repCount_mono hsub n).trans (hM n)

/-- **计数下界**：若 A 间隙 ≤ g，则对每个 K，
    K+1 ≤ |A ∩ [0, K(g+1)+g]|。
    证明：K+1 个窗口 [k(g+1), k(g+1)+g] 两两不交，取见证得单射。 -/
lemma syndetic_card_lower (g : ℕ) (A : Set ℕ) (hs : IsSyndeticWith g A) (K : ℕ) :
    K + 1 ≤ ((Finset.range (K * (g + 1) + g + 1)).filter (fun a => a ∈ A)).card := by
  let pick : ℕ → ℕ := fun k => Classical.choose (hs (k * (g + 1)))
  have pick_mem (k : ℕ) : pick k ∈ A := (Classical.choose_spec (hs (k * (g + 1)))).1
  have pick_ge (k : ℕ) : k * (g + 1) ≤ pick k := (Classical.choose_spec (hs (k * (g + 1)))).2.1
  have pick_le (k : ℕ) : pick k ≤ k * (g + 1) + g := (Classical.choose_spec (hs (k * (g + 1)))).2.2
  have hinj : Set.InjOn pick (Finset.range (K + 1) : Set ℕ) := by
    intro k1 hk1 k2 hk2 heq
    simp only [Finset.mem_coe, Finset.mem_range] at hk1 hk2
    by_cases hlt : k1 < k2
    · have hk12 : k1 + 1 ≤ k2 := by omega
      have hmul : (k1 + 1) * (g + 1) ≤ k2 * (g + 1) :=
        Nat.mul_le_mul_right (g + 1) hk12
      have hexp : (k1 + 1) * (g + 1) = k1 * (g + 1) + (g + 1) := by ring
      have hmono : k1 * (g + 1) + g < k2 * (g + 1) := by
        rw [hexp] at hmul
        omega
      have hp1 : pick k2 ≤ k1 * (g + 1) + g := by simpa [heq] using pick_le k1
      have hp2 : k2 * (g + 1) ≤ pick k2 := pick_ge k2
      omega
    · by_cases hgt : k2 < k1
      · have hk21 : k2 + 1 ≤ k1 := by omega
        have hmul : (k2 + 1) * (g + 1) ≤ k1 * (g + 1) :=
          Nat.mul_le_mul_right (g + 1) hk21
        have hexp : (k2 + 1) * (g + 1) = k2 * (g + 1) + (g + 1) := by ring
        have hmono : k2 * (g + 1) + g < k1 * (g + 1) := by
          rw [hexp] at hmul
          omega
        have hp1 : pick k1 ≤ k2 * (g + 1) + g := by simpa [heq] using pick_le k2
        have hp2 : k1 * (g + 1) ≤ pick k1 := pick_ge k1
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
      have hp := pick_le k
      omega
    · exact pick_mem k
  rw [← hScard]
  exact Finset.card_le_card hSsub

/-- **核心定理**：有界间隙集不可能表示有界。 -/
theorem syndetic_not_bounded (g : ℕ) (A : Set ℕ) (hs : IsSyndeticWith g A) : ¬ IsBounded A := by
  intro hB
  rcases hB with ⟨M, hM⟩
  let K : ℕ := 4 * M * (g + 1) + 1
  let N : ℕ := K * (g + 1) + g
  have hlower : K + 1 ≤ ((Finset.range (N + 1)).filter (fun a => a ∈ A)).card := by
    dsimp [N]
    exact syndetic_card_lower g A hs K
  have hsparse := bounded_sparsity A M hM N
  have hsq : (K + 1) ^ 2 ≤ ((Finset.range (N + 1)).filter (fun a => a ∈ A)).card ^ 2 := by
    exact pow_le_pow_left₀ (by positivity) hlower 2
  have hchain : (K + 1) ^ 2 ≤ 2 * M * (2 * N + 1) := hsq.trans hsparse
  have hbad : 2 * M * (2 * N + 1) < (K + 1) ^ 2 := by
    dsimp [N, K]
    nlinarith
  exact (not_lt_of_ge hchain) hbad

/-- **推论**：表示有界的集合有任意长空隙——对每个 g，存在长度 g+1 的窗口避开 A。 -/
theorem bounded_has_arbitrarily_long_gaps (A : Set ℕ) (hB : IsBounded A) (g : ℕ) :
    ∃ n : ℕ, ∀ a ∈ A, ¬(n ≤ a ∧ a ≤ n + g) := by
  by_contra h
  push Not at h
  have hs : IsSyndeticWith g A := by
    intro n
    rcases h n with ⟨a, haA, hna, han⟩
    exact ⟨a, haA, hna, han⟩
  exact syndetic_not_bounded g A hs hB

end ErdosTuran
