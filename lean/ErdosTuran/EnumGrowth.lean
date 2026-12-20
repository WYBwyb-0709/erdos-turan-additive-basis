import Mathlib
import ErdosTuran.AdditiveBasis
import ErdosTuran.Sparsity

/-!
# 第28轮：有界表示集的枚举增长下界

把第 17 轮的稀疏性 |A∩[0,N]| ≤ √(2M(2N+1)) 翻译成**枚举视角**：
若 A 无限且表示数有界 M，则 A 的第 k 个元素 aₖ 满足
  (k+1)² ≤ 2M(2·aₖ + 1)，
即 aₖ ≥ ((k+1)² − 2M)/(4M) = Ω(k²)。
于是有界表示集的元素必须平方稀疏，相邻元素间距不可能一直很小。

本文件全部为初等、独立形式化；不触及 sup r = ∞，不证明/证伪 Erdős–Turán 猜想。
-/

open Classical
noncomputable section

namespace ErdosTuran

/-- 存在界 n 使 A∩[0,n] 的元素个数 > k（A 无限时）。 -/
lemma exists_nthMem_bound (A : Set ℕ) (hA : A.Infinite) (k : ℕ) :
    ∃ n, k < ((Finset.range (n + 1)).filter (fun a => a ∈ A)).card := by
  obtain ⟨t, htA, htcard⟩ := hA.exists_subset_card_eq (k + 1)
  let n := t.sum id
  refine ⟨n, ?_⟩
  have htsub : t ⊆ (Finset.range (n + 1)).filter (fun a => a ∈ A) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · exact Nat.lt_succ_of_le (Finset.single_le_sum (fun b _ => Nat.zero_le b) ha)
    · exact htA (by simpa using ha)
  have hcardle := Finset.card_le_card htsub
  omega

/-- A 的第 k 个元素：使 |A∩[0,n]| > k 的最小 n。 -/
def nthMem (A : Set ℕ) (hA : A.Infinite) (k : ℕ) : ℕ :=
  Nat.find (exists_nthMem_bound A hA k)

/-- 基本性质：|A∩[0,aₖ]| > k。 -/
lemma nthMem_spec (A : Set ℕ) (hA : A.Infinite) (k : ℕ) :
    k < ((Finset.range (nthMem A hA k + 1)).filter (fun a => a ∈ A)).card := by
  exact Nat.find_spec (exists_nthMem_bound A hA k)

/-- 最小性：若 |A∩[0,n]| > k，则 aₖ ≤ n。 -/
lemma nthMem_le_of_count_gt (A : Set ℕ) (hA : A.Infinite) {k n : ℕ}
    (hn : k < ((Finset.range (n + 1)).filter (fun a => a ∈ A)).card) :
    nthMem A hA k ≤ n := by
  exact Nat.find_min' (exists_nthMem_bound A hA k) hn

/-- aₖ ∈ A。 -/
lemma nthMem_mem (A : Set ℕ) (hA : A.Infinite) (k : ℕ) : nthMem A hA k ∈ A := by
  let n := nthMem A hA k
  have hspec : k < ((Finset.range (n + 1)).filter (fun a => a ∈ A)).card := by
    simpa [n] using nthMem_spec A hA k
  by_contra hnot
  by_cases hn0 : n = 0
  · have h0not : 0 ∉ A := by
      intro h0
      apply hnot
      change n ∈ A
      rw [hn0]
      exact h0
    have hfilter : (Finset.range (0 + 1)).filter (fun a => a ∈ A) = ∅ := by
      rw [show Finset.range (0 + 1) = {0} by decide]
      simp [h0not]
    rw [hn0, hfilter] at hspec
    simp at hspec
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hnm1 : (n - 1) + 1 = n := Nat.sub_add_cancel hnpos
    have hle : nthMem A hA k ≤ n - 1 := by
      apply nthMem_le_of_count_gt A hA (n := n - 1)
      have hfilter : (Finset.range ((n - 1) + 1)).filter (fun a => a ∈ A) =
          (Finset.range (n + 1)).filter (fun a => a ∈ A) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · intro ha
          have halt : a < n := by
            rw [← hnm1]
            exact ha.1
          exact ⟨Nat.lt_trans halt (Nat.lt_succ_self n), ha.2⟩
        · intro ha
          have halt : a < n := by
            have hane : a ≠ n := by
              intro heq
              subst a
              exact hnot ha.2
            omega
          exact ⟨by rwa [hnm1], ha.2⟩
      rwa [hfilter]
    dsimp [n] at hle
    omega

/-- 计数恰好：|A∩[0,aₖ]| = k + 1。 -/
lemma nthMem_count (A : Set ℕ) (hA : A.Infinite) (k : ℕ) :
    ((Finset.range (nthMem A hA k + 1)).filter (fun a => a ∈ A)).card = k + 1 := by
  let n := nthMem A hA k
  have hspec : k < ((Finset.range (n + 1)).filter (fun a => a ∈ A)).card := by
    simpa [n] using nthMem_spec A hA k
  have hmem : n ∈ A := by
    simpa [n] using nthMem_mem A hA k
  have hge : k + 1 ≤ ((Finset.range (n + 1)).filter (fun a => a ∈ A)).card := by omega
  have hle : ((Finset.range (n + 1)).filter (fun a => a ∈ A)).card ≤ k + 1 := by
    by_cases hn0 : n = 0
    · have h0mem : 0 ∈ A := by
        rw [← hn0]
        exact hmem
      have hfilter : (Finset.range (0 + 1)).filter (fun a => a ∈ A) = {0} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · intro ha
          omega
        · intro ha
          subst a
          exact ⟨by omega, h0mem⟩
      rw [hn0, hfilter]
      simp
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hnm1 : (n - 1) + 1 = n := Nat.sub_add_cancel hnpos
      have hnot : ¬ k < ((Finset.range n).filter (fun a => a ∈ A)).card := by
        intro hgt
        have hle' : nthMem A hA k ≤ n - 1 := by
          apply nthMem_le_of_count_gt A hA (n := n - 1)
          have heq : (Finset.range ((n - 1) + 1)).filter (fun a => a ∈ A) =
              (Finset.range n).filter (fun a => a ∈ A) := by
            rw [hnm1]
          rwa [heq]
        dsimp [n] at hle'
        omega
      have hfilter : (Finset.range (n + 1)).filter (fun a => a ∈ A) =
          insert n ((Finset.range n).filter (fun a => a ∈ A)) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
        constructor
        · intro ha
          by_cases han : a = n
          · exact Or.inl han
          · right
            exact ⟨by omega, ha.2⟩
        · intro ha
          rcases ha with rfl | ha
          · exact ⟨by omega, hmem⟩
          · exact ⟨by omega, ha.2⟩
      rw [hfilter, Finset.card_insert_of_notMem]
      · omega
      · simp
  exact Nat.le_antisymm hle hge

/-- 枚举严格递增。 -/
lemma nthMem_strictMono (A : Set ℕ) (hA : A.Infinite) : StrictMono (nthMem A hA) := by
  intro j k hjk
  have hj := nthMem_count A hA j
  have hk := nthMem_count A hA k
  by_contra hnot
  have hle : nthMem A hA k ≤ nthMem A hA j := by omega
  have hsub : (Finset.range (nthMem A hA k + 1)).filter (fun a => a ∈ A) ⊆
      (Finset.range (nthMem A hA j + 1)).filter (fun a => a ∈ A) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
    exact ⟨by omega, ha.2⟩
  have hcardle := Finset.card_le_card hsub
  rw [hj, hk] at hcardle
  omega

/-- 核心：第 k 个元素的平方增长下界。 -/
theorem nthMem_lower (A : Set ℕ) (hA : A.Infinite) (M : ℕ)
    (hM : ∀ n, repCount A n ≤ M) (k : ℕ) :
    (k + 1) ^ 2 ≤ 2 * M * (2 * nthMem A hA k + 1) := by
  have hc := nthMem_count A hA k
  have hs := bounded_sparsity A M hM (nthMem A hA k)
  simpa [hc] using hs

/-- 无减法的乘法形式：(k+1)² ≤ 4M·aₖ + 2M。 -/
theorem nthMem_lower_mul (A : Set ℕ) (hA : A.Infinite) (M : ℕ)
    (hM : ∀ n, repCount A n ≤ M) (k : ℕ) :
    (k + 1) ^ 2 ≤ 4 * M * nthMem A hA k + 2 * M := by
  have h := nthMem_lower A hA M hM k
  have hrewrite : 2 * M * (2 * nthMem A hA k + 1) = 4 * M * nthMem A hA k + 2 * M := by ring
  rwa [hrewrite] at h

/-- 除法形式：aₖ ≥ ((k+1)² − 2M)/(4M)。 -/
theorem nthMem_lower_div (A : Set ℕ) (hA : A.Infinite) (M : ℕ)
    (hM : ∀ n, repCount A n ≤ M) (hMpos : 0 < M) (k : ℕ) :
    ((k + 1) ^ 2 - 2 * M) / (4 * M) ≤ nthMem A hA k := by
  have h := nthMem_lower_mul A hA M hM k
  have h4pos : 0 < 4 * M := by omega
  rw [Nat.div_le_iff_le_mul h4pos]
  rw [Nat.mul_comm (nthMem A hA k) (4 * M)]
  omega

end ErdosTuran
