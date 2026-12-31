import ErdosTuran.Syndetic
import ErdosTuran.ETS1941
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ENat.Basic

noncomputable section
open Classical

/-!
# 最终周期集的结构刻画：最终周期集不可能有界表示（除非有限）

第 21 轮 `Periodicity.lean` 证明的是**表示函数** repCountOrdered 不可能最终周期。
本轮刻画**集合本身**最终周期的情形：设 A ⊆ ℕ₀，若存在 N、T>0 使
对一切 n ≥ N 有 (n ∈ A ↔ n+T ∈ A)，则称 A 最终周期 T。

核心结论（二分）：A 最终周期 T>0 ⟹
  - 要么 A 有限（周期尾部全空）；
  - 要么 A 包含一个尾部算术级数 r + kT（k≥0），从而 A 是 syndetic（间隙 ≤ r+T），
    由第 25 轮 syndetic_not_bounded 得 A 表示无界。

因此：最终周期集 + 无限 ⟹ 表示无界；特别地，最终周期的渐近基表示无界。

## 证明结构

1. 尾部周期块 [N, N+T) 有 A 元素 或 尾部全空：
   若尾部有元素但周期块空，取最小 n≥N 在 A 中，则 n≥N+T，由周期性 n-T∈A 且 n-T≥N，
   与最小性矛盾（强归纳）。
2. 尾部周期块有元素 r∈A ⟹ 由周期性 r+kT∈A 对所有 k，故算术级数 ⊆ A，
   它是 syndetic，由 syndetic_mono 得 A syndetic。
3. 结合 syndetic_not_bounded。

## 逻辑地位

这是周期性与 syndetic 稀疏性的初等结合，独立形式化，非新数学，
与第 21 轮"表示函数不周期"互补，不证明/证伪 Erdős–Turán 猜想。
-/

namespace ErdosTuran

/-- 集合 A 最终周期 T：∃N, ∀n≥N, (n∈A ↔ n+T∈A)。 -/
def EventuallyPeriodicSet (A : Set ℕ) (T : ℕ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, (n ∈ A ↔ n + T ∈ A)

/-- 尾部周期块 [N,N+T) 非空 ⟺ 尾部非全空。T>0。 -/
lemma eventuallyPeriodicSet_tail_nonempty_or_empty (A : Set ℕ) {N T : ℕ} (hT : 0 < T)
    (hper : ∀ n ≥ N, (n ∈ A ↔ n + T ∈ A)) :
    (∃ r, N ≤ r ∧ r < N + T ∧ r ∈ A) ∨ (∀ n ≥ N, n ∉ A) := by
  by_cases hex : ∃ r, N ≤ r ∧ r < N + T ∧ r ∈ A
  · exact Or.inl hex
  · right
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro hnN hnA
        by_cases hnlt : n < N + T
        · exact hex ⟨n, hnN, hnlt, hnA⟩
        · have hnT_ge : N ≤ n - T := by omega
          have hnT_lt : n - T < n := by omega
          have hper_n := hper (n - T) hnT_ge
          have hnT_eq : (n - T) + T = n := by omega
          rw [hnT_eq] at hper_n
          have hnT_A : n - T ∈ A := hper_n.mpr hnA
          exact ih (n - T) hnT_lt hnT_ge hnT_A

/-- 若尾部周期块有元素 r∈A，则 A 是 syndetic（间隙 N+T）。 -/
lemma eventuallyPeriodicSet_syndetic_of_tail (A : Set ℕ) {N T : ℕ} (hT : 0 < T)
    (hper : ∀ n ≥ N, (n ∈ A ↔ n + T ∈ A))
    (htail : ∃ r, N ≤ r ∧ r < N + T ∧ r ∈ A) :
    IsSyndeticWith (N + T) A := by
  rcases htail with ⟨r, hrN, hrlt, hrA⟩
  have harp : ∀ k : ℕ, r + k * T ∈ A := by
    intro k
    induction k with
    | zero => simpa using hrA
    | succ k ih =>
        have hkN : N ≤ r + k * T := by omega
        have hper_k := hper (r + k * T) hkN
        have hstep : r + (k + 1) * T = r + k * T + T := by ring
        rw [hstep]
        exact hper_k.mp ih
  intro n
  by_cases hnle : n ≤ r
  · refine ⟨r, hrA, hnle, ?_⟩
    omega
  · have hrn : r < n := by omega
    have hex : ∃ k : ℕ, n ≤ r + k * T := by
      refine ⟨n, ?_⟩
      have hnT : n ≤ n * T := Nat.le_mul_of_pos_right n hT
      omega
    let k := Nat.find hex
    have hk_spec : n ≤ r + k * T := Nat.find_spec hex
    have hk_min : ∀ j : ℕ, n ≤ r + j * T → k ≤ j := fun j hj => Nat.find_min' hex hj
    have hkpos : 0 < k := by
      by_contra h
      have hk0 : k = 0 := by omega
      have hnr : n ≤ r := by
        rw [hk0] at hk_spec
        simpa using hk_spec
      omega
    have hkprev : ¬ n ≤ r + (k - 1) * T := by
      intro hp
      have hkle : k ≤ k - 1 := hk_min (k - 1) hp
      omega
    have hkprevlt : r + (k - 1) * T < n := by omega
    have hkdecomp : k = (k - 1) + 1 := by omega
    have haleT : r + k * T ≤ n + T := by
      rw [hkdecomp]
      have hstep : r + ((k - 1) + 1) * T = r + (k - 1) * T + T := by ring
      rw [hstep]
      omega
    refine ⟨r + k * T, harp k, hk_spec, ?_⟩
    omega

/-- 最终周期 T>0 的集合：要么有限，要么 syndetic。 -/
lemma eventuallyPeriodicSet_finite_or_syndetic (A : Set ℕ) {T : ℕ} (hT : 0 < T)
    (hper : EventuallyPeriodicSet A T) : A.Finite ∨ ∃ g : ℕ, IsSyndeticWith g A := by
  rcases hper with ⟨N, hperN⟩
  rcases eventuallyPeriodicSet_tail_nonempty_or_empty A hT hperN with htail | hempty
  · right
    exact ⟨N + T, eventuallyPeriodicSet_syndetic_of_tail A hT hperN htail⟩
  · left
    have hsub : A ⊆ Set.Iio N := by
      intro x hxA
      simp only [Set.mem_Iio]
      by_contra hxN
      have hxN' : N ≤ x := by omega
      exact hempty x hxN' hxA
    exact (Set.finite_Iio N).subset hsub

/-- 最终周期 T>0 的无限集不可能有界表示。 -/
lemma eventuallyPeriodicSet_not_bounded_of_infinite (A : Set ℕ) {T : ℕ} (hT : 0 < T)
    (hper : EventuallyPeriodicSet A T) (hinf : A.Infinite) : ¬ IsBounded A := by
  rcases eventuallyPeriodicSet_finite_or_syndetic A hT hper with hfin | ⟨g, hs⟩
  · exact (hinf hfin).elim
  · exact syndetic_not_bounded g A hs

/-- 最终周期 T>0 的渐近基不可能有界表示（渐近基必无限）。 -/
lemma eventuallyPeriodicSet_not_bounded_of_asymptoticBasis (A : Set ℕ) {T : ℕ} (hT : 0 < T)
    (hper : EventuallyPeriodicSet A T) (hA : IsAsymptoticBasis A) : ¬ IsBounded A := by
  have hinf : A.Infinite := by
    intro hfin
    have hBdd : BddAbove A := hfin.bddAbove
    rcases hBdd with ⟨B, hB⟩
    rcases exists_large_mem_of_isAsymptoticBasis A hA (B + 1) with ⟨a, haA, hage⟩
    have haB : a ≤ B := hB haA
    omega
  exact eventuallyPeriodicSet_not_bounded_of_infinite A hT hper hinf

/-- 最终周期 T>0 的基不可能有界表示。 -/
lemma eventuallyPeriodicSet_not_bounded_of_basis (A : Set ℕ) {T : ℕ} (hT : 0 < T)
    (hper : EventuallyPeriodicSet A T) (hA : IsBasis A) : ¬ IsBounded A := by
  have hinf : A.Infinite := by
    intro hfin
    have hBdd : BddAbove A := hfin.bddAbove
    rcases hBdd with ⟨B, hB⟩
    rcases exists_large_mem_of_isBasis A hA (B + 1) with ⟨a, haA, hage⟩
    have haB : a ≤ B := hB haA
    omega
  exact eventuallyPeriodicSet_not_bounded_of_infinite A hT hper hinf

end ErdosTuran