import Mathlib
import ErdosTuran.AdditiveBasis
import ErdosTuran.Sparsity

noncomputable section
open Classical

/-!
# 第十九轮：奇数表示层零密度（Li–Zhang 2026, arXiv:2605.30922 的初等有限骨架）

## 背景与定位

2026 年 Huixi Li 与 Zihan Zhang（南开大学）的预印本
《An Improvement of Konstantoulas' Density Constant》把 Konstantoulas 的密度版本
Erdős–Turán 常数从 1/10 改进到 7/32。其**核心创新**（论文 Proposition 1）是：

> 若有序表示数 R(n) 最终有界，则对每个奇数 j，层 N_j = {n : R(n) = j} 的 Abel 密度为零。

论文的证明依赖 generating function / Abel 密度 / Cauchy–Schwarz / Parseval 等解析工具，
无法低成本在 Lean 中形式化。但 Proposition 1 的**组合内核**是一个纯初等事实：

> 非对角表示 n = a + b (a ≠ b) 成对出现 (a,b) 与 (b,a)；
> 故有序表示数 R(n) 的奇偶性完全由对角表示 n = 2a 决定。

用本仓库已有的精确恒等式 `R(n) + diag(n) = 2·r(n)`（`ordered_add_diag_eq_two_mul`）
与 `diag(n) ≤ 1`（`diagCount_le_one`）即可把它写成：

  R(n) 为奇数  ⟹  diag(n) = 1  ⟹  ∃ k, n = 2k ∧ k ∈ A。

## 本文件贡献（零 sorry、零 axiom、纯有限组合）

1. `diagCount_eq_one_of_repCountOrdered_odd`：R 奇 ⟹ diag = 1。
2. `diagCount_eq_one_iff`：diag(n) = 1 ⟺ ∃ k, n = 2k ∧ k ∈ A。
3. `repCountOrdered_odd_exists_diag`：奇层的对角刻画（组合内核）。
4. `oddOrderedLevels A N`：截断到 [0,2N] 的奇层（R 为奇的 n 的集合）。
5. `oddOrderedLevels_subset`：奇层 ⊆ {2k : k ∈ A ∩ [0,N]}。
6. `card_oddOrderedLevels_le`：|奇层| ≤ |A ∩ [0,N]|。
7. `oddOrderedLevels_sparsity`：与第 17 轮 `bounded_sparsity` 交叉，
   若 r_A ≤ M 则 |奇层|² ≤ 2M(2N+1)，即 |奇层| = O(√N)。
8. `orderedLevel` / `orderedLevel_odd_zero_density`：固定奇 j 的层（精确对应 Prop 1 的 N_j）
   零计数密度的定量版本：∃N₀ ∀N≥N₀, |N_j ∩ [0,2N]| ≤ c·N。
9. `odd_levels_zero_density`：所有奇层之并的零密度版本。

## 逻辑地位（诚实标注）

这是 Li–Zhang 2026 Proposition 1 的**初等有限骨架**：把其 Abel 密度结论替换为更强的
**计数密度**结论（计数密度零 ⇒ Abel 密度零），并且只用有限组合，不用解析工具。
它是文献 2026 新结果的独立形式化，不是新数学，也不证明/证伪 Erdős–Turán 猜想。
与第 17 轮稀疏性的交叉是本仓库内部两个结果的组合，同样不逼近主定理（猜想要求 sup r = ∞）。
-/

namespace ErdosTuran

/-- R(n) 为奇数 ⟹ diag(n) = 1。
    由 R + diag = 2r 与 diag ≤ 1：R 奇迫使 diag 为奇，而 diag ≤ 1 且为自然数，故 diag = 1。 -/
lemma diagCount_eq_one_of_repCountOrdered_odd (A : Set ℕ) (n : ℕ)
    (hodd : Odd (repCountOrdered A n)) : diagCount A n = 1 := by
  rcases hodd with ⟨k, hk⟩
  have hmain := ordered_add_diag_eq_two_mul A n
  have hdle := diagCount_le_one A n
  omega

/-- diag(n) = 1 ⟺ ∃ k, n = 2k ∧ k ∈ A。
    由 diag 定义（filter a∈A ∧ a=n-a）与 diag ≤ 1：card=1 给出唯一元素 a，
    由 a = n - a 且 a ≤ n 得 2a = n。 -/
lemma diagCount_eq_one_iff (A : Set ℕ) (n : ℕ) :
    diagCount A n = 1 ↔ ∃ k, n = 2 * k ∧ k ∈ A := by
  let D := (Finset.range (n + 1)).filter (fun a => a ∈ A ∧ a = n - a)
  have hDle : D.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp only [D, Finset.mem_filter] at ha hb
    have ha_le : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha.1)
    have hb_le : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb.1)
    omega
  constructor
  · intro h
    have hDcard : D.card = 1 := by
      unfold diagCount at h
      change D.card = 1 at h
      exact h
    have hpos : 0 < D.card := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    simp only [D, Finset.mem_filter] at ha
    have ha_le : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha.1)
    have haeq : a = n - a := ha.2.2
    have h2a : 2 * a = n := by omega
    exact ⟨a, h2a.symm, ha.2.1⟩
  · rintro ⟨k, hkn, hkA⟩
    have hkD : k ∈ D := by
      simp only [D, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, hkA, ?_⟩
      · omega
      · omega
    have hpos : 0 < D.card := Finset.card_pos.mpr ⟨k, hkD⟩
    have hDcard : D.card = 1 := by omega
    unfold diagCount
    change D.card = 1
    exact hDcard

/-- 奇层的对角刻画（Li–Zhang Prop 1 的组合内核）：
    R(n) 为奇数 ⟹ ∃ k, n = 2k ∧ k ∈ A。 -/
lemma repCountOrdered_odd_exists_diag (A : Set ℕ) (n : ℕ)
    (hodd : Odd (repCountOrdered A n)) : ∃ k, n = 2 * k ∧ k ∈ A := by
  exact (diagCount_eq_one_iff A n).mp (diagCount_eq_one_of_repCountOrdered_odd A n hodd)

/-- 截断到 [0,2N] 的奇有序表示层：{n ≤ 2N : R_A(n) 为奇数}。 -/
def oddOrderedLevels (A : Set ℕ) (N : ℕ) : Finset ℕ :=
  (Finset.range (2 * N + 1)).filter (fun n => Odd (repCountOrdered A n))

/-- 奇层 ⊆ {2k : k ∈ A ∩ [0,N]}。
    若 n ≤ 2N 且 R(n) 奇，则 n = 2k、k∈A，且 k ≤ N。 -/
lemma oddOrderedLevels_subset (A : Set ℕ) (N : ℕ) :
    oddOrderedLevels A N ⊆
      ((Finset.range (N + 1)).filter (fun a => a ∈ A)).image (fun k => 2 * k) := by
  intro n hn
  simp only [oddOrderedLevels, Finset.mem_filter] at hn
  have hodd : Odd (repCountOrdered A n) := hn.2
  obtain ⟨k, hnk, hkA⟩ := repCountOrdered_odd_exists_diag A n hodd
  have hnle : n ≤ 2 * N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn.1)
  have hkle : k ≤ N := by omega
  apply Finset.mem_image.mpr
  refine ⟨k, ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hkA⟩
  · omega

/-- 奇层计数 ≤ |A ∩ [0,N]|（由 image 不增 card）。 -/
lemma card_oddOrderedLevels_le (A : Set ℕ) (N : ℕ) :
    (oddOrderedLevels A N).card ≤
      ((Finset.range (N + 1)).filter (fun a => a ∈ A)).card := by
  have hcard := Finset.card_le_card (oddOrderedLevels_subset A N)
  calc
    (oddOrderedLevels A N).card ≤
        (((Finset.range (N + 1)).filter (fun a => a ∈ A)).image (fun k => 2 * k)).card := hcard
    _ ≤ ((Finset.range (N + 1)).filter (fun a => a ∈ A)).card := Finset.card_image_le

/-- 奇层稀疏性（与第 17 轮交叉）：若 r_A ≤ M，则 |奇层|² ≤ 2M(2N+1)。
    即奇层计数 = O(√N)，在 [0,2N] 中密度 → 0。 -/
lemma oddOrderedLevels_sparsity (A : Set ℕ) (M : ℕ)
    (hM : ∀ n, repCount A n ≤ M) (N : ℕ) :
    (oddOrderedLevels A N).card ^ 2 ≤ 2 * M * (2 * N + 1) := by
  have h1 := card_oddOrderedLevels_le A N
  have h2 := bounded_sparsity A M hM N
  have hsq : (oddOrderedLevels A N).card ^ 2 ≤
      ((Finset.range (N + 1)).filter (fun a => a ∈ A)).card ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  exact hsq.trans h2

/-- 固定有序表示层 N_j = {n : R(n) = j}（截断到 [0,2N]）。 -/
def orderedLevel (A : Set ℕ) (j : ℕ) (N : ℕ) : Finset ℕ :=
  (Finset.range (2 * N + 1)).filter (fun n => repCountOrdered A n = j)

/-- 奇数层 N_j (j 奇) ⊆ 奇表示层之并。 -/
lemma orderedLevel_odd_subset (A : Set ℕ) (j N : ℕ) (hj : Odd j) :
    orderedLevel A j N ⊆ oddOrderedLevels A N := by
  intro n hn
  simp only [orderedLevel, oddOrderedLevels, Finset.mem_filter] at hn ⊢
  refine ⟨hn.1, ?_⟩
  rw [hn.2]
  exact hj

/-- 固定奇层稀疏性：|N_j ∩ [0,2N]|² ≤ 2M(2N+1)。 -/
lemma orderedLevel_odd_sparsity (A : Set ℕ) (M : ℕ)
    (hM : ∀ n, repCount A n ≤ M) (j N : ℕ) (hj : Odd j) :
    (orderedLevel A j N).card ^ 2 ≤ 2 * M * (2 * N + 1) := by
  have hsub := Finset.card_le_card (orderedLevel_odd_subset A j N hj)
  have hsp := oddOrderedLevels_sparsity A M hM N
  exact (pow_le_pow_left₀ (by positivity) hsub 2).trans hsp

/-- **定理（Li–Zhang Prop 1 的初等有限骨架）**：固定奇 j 的层零计数密度。
    对任意放大常数 c ≥ 1，存在 N₀ 使所有 N ≥ N₀ 都有 |N_j ∩ [0,2N]| ≤ c·N。 -/
theorem orderedLevel_odd_zero_density (A : Set ℕ) (M : ℕ)
    (hM : ∀ n, repCount A n ≤ M) (j : ℕ) (hj : Odd j) {c : ℕ} (hc : 1 ≤ c) :
    ∃ N₀, ∀ N ≥ N₀, (orderedLevel A j N).card ≤ c * N := by
  refine ⟨4 * M + 1, ?_⟩
  intro N hN
  have hsp := orderedLevel_odd_sparsity A M hM j N hj
  by_contra hnot
  have hgt : c * N < (orderedLevel A j N).card := Nat.lt_of_not_ge hnot
  have hcNle : N ≤ c * N := by nlinarith
  have hCgeN : N + 1 ≤ (orderedLevel A j N).card := by omega
  have hC2ge : (N + 1) ^ 2 ≤ (orderedLevel A j N).card ^ 2 :=
    pow_le_pow_left₀ (by positivity) hCgeN 2
  have hcontra : 2 * M * (2 * N + 1) < (N + 1) ^ 2 := by
    nlinarith
  nlinarith

/-- **定理**：所有奇层之并零计数密度。 -/
theorem odd_levels_zero_density (A : Set ℕ) (M : ℕ)
    (hM : ∀ n, repCount A n ≤ M) {c : ℕ} (hc : 1 ≤ c) :
    ∃ N₀, ∀ N ≥ N₀, (oddOrderedLevels A N).card ≤ c * N := by
  refine ⟨4 * M + 1, ?_⟩
  intro N hN
  have hsp := oddOrderedLevels_sparsity A M hM N
  by_contra hnot
  have hgt : c * N < (oddOrderedLevels A N).card := Nat.lt_of_not_ge hnot
  have hcNle : N ≤ c * N := by nlinarith
  have hCgeN : N + 1 ≤ (oddOrderedLevels A N).card := by omega
  have hC2ge : (N + 1) ^ 2 ≤ (oddOrderedLevels A N).card ^ 2 :=
    pow_le_pow_left₀ (by positivity) hCgeN 2
  have hcontra : 2 * M * (2 * N + 1) < (N + 1) ^ 2 := by
    nlinarith
  nlinarith

end ErdosTuran
