import Mathlib
import ErdosTuran.Sparsity

noncomputable section
open Classical
set_option linter.unusedVariables false

/-!
# 渐近基计数下界 Ω(√N)：有界表示渐近基的 Θ(√N) 完整刻画

第 17 轮 `Sparsity.lean` 证明了**上界**：若 r_A 有界（≤M），则
`|A∩[0,N]|² ≤ 2M(2N+1)`，即 `|A∩[0,N]| = O(√N)`。

本文件补上**匹配的下界**：若 A 是渐近基（阈值 N₀），则对每个 N ≥ N₀，

    N - N₀ + 1 ≤ |A ∩ [0,N]|²,

即 `|A∩[0,N]| = Ω(√(N-N₀))`。两者合起来给出：

> 有界表示的渐近基，其计数函数恰好 Θ(√N)。

## 证明结构（纯有限组合，零外部输入）

1. 从 `1 ≤ repCount A n` 提取无序对 a∈A, b∈A, a≤b, a+b=n（`exists_rep_pair`）；
2. 用 Classical.choose 固定一个 witness（`repPairWitness`）；
3. 索引集 S = range(N-N₀+1)，映射 i ↦ N₀+i ∈ [N₀, N]；把每个 i 映到 witness 对；
4. 该映射单射（a+b = N₀+i 决定 i），且像落在 F×F（F=A∩[0,N]，因 a,b≤n≤N）；
5. `card_le_card_of_injOn` 给 N-N₀+1 ≤ |F×F| = |F|²。

## 逻辑地位（诚实标注）

这是 Erdős–Turán 经典初等计数的独立形式化，非新数学。它刻画的是"有界表示渐近基
必须 Θ(√N) 稀疏"，与 2026 年 thin-basis 构造（O(√N) 但表示数 O(log n/log log n)
无界）互补：本下界对**任意**渐近基成立，不假设表示有界。
它**不证明、不证伪** Erdős–Turán 猜想（sup r=∞）——稀疏基仍可有任意大的表示数，
本刻画不触及这一点。主定理仍是唯一 sorry，零 axiom。
-/

namespace ErdosTuran

/-- 从 repCount ≥ 1 提取一个无序表示对：p.1∈A, p.2∈A, p.1≤p.2, p.1+p.2=n。 -/
lemma exists_rep_pair {A : Set ℕ} {n : ℕ} (h : 1 ≤ repCount A n) :
    ∃ p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2 ∧ p.1 + p.2 = n := by
  unfold repCount at h
  have hpos : 0 < ((Finset.range (n + 1)).filter
      (fun a => a ∈ A ∧ n - a ∈ A ∧ a ≤ n - a)).card := by omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_range] at ha
  rcases ha with ⟨ha_lt, haA, hnaA, hale⟩
  refine ⟨(a, n - a), haA, hnaA, hale, ?_⟩
  exact Nat.add_sub_of_le (Nat.lt_succ_iff.mp ha_lt)

/-- Classical.choose 固定的无序表示对。 -/
noncomputable def repPairWitness (A : Set ℕ) (n : ℕ) (h : 1 ≤ repCount A n) : ℕ × ℕ :=
  Classical.choose (exists_rep_pair h)

/-- witness 对的刻画。 -/
lemma repPairWitness_spec {A : Set ℕ} {n : ℕ} (h : 1 ≤ repCount A n) :
    (repPairWitness A n h).1 ∈ A ∧ (repPairWitness A n h).2 ∈ A ∧
    (repPairWitness A n h).1 ≤ (repPairWitness A n h).2 ∧
    (repPairWitness A n h).1 + (repPairWitness A n h).2 = n :=
  Classical.choose_spec (exists_rep_pair h)

/-- **渐近基计数下界**：若 A 从 N₀ 起覆盖，则 ∀N≥N₀,
    N - N₀ + 1 ≤ |A ∩ [0,N]|²。 -/
lemma asymptoticBasis_card_lower {A : Set ℕ} {N₀ : ℕ}
    (hA : ∀ n ≥ N₀, 1 ≤ repCount A n) (N : ℕ) (hN : N₀ ≤ N) :
    N - N₀ + 1 ≤ ((Finset.range (N + 1)).filter (fun a => a ∈ A)).card ^ 2 := by
  let F : Finset ℕ := (Finset.range (N + 1)).filter (fun a => a ∈ A)
  let S : Finset ℕ := Finset.range (N - N₀ + 1)
  let f : ℕ → ℕ × ℕ := fun i => repPairWitness A (N₀ + i) (hA (N₀ + i) (by omega))
  have hmap : Set.MapsTo f (↑S : Set ℕ) (↑(F.product F) : Set (ℕ × ℕ)) := by
    intro i hi
    simp only [S, Finset.mem_coe, Finset.mem_range] at hi
    dsimp [f]
    have hwi := repPairWitness_spec (hA (N₀ + i) (by omega))
    rcases hwi with ⟨haA, hbA, hale, hsum⟩
    have hidx : N₀ + i ≤ N := by omega
    simp only [Finset.mem_coe, Finset.mem_product]
    constructor
    · simp only [F, Finset.mem_filter, Finset.mem_range]
      constructor
      · omega
      · exact haA
    · simp only [F, Finset.mem_filter, Finset.mem_range]
      constructor
      · omega
      · exact hbA
  have hinj : Set.InjOn f (↑S : Set ℕ) := by
    intro i₁ hi₁ i₂ hi₂ heq
    simp only [S, Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
    dsimp [f] at heq
    have hw₁ := repPairWitness_spec (hA (N₀ + i₁) (by omega))
    have hw₂ := repPairWitness_spec (hA (N₀ + i₂) (by omega))
    have hsum_eq := congrArg (fun p : ℕ × ℕ => p.1 + p.2) heq
    rw [hw₁.2.2.2] at hsum_eq
    rw [hw₂.2.2.2] at hsum_eq
    omega
  have hcard : S.card ≤ (F.product F).card :=
    Finset.card_le_card_of_injOn f hmap hinj
  simpa [S, F, Finset.card_product, pow_two] using hcard

/-- IsAsymptoticBasis 谓词版：渐近基存在阈值 N₀ 给出下界族。 -/
lemma asymptoticBasis_card_lower_of {A : Set ℕ} (hA : IsAsymptoticBasis A) :
    ∃ N₀, ∀ N ≥ N₀,
      N - N₀ + 1 ≤ ((Finset.range (N + 1)).filter (fun a => a ∈ A)).card ^ 2 := by
  rcases hA with ⟨N₀, hN₀⟩
  exact ⟨N₀, fun N hN => asymptoticBasis_card_lower hN₀ N hN⟩

/-- 完整基特例（阈值 0）：N+1 ≤ |A∩[0,N]|²。 -/
lemma basis_card_lower {A : Set ℕ} (hA : IsBasis A) (N : ℕ) :
    N + 1 ≤ ((Finset.range (N + 1)).filter (fun a => a ∈ A)).card ^ 2 := by
  simpa using (asymptoticBasis_card_lower (N₀ := 0) (fun n _ => hA n) N (by omega))

/-- **Θ(√N) 完整刻画**：A 渐近基（阈值 N₀）且 r_A ≤ M，则对每个 N≥N₀，
    下界 N-N₀+1 ≤ |F|² 与上界 |F|² ≤ 2M(2N+1) 同时成立。 -/
lemma bounded_asymptoticBasis_card_bounds {A : Set ℕ} {N₀ M : ℕ}
    (hA : ∀ n ≥ N₀, 1 ≤ repCount A n) (hM : ∀ n, repCount A n ≤ M)
    (N : ℕ) (hN : N₀ ≤ N) :
    N - N₀ + 1 ≤ ((Finset.range (N + 1)).filter (fun a => a ∈ A)).card ^ 2 ∧
    ((Finset.range (N + 1)).filter (fun a => a ∈ A)).card ^ 2 ≤ 2 * M * (2 * N + 1) :=
  ⟨asymptoticBasis_card_lower hA N hN, bounded_sparsity A M hM N⟩

end ErdosTuran
