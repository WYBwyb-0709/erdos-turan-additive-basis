import Mathlib
import ErdosTuran.MixRadix

noncomputable section
open Classical

/-!
# Erdős–Turán 稀疏性引理：有界表示集必为 O(√N) 稀疏

设 A ⊆ ℕ₀ 的无序表示函数 r_A 处处有界：∃M, ∀n, r_A(n) ≤ M。
本文件证明对任意 N，截断集 A_N = A ∩ [0,N] 满足

  |A_N|² ≤ 2·M·(2N+1),

即 |A_N| ≤ √(2M(2N+1)) = O(√N)。由此推出**正（下）密度集表示函数无界**：
若存在 c>0 使最终 c·N ≤ |A∩[0,N]|，则 ¬IsBounded A。

## 证明结构（纯有限组合，零外部输入）

1. 求和恒等式：若 F 的元素都 ≤ N，则 ∑_{n=0}^{2N} repPairs F n = |F|²。
   因为每个有序对 (a,b)∈F×F 的和 a+b ≤ 2N，且 fiberwise 求和覆盖整个乘积集。
2. 单调性：F ⊆ A ⇒ repCountOrdered F n ≤ repCountOrdered A n。
3. 桥接：repCountOrdered A n ≤ 2·repCount A n。
4. 合并：|F|² = ∑ repPairs F n ≤ ∑ 2M = (2N+1)·2M。
5. 密度推论：若 c·N ≤ |F_N| 最终成立，与 |F_N|² ≤ 4MN+2M 在 N 大时矛盾。

## 逻辑地位

这是 Erdős–Turán 的经典初等观察（也见 Halberstam–Roth、Nathanson 教材），
本文件是独立形式化，非新数学，不证明/证伪 Erdős–Turán 猜想。
注意它不假设 A 是基——稀疏性对任意有界表示集成立。
-/

namespace ErdosTuran

/-- 有序表示计数关于底集合包含单调：A ⊆ B ⇒ R_A(n) ≤ R_B(n)。 -/
lemma repCountOrdered_mono_subset {A B : Set ℕ} (hAB : A ⊆ B) (n : ℕ) :
    repCountOrdered A n ≤ repCountOrdered B n := by
  unfold repCountOrdered
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_filter] at ha ⊢
  exact ⟨ha.1, ⟨hAB ha.2.1, hAB ha.2.2⟩⟩

/-- 求和恒等式：若 F 的每个元素 ≤ N，则 ∑_{n∈range(2N+1)} repPairs F n = F.card²。
    由 card_eq_sum_card_fiberwise 对 f(p)=p.1+p.2、t=range(2N+1) 得到。 -/
lemma sum_repPairs_eq_card_sq {F : Finset ℕ} {N : ℕ} (hF : ∀ a ∈ F, a ≤ N) :
    (∑ n ∈ Finset.range (2 * N + 1), repPairs F n) = F.card ^ 2 := by
  have hsum : (F.product F).card =
      ∑ n ∈ Finset.range (2 * N + 1), repPairs F n := by
    rw [Finset.card_eq_sum_card_fiberwise
      (s := F.product F) (t := Finset.range (2 * N + 1))
      (f := fun p : ℕ × ℕ => p.1 + p.2)]
    · apply Finset.sum_congr rfl
      intro n hn
      simp [repPairs, repPairsSet]
    · intro p hp
      have hp' : p.1 ∈ F ∧ p.2 ∈ F := by simpa using hp
      have h1 : p.1 ≤ N := hF p.1 hp'.1
      have h2 : p.2 ≤ N := hF p.2 hp'.2
      have hlt : p.1 + p.2 < 2 * N + 1 := by omega
      simpa [Finset.mem_range] using hlt
  rw [← hsum]
  simp [pow_two]

/-- **核心稀疏性定理**：若 ∀n, repCount A n ≤ M，则对任意 N，
    ((range(N+1)).filter (·∈A)).card² ≤ 2·M·(2N+1)。 -/
theorem bounded_sparsity (A : Set ℕ) (M : ℕ) (hM : ∀ n, repCount A n ≤ M) (N : ℕ) :
    ((Finset.range (N + 1)).filter (fun a => a ∈ A)).card ^ 2 ≤ 2 * M * (2 * N + 1) := by
  let F : Finset ℕ := (Finset.range (N + 1)).filter (fun a => a ∈ A)
  have hF : ∀ a ∈ F, a ≤ N := by
    intro a ha
    simp [F] at ha
    omega
  have hsub : (↑F : Set ℕ) ⊆ A := by
    intro a ha
    simp [F] at ha
    exact ha.2
  have hterm : ∀ n ∈ Finset.range (2 * N + 1), repPairs F n ≤ 2 * M := by
    intro n hn
    calc
      repPairs F n = repCountOrdered (↑F : Set ℕ) n := (repCountOrdered_eq_repPairs F n).symm
      _ ≤ repCountOrdered A n := repCountOrdered_mono_subset hsub n
      _ ≤ 2 * repCount A n := repCountOrdered_le_two_mul_repCount A n
      _ ≤ 2 * M := Nat.mul_le_mul_left 2 (hM n)
  calc
    F.card ^ 2 = ∑ n ∈ Finset.range (2 * N + 1), repPairs F n := (sum_repPairs_eq_card_sq hF).symm
    _ ≤ ∑ n ∈ Finset.range (2 * N + 1), 2 * M := Finset.sum_le_sum hterm
    _ = (2 * N + 1) * (2 * M) := by simp
    _ = 2 * M * (2 * N + 1) := by ring

/-! #### 推论：正（下）密度集表示函数无界 -/

/-- 正下密度：存在实数 c>0（用整数 c≥1 放大）使最终 c·N ≤ |A∩[0,N]|。 -/
def HasPosLowerDensity (A : Set ℕ) : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    c * N ≤ ((Finset.range (N + 1)).filter (fun a => a ∈ A)).card

/-- 正下密度的集合表示函数无界：HasPosLowerDensity A ⇒ ¬ IsBounded A。 -/
theorem posLowerDensity_not_bounded (A : Set ℕ) (hd : HasPosLowerDensity A) : ¬ IsBounded A := by
  rcases hd with ⟨c, hc, N₀, hN⟩
  intro hB
  rcases hB with ⟨M, hM⟩
  let N := max N₀ (max 1 (6 * M + 1))
  have hNge : N ≥ N₀ := le_max_left _ _
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hN6 : 6 * M < N := by
    have : 6 * M + 1 ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
    omega
  let F : Finset ℕ := (Finset.range (N + 1)).filter (fun a => a ∈ A)
  have hcN_le : c * N ≤ F.card := hN N hNge
  have hsparse := bounded_sparsity A M hM N
  change F.card ^ 2 ≤ 2 * M * (2 * N + 1) at hsparse
  have hc1 : 1 ≤ c := Nat.succ_le_of_lt hc
  have hc2 : 1 ≤ c * c := Nat.mul_le_mul hc1 hc1
  have hsq : (c * N) ^ 2 ≤ F.card ^ 2 := by
    exact pow_le_pow_left₀ (by positivity) hcN_le 2
  have hchain : (c * N) ^ 2 ≤ 2 * M * (2 * N + 1) := hsq.trans hsparse
  have hbig : 6 * M * N < (c * N) ^ 2 := by
    have hNN : 6 * M * N < N * N := by
      nlinarith
    have hcNN : N * N ≤ (c * N) ^ 2 := by
      nlinarith
    exact lt_of_lt_of_le hNN hcNN
  have hsmall : 2 * M * (2 * N + 1) ≤ 6 * M * N := by
    nlinarith
  nlinarith

end ErdosTuran
