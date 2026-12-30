import Mathlib.Data.Nat.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Linarith
import ErdosTuran.AdditiveBasis
import ErdosTuran.Sparsity

set_option maxHeartbeats 400000

/-!
# 矩/能量方法的精确常数障碍（第三十一轮）

`DIRECTION.md` §二.3 的形式化：设 `F ⊆ [0,N]` 覆盖 `[0,N]` 且有序表示数 `R_F(n) ≤ K`
（对所有 `n`）。把覆盖下界 `N+1 ≤ ∑_{n≤N} R_F(n)` 与求和恒等式
`∑_{n≤2N} R_F(n) = |F|²`、上界 `R_F(n) ≤ K` 联立，只得到

  `N + 1 ≤ K · (2N + 1)`，

它对任意 `K ≥ 1` 恒成立。因此一阶矩、二阶矩、加性能量等纯计数方法
**不可能**排除任何固定的 `K ≥ 1`（即任何固定的 `M ≥ 1`），这定量解释了
为何「有界表示集必稀疏」的诸定理无法推出 Erdős–Turán 猜想。

零 sorry / 零自定义公理。
-/

namespace ErdosTuran

/-- **矩方法常数障碍定理**：覆盖 + 有界表示的有限前缀必满足 `N+1 ≤ K(2N+1)`。 -/
theorem moment_obstruction {N K : ℕ} {F : Finset ℕ}
    (hF : ∀ a ∈ F, a ≤ N)
    (hcov : ∀ n ≤ N, 1 ≤ repCountOrdered (F : Set ℕ) n)
    (hbd : ∀ n, repCountOrdered (F : Set ℕ) n ≤ K) :
    N + 1 ≤ K * (2 * N + 1) := by
  have hsubset : Finset.range (N + 1) ⊆ Finset.range (2 * N + 1) := by
    intro n hn
    simp only [Finset.mem_range] at hn ⊢
    omega
  have hcov_sum :
      N + 1 ≤ ∑ n ∈ Finset.range (N + 1), repCountOrdered (F : Set ℕ) n := by
    calc
      N + 1 = ∑ n ∈ Finset.range (N + 1), 1 := by simp
      _ ≤ ∑ n ∈ Finset.range (N + 1), repCountOrdered (F : Set ℕ) n := by
        apply Finset.sum_le_sum
        intro n hn
        have hn_le : n ≤ N := by
          simp only [Finset.mem_range] at hn
          omega
        exact hcov n hn_le
  have hsum_mono :
      (∑ n ∈ Finset.range (N + 1), repCountOrdered (F : Set ℕ) n) ≤
      (∑ n ∈ Finset.range (2 * N + 1), repCountOrdered (F : Set ℕ) n) := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (by intro x hx1 hx2; exact Nat.zero_le _)
  have hsum_eq :
      (∑ n ∈ Finset.range (2 * N + 1), repCountOrdered (F : Set ℕ) n) = F.card ^ 2 := by
    simpa [repCountOrdered_eq_repPairs] using (sum_repPairs_eq_card_sq hF)
  have hbd_sum :
      (∑ n ∈ Finset.range (2 * N + 1), repCountOrdered (F : Set ℕ) n) ≤
      K * (2 * N + 1) := by
    calc
      (∑ n ∈ Finset.range (2 * N + 1), repCountOrdered (F : Set ℕ) n)
          ≤ ∑ n ∈ Finset.range (2 * N + 1), K := by
            apply Finset.sum_le_sum
            intro n hn
            exact hbd n
      _ = K * (2 * N + 1) := by simp [Nat.mul_comm]
  omega

/-- 该不等式对任意 `K ≥ 1` 自动成立，故矩障碍是空洞的（无矛盾）。 -/
lemma moment_obstruction_vacuous (K N : ℕ) (hK : 1 ≤ K) :
    N + 1 ≤ K * (2 * N + 1) := by
  calc
    N + 1 ≤ 1 * (2 * N + 1) := by omega
    _ ≤ K * (2 * N + 1) := Nat.mul_le_mul_right (2 * N + 1) hK

end ErdosTuran
