import Mathlib
import ErdosTuran.AdditiveBasis
import ErdosTuran.OddLevels

noncomputable section
open Classical
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

/-!
# Erdős–Turán 1941 原始定理（Dirac 的初等奇偶证明）

1941 年 Erdős 与 Turán 用复分析证明：渐近二阶基的有序表示数 R_A(n) 不可能
从某项起恒定。Dirac 随后给出纯初等的奇偶论证（见 Grekos et al. 2003 引言、
erdosproblems #28）：

> R_A(n) 为奇数 ⟺ n = 2a 且 a ∈ A；否则 R_A(n) 为偶数。

于是任意渐近基 A 中元素无界，给出任意大的偶点 2a 使 R(2a) 为奇；
而任意大的奇点 2k+1 使 R 为偶。两者同时"最终恒定于 c"迫使 c 既奇又偶，矛盾。

## 这是猜想史上第一个被证明的结果

- 它只排除"最终恒定"这一种有界行为，**不等于**猜想要求的 sup R = ∞
  （有界但非常数的 R 仍未被排除），故**不证明/证伪** Erdős–Turán 猜想；
- 但它比本仓库已有的"稀疏性""奇层零密度"更强地触及表示函数本身的取值结构，
  是主定理对象（渐近基 + 有序表示数）上的第一条"值分布"定理。

## 依赖

全部由已有内核真证推出：`ordered_add_diag_eq_two_mul`（R + diag = 2r）、
`diagCount_eq_one_iff`（diag=1 ⟺ n=2k∧k∈A）、`repCountOrdered_odd_even`（奇点 R 偶），
加上新的无界性引理。零 sorry、零 axiom。
-/

namespace ErdosTuran

/-- **渐近基无界**：∀ M, ∃ a ∈ A, M ≤ a。
    取 n = N + 2M + 2（N 为基阈值），由覆盖得无序表示 a ≤ n-a、a,n-a∈A，
    较大者 n-a ≥ n/2 > M。 -/
lemma exists_large_mem_of_isAsymptoticBasis (A : Set ℕ) (hA : IsAsymptoticBasis A) :
    ∀ M, ∃ a ∈ A, M ≤ a := by
  rcases hA with ⟨N, hN⟩
  intro M
  let n := N + 2 * M + 2
  have hn_ge_N : n ≥ N := by dsimp [n]; omega
  have hrep : 1 ≤ repCount A n := hN n hn_ge_N
  unfold repCount at hrep
  have hpos : 0 < ((Finset.range (n + 1)).filter
      (fun a => a ∈ A ∧ n - a ∈ A ∧ a ≤ n - a)).card := by omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_range] at ha
  rcases ha with ⟨ha_range, haA, hnaA, hale⟩
  refine ⟨n - a, hnaA, ?_⟩
  have ha_le_n : a ≤ n := Nat.lt_succ_iff.mp ha_range
  have htwob : 2 * (n - a) ≥ n := by omega
  dsimp [n] at htwob ⊢
  omega

/-- 更强的基版本：IsBasis ⟹ 无界（阈值取 N=0）。 -/
lemma exists_large_mem_of_isBasis (A : Set ℕ) (hA : IsBasis A) :
    ∀ M, ∃ a ∈ A, M ≤ a := by
  apply exists_large_mem_of_isAsymptoticBasis A
  exact ⟨0, by intro n hn; exact hA n⟩

/-- **对角点奇性**：k ∈ A ⟹ R_A(2k) 为奇数（Dirac 论证的核心半边）。
    由 diag(2k)=1 与 R + diag = 2r 得 R = 2r - 1，且 r ≥ 1（由方程本身推出）。 -/
lemma repCountOrdered_diag_odd (A : Set ℕ) (k : ℕ) (hkA : k ∈ A) :
    Odd (repCountOrdered A (2 * k)) := by
  have hdiag : diagCount A (2 * k) = 1 :=
    (diagCount_eq_one_iff A (2 * k)).mpr ⟨k, rfl, hkA⟩
  have hmain := ordered_add_diag_eq_two_mul A (2 * k)
  rw [hdiag] at hmain
  refine ⟨repCount A (2 * k) - 1, ?_⟩
  omega

/-- **奇点偶性**（复用第 3 节）：任意 k，R_A(2k+1) 为偶数。 -/
lemma repCountOrdered_at_odd_even (A : Set ℕ) (k : ℕ) :
    Even (repCountOrdered A (2 * k + 1)) := by
  rw [repCountOrdered_odd_even]
  refine ⟨repCount A (2 * k + 1), ?_⟩
  omega

/-- **任意尾部同时含奇值与偶值**：对每个 N，既存在 n ≥ N 使 R(n) 奇，
    也存在 n ≥ N 使 R(n) 偶。这是"不可能最终恒定"的更强形式。 -/
theorem exists_odd_and_even_in_tail (A : Set ℕ) (hA : IsAsymptoticBasis A) (N : ℕ) :
    (∃ n ≥ N, Odd (repCountOrdered A n)) ∧
    (∃ n ≥ N, Even (repCountOrdered A n)) := by
  constructor
  · obtain ⟨k, hkA, hkN⟩ := exists_large_mem_of_isAsymptoticBasis A hA N
    refine ⟨2 * k, ?_, repCountOrdered_diag_odd A k hkA⟩
    omega
  · refine ⟨2 * N + 1, by omega, repCountOrdered_at_odd_even A N⟩

/-- **Erdős–Turán (1941) / Dirac 定理**：渐近二阶基的有序表示数不可能最终恒定。
    即不存在 N c 使 ∀ n ≥ N, R_A(n) = c。 -/
theorem not_eventually_constant_ordered (A : Set ℕ) (hA : IsAsymptoticBasis A) :
    ¬ ∃ N c, ∀ n ≥ N, repCountOrdered A n = c := by
  rintro ⟨N, c, hc⟩
  obtain ⟨hodd, heven⟩ := exists_odd_and_even_in_tail A hA N
  obtain ⟨no, hnoN, hnoR⟩ := hodd
  obtain ⟨ne, hneN, hneR⟩ := heven
  have hco : c = repCountOrdered A no := (hc no hnoN).symm
  have hce : c = repCountOrdered A ne := (hc ne hneN).symm
  have hodd_c : Odd c := by rwa [hco]
  have heven_c : Even c := by rwa [hce]
  rcases hodd_c with ⟨p, hp⟩
  rcases heven_c with ⟨q, hq⟩
  omega

/-- 基版本：IsBasis 是阈值 0 的渐近基，故同样不可能最终恒定。 -/
theorem not_eventually_constant_ordered_basis (A : Set ℕ) (hA : IsBasis A) :
    ¬ ∃ N c, ∀ n ≥ N, repCountOrdered A n = c := by
  apply not_eventually_constant_ordered A
  exact ⟨0, by intro n hn; exact hA n⟩

/-- 推论：若 R_A 最终恒定，则 A 不是渐近基（逆否命题的直接陈述）。 -/
theorem eventually_constant_ordered_not_basis (A : Set ℕ) :
    (∃ N c, ∀ n ≥ N, repCountOrdered A n = c) → ¬ IsAsymptoticBasis A := by
  intro hconst hA
  exact not_eventually_constant_ordered A hA hconst

end ErdosTuran
