import Mathlib
import ErdosTuran.AdditiveBasis
import ErdosTuran.OddLevels
import ErdosTuran.Sparsity
import ErdosTuran.ETS1941

noncomputable section
open Classical
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

/-!
# 第二十一轮：渐近基的有序表示数不可能最终周期（Dirac 奇偶论证的完全推广）

第 20 轮证明 R_A 不可能"最终恒定"——这恰是周期 T=1 的特例。本轮把它推广到
**任意正周期 T**：不存在 T ≥ 1 与 N₀ 使 ∀ n ≥ N₀, R_A(n+T) = R_A(n)。

## 核心刻画（Dirac）

  R_A(n) 为奇数  ⟺  n = 2k 且 k ∈ A。

（⟸ 由 `repCountOrdered_diag_odd`；⟹ 由 `repCountOrdered_odd_exists_diag`。）

## 两种情形的证明

**T 为奇数**：取大 k∈A 使 2k ≥ N₀。则 R(2k) 奇（对角在 A），但 2k+T 是奇数，
R(2k+T) 偶；周期性迫使二者相等，矛盾。

**T = 2S 为偶数**：周期性 R(2(k+S))=R(2k) 配合 Dirac 刻画给出
  k+S ∈ A ⟺ k ∈ A（对一切大 k），即 A 从某点起以 S 为周期。
取一个大 k₀∈A，则整条等差数列 k₀, k₀+S, k₀+2S, … ⊂ A，故 A 有正的下密度 ≥ 1/S。
但周期性 ⇒ R 有界 ⇒ r 有界，第 17 轮 `bounded_sparsity` 给出 |A∩[0,N]| = O(√N)，
与正线性下密度矛盾。

## 逻辑地位（诚实标注）

严格强于第 20 轮（T=1 特例），是主定理对象（渐近基 + 有序表示数）上更强的取值结构定理。
但仍只排除"最终周期"这一族有界行为，**不等于** sup R=∞（有界非周期的 R 未被排除），
故不证明/证伪 Erdős–Turán 猜想；主定理仍是唯一 sorry，零 axiom。
-/

namespace ErdosTuran

/-- Dirac 完整刻画：R(n) 为奇数 ⟺ ∃ k, n = 2k ∧ k ∈ A。 -/
lemma repCountOrdered_odd_iff_diag (A : Set ℕ) (n : ℕ) :
    Odd (repCountOrdered A n) ↔ ∃ k, n = 2 * k ∧ k ∈ A := by
  constructor
  · exact repCountOrdered_odd_exists_diag A n
  · rintro ⟨k, hkn, hkA⟩
    subst n
    exact repCountOrdered_diag_odd A k hkA

/-- "最终恒定于 c" 的定义（对齐第 20 轮）。 -/
def EventuallyConstant (f : ℕ → ℕ) : Prop := ∃ N c, ∀ n ≥ N, f n = c

/-- "最终以 T 为周期"。 -/
def EventuallyPeriodic (f : ℕ → ℕ) (T : ℕ) : Prop := ∃ N, ∀ n ≥ N, f (n + T) = f n

/-- 周期性 + 正周期 ⟹ 最终有界：R(N+r+qT) = R(N+r)，r<T，取前 T 项最大值。 -/
lemma eventuallyPeriodic_bounded (A : Set ℕ) {T N : ℕ} (hT : 0 < T)
    (hper : ∀ n ≥ N, repCountOrdered A (n + T) = repCountOrdered A n) :
    ∃ M, ∀ n ≥ N, repCountOrdered A n ≤ M := by
  let M := (Finset.range T).sup (fun r => repCountOrdered A (N + r))
  refine ⟨M, ?_⟩
  intro n hn
  let d := n - N
  let q := d / T
  let r := d % T
  have hd : d = q * T + r := by
    dsimp [q, r]
    simpa [Nat.mul_comm] using (Nat.div_add_mod d T).symm
  have hn_eq : n = N + q * T + r := by
    dsimp [d] at hd
    omega
  have hrlt : r < T := Nat.mod_lt _ hT
  have hcycle : ∀ m : ℕ, repCountOrdered A (N + m * T + r) = repCountOrdered A (N + r) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        have hge : N + m * T + r ≥ N := by omega
        have hstep : N + (m + 1) * T + r = (N + m * T + r) + T := by ring
        calc
          repCountOrdered A (N + (m + 1) * T + r) = repCountOrdered A ((N + m * T + r) + T) := by rw [hstep]
          _ = repCountOrdered A (N + m * T + r) := hper _ hge
          _ = repCountOrdered A (N + r) := ih
  rw [hn_eq, hcycle q]
  exact Finset.le_sup (f := fun r => repCountOrdered A (N + r)) (Finset.mem_range.mpr hrlt)

/-- 辅助：R 全局有界（周期性有界 + 前 N 项有界），给出 r 全局有界。 -/
lemma eventuallyPeriodic_repCount_bounded (A : Set ℕ) {T N : ℕ} (hT : 0 < T)
    (hper : ∀ n ≥ N, repCountOrdered A (n + T) = repCountOrdered A n) :
    ∃ M, ∀ n, repCount A n ≤ M := by
  obtain ⟨M₁, hM₁⟩ := eventuallyPeriodic_bounded A hT hper
  let M₀ := (Finset.range N).sup (fun n => repCountOrdered A n)
  let M := M₁ + M₀
  refine ⟨M, ?_⟩
  intro n
  have hR : repCountOrdered A n ≤ M := by
    by_cases hn : n ≥ N
    · have := hM₁ n hn
      omega
    · have hnmem : n ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_of_not_ge hn)
      have hle := Finset.le_sup (f := fun n => repCountOrdered A n) hnmem
      omega
  exact (repCount_le_ordered A n).trans hR

/-- **T 为奇数**：最终周期不可能（大对角偶点 R 奇，平移后奇点 R 偶）。 -/
lemma no_eventuallyPeriodic_odd_T (A : Set ℕ) (hA : IsAsymptoticBasis A)
    {T N : ℕ} (hTodd : Odd T) (hTpos : 0 < T)
    (hper : ∀ n ≥ N, repCountOrdered A (n + T) = repCountOrdered A n) : False := by
  rcases hTodd with ⟨s, hsT⟩
  -- 取大 k∈A 使 k ≥ N+1，则 2k ≥ N 且 2k+T 为奇数
  obtain ⟨k, hkA, hkge⟩ := exists_large_mem_of_isAsymptoticBasis A hA (N + 1)
  have h2k_ge : 2 * k ≥ N := by omega
  have hper_eq := hper (2 * k) h2k_ge
  have hRodd : Odd (repCountOrdered A (2 * k)) := repCountOrdered_diag_odd A k hkA
  have hpoint_odd : 2 * k + T = 2 * (k + s) + 1 := by omega
  have hReven : Even (repCountOrdered A (2 * k + T)) := by
    rw [hpoint_odd]
    exact repCountOrdered_at_odd_even A (k + s)
  rw [hper_eq] at hReven
  -- R(2k) 既奇又偶
  rcases hRodd with ⟨p, hp⟩
  rcases hReven with ⟨q, hq⟩
  omega

/-- **T = 2S 为偶数**：A 从某点起以 S 为周期。 -/
lemma eventuallyPeriodic_even_T_mem_periodic (A : Set ℕ) {S N : ℕ} (hS : 0 < S)
    (hper : ∀ n ≥ N, repCountOrdered A (n + 2 * S) = repCountOrdered A n) :
    ∀ k ≥ N, (k + S ∈ A) ↔ (k ∈ A) := by
  intro k hkge
  have h2k_ge : 2 * k ≥ N := by omega
  have heq := hper (2 * k) h2k_ge
  have hshift : 2 * k + 2 * S = 2 * (k + S) := by ring
  have heq' : repCountOrdered A (2 * (k + S)) = repCountOrdered A (2 * k) := by
    rw [← hshift]
    exact heq
  have hkS : Odd (repCountOrdered A (2 * (k + S))) ↔ k + S ∈ A := by
    rw [repCountOrdered_odd_iff_diag]
    constructor
    · rintro ⟨j, hj, hjA⟩
      have : j = k + S := by omega
      simpa [this] using hjA
    · intro h
      exact ⟨k + S, rfl, h⟩
  have hk : Odd (repCountOrdered A (2 * k)) ↔ k ∈ A := by
    rw [repCountOrdered_odd_iff_diag]
    constructor
    · rintro ⟨j, hj, hjA⟩
      have : j = k := by omega
      simpa [this] using hjA
    · intro h
      exact ⟨k, rfl, h⟩
  have hodd_eq : Odd (repCountOrdered A (2 * (k + S))) ↔ Odd (repCountOrdered A (2 * k)) := by
    rw [heq']
  rw [hkS, hk] at hodd_eq
  exact hodd_eq

/-- 偶数周期下 A 含无穷等差链 k₀ + m·S。 -/
lemma eventuallyPeriodic_even_T_infinite_chain (A : Set ℕ) (hA : IsAsymptoticBasis A)
    {S N : ℕ} (hS : 0 < S)
    (hper : ∀ n ≥ N, repCountOrdered A (n + 2 * S) = repCountOrdered A n) :
    ∃ k₀ ≥ N, ∀ m : ℕ, k₀ + m * S ∈ A := by
  have hmem := eventuallyPeriodic_even_T_mem_periodic A hS hper
  obtain ⟨k₀, hk₀A, hk₀ge⟩ := exists_large_mem_of_isAsymptoticBasis A hA (N + 1)
  refine ⟨k₀, by omega, ?_⟩
  intro m
  induction m with
  | zero => simpa using hk₀A
  | succ m ih =>
      have hge : k₀ + m * S ≥ N := by omega
      have hstep := (hmem (k₀ + m * S) hge).mpr ih
      have hshift : k₀ + (m + 1) * S = (k₀ + m * S) + S := by ring
      rwa [hshift]

/-- **T 为偶数**：最终周期不可能——等差链给正密度，与稀疏性矛盾。 -/
lemma no_eventuallyPeriodic_even_T (A : Set ℕ) (hA : IsAsymptoticBasis A)
    {T N : ℕ} (hTeven : Even T) (hTpos : 0 < T)
    (hper : ∀ n ≥ N, repCountOrdered A (n + T) = repCountOrdered A n) : False := by
  rcases hTeven with ⟨S₀, hTS₀⟩
  have hT_eq : T = 2 * S₀ := by omega
  have hSpos : 0 < S₀ := by omega
  have hper' : ∀ n ≥ N, repCountOrdered A (n + 2 * S₀) = repCountOrdered A n := by
    intro n hn
    rw [← hT_eq]
    exact hper n hn
  obtain ⟨k₀, hk₀ge, hchain⟩ := eventuallyPeriodic_even_T_infinite_chain A hA hSpos hper'
  obtain ⟨M, hM⟩ := eventuallyPeriodic_repCount_bounded A hTpos hper
  -- 取大 Q，使 Nbig = k₀ + S₀·Q 上等差链给出 Q+1 个 A 元素，
  -- 但稀疏性 |A∩[0,Nbig]|² ≤ 2M(2Nbig+1) 只允许 O(√Nbig)。
  let Q := 4 * M * S₀ + 4 * M * k₀ + 10
  let Nbig := k₀ + S₀ * Q
  let F := (Finset.range (Nbig + 1)).filter (fun a => a ∈ A)
  have hcard_ge : Q + 1 ≤ F.card := by
    let f : ℕ → ℕ := fun i => k₀ + i * S₀
    have hinj : Set.InjOn f (Finset.range (Q + 1) : Set ℕ) := by
      intro i hi j hj hij
      dsimp [f] at hij
      have hmul : i * S₀ = j * S₀ := by omega
      exact Nat.eq_of_mul_eq_mul_right hSpos hmul
    have hmemF : Set.MapsTo f (Finset.range (Q + 1) : Set ℕ) (F : Set ℕ) := by
      intro i hi
      change f i ∈ F
      simp only [F, Finset.mem_filter, Finset.mem_range]
      constructor
      · dsimp [f, Nbig]
        have hi_le : i ≤ Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hmul_le : i * S₀ ≤ Q * S₀ := Nat.mul_le_mul_right S₀ hi_le
        have hcomm : Q * S₀ = S₀ * Q := Nat.mul_comm Q S₀
        omega
      · dsimp [f]
        exact hchain i
    have hc := Finset.card_le_card_of_injOn f hmemF hinj
    simpa using hc
  have hsp := bounded_sparsity A M hM Nbig
  have hspF : F.card ^ 2 ≤ 2 * M * (2 * Nbig + 1) := by
    simpa [F] using hsp
  have hsq : (Q + 1) ^ 2 ≤ F.card ^ 2 := pow_le_pow_left₀ (by positivity) hcard_ge 2
  have hchain_ineq : (Q + 1) ^ 2 ≤ 2 * M * (2 * Nbig + 1) := hsq.trans hspF
  -- Q = 4MS+4Mk₀+10, Nbig = k₀+S·Q，展开后矛盾
  have hQ : Q = 4 * M * S₀ + 4 * M * k₀ + 10 := rfl
  have hNbig : Nbig = k₀ + S₀ * Q := rfl
  have hQge : 10 ≤ Q := by omega
  have hQsq : Q ^ 2 = 4 * M * S₀ * Q + 4 * M * k₀ * Q + 10 * Q := by
    rw [hQ]
    ring
  have hQge4M : 4 * M ≤ Q := by
    have hSone : 1 ≤ S₀ := by omega
    have : 4 * M * 1 ≤ 4 * M * S₀ := Nat.mul_le_mul_left (4 * M) hSone
    omega
  nlinarith [hQsq, hQge, hQge4M]

/-- **主定理（第二十一轮）**：渐近二阶基的有序表示数不可能最终周期。
    即不存在 T ≥ 1 与 N₀ 使 ∀ n ≥ N₀, R_A(n+T) = R_A(n)。 -/
theorem not_eventually_periodic_ordered (A : Set ℕ) (hA : IsAsymptoticBasis A) :
    ∀ T, 0 < T → ¬ EventuallyPeriodic (repCountOrdered A) T := by
  intro T hTpos hp
  rcases hp with ⟨N, hper⟩
  rcases Nat.even_or_odd T with hTeven | hTodd
  · exact no_eventuallyPeriodic_even_T A hA hTeven hTpos hper
  · exact no_eventuallyPeriodic_odd_T A hA hTodd hTpos hper

/-- 基版本：IsBasis 是阈值 0 的渐近基。 -/
theorem not_eventually_periodic_ordered_basis (A : Set ℕ) (hA : IsBasis A) :
    ∀ T, 0 < T → ¬ EventuallyPeriodic (repCountOrdered A) T := by
  apply not_eventually_periodic_ordered A
  exact ⟨0, by intro n hn; exact hA n⟩

/-- 推论：最终周期 ⇒ 不是渐近基。 -/
theorem eventually_periodic_not_basis (A : Set ℕ) {T : ℕ} (hTpos : 0 < T)
    (hp : EventuallyPeriodic (repCountOrdered A) T) : ¬ IsAsymptoticBasis A := by
  intro hA
  exact not_eventually_periodic_ordered A hA T hTpos hp

end ErdosTuran
