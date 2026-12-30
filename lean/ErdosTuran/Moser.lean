import Mathlib.Data.Nat.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 800000

/-!
# Moser 唯一表示基（1962）：非对称线性形式 `x + 2y`

本文件是新方法论（结构性定理形式化，见 `DIRECTION.md`）的第一步。

Moser 证明：存在集合 `A ⊆ ℕ₀` 使每个正整数**唯一**地写成 `n = x + 2y`，
`x, y ∈ A`。取 `A = { ∑ ε_i 4^i : ε_i ∈ {0,1} }`，即四进制展开只含数字 0/1。

这与 Erdős–Turán 猜想（`x + y` 的对称形式）形成精确对照：
非对称形式允许唯一表示基，对称形式则已知不可能（Sidon 情形由 Erdős 证明，
一般情形为 ET 猜想）。同时 Cilleruelo–Rue (2008) 证明 `a > b > 1` 时
`r_{A;a,b}` 不能最终恒定，故 `a = b = 1` 是唯一困难情形。

所有结论为零 sorry / 零自定义公理。
-/

namespace ErdosTuran

/-- 四进制 0/1 数字集：`n ∈ MoserSet` 当且仅当每个四进制数字 `< 2`。 -/
def MoserSet (n : ℕ) : Prop := ∀ i : ℕ, (n / 4 ^ i) % 4 < 2

lemma moser_zero : MoserSet 0 := by
  intro i
  simp

lemma moser_mod_lt_two {n : ℕ} (h : MoserSet n) : n % 4 < 2 := by
  simpa [MoserSet] using h 0

lemma div_pow_four_succ (n i : ℕ) : n / 4 ^ (i + 1) = (n / 4) / 4 ^ i := by
  rw [pow_succ']
  exact (Nat.div_div_eq_div_mul n 4 (4 ^ i)).symm

/-- 若 `n ∈ A` 则 `n % 4 < 2` 且 `n / 4 ∈ A`。 -/
lemma moser_extract {n : ℕ} (h : MoserSet n) : n % 4 < 2 ∧ MoserSet (n / 4) := by
  constructor
  · exact moser_mod_lt_two h
  · intro i
    rw [← div_pow_four_succ]
    exact h (i + 1)

/-- 小于 2 的数都在 `A` 中。 -/
lemma moser_of_lt_two {t : ℕ} (ht : t < 2) : MoserSet t := by
  intro i
  cases i with
  | zero => omega
  | succ i =>
      have hdiv : t / 4 ^ (i + 1) = 0 := by
        apply Nat.div_eq_of_lt
        rw [pow_succ']
        have hp : 1 ≤ 4 ^ i := Nat.one_le_pow i 4 (by omega)
        omega
      simp [hdiv]

/-- 若 `q ∈ A` 且 `d < 2`，则 `4*q + d ∈ A`。 -/
lemma moser_combine {q d : ℕ} (hq : MoserSet q) (hd : d < 2) :
    MoserSet (4 * q + d) := by
  intro i
  cases i with
  | zero =>
      have hmod : (4 * q + d) % 4 = d := by
        rw [Nat.mul_comm 4 q, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      omega
  | succ i =>
      rw [div_pow_four_succ]
      have hdiv : (4 * q + d) / 4 = q := by
        have hdec : 4 * q + d = 4 * q + d := rfl
        omega
      rw [hdiv]
      exact hq i

/-- 显式参数的追加构造：`4*q + d ∈ A`（便于具体数值复算）。 -/
lemma moser_append (q d : ℕ) (hq : MoserSet q) (hd : d < 2) :
    MoserSet (4 * q + d) := moser_combine hq hd

/-- 每个 `n` 存在 `x, y ∈ A` 使 `n = x + 2*y`。 -/
theorem moser_exists (n : ℕ) :
    ∃ x y : ℕ, MoserSet x ∧ MoserSet y ∧ n = x + 2 * y := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      let q := n / 4
      let d := n % 4
      have hn : n = 4 * q + d := by
        dsimp [q, d]
        omega
      have hd : d < 4 := Nat.mod_lt n (by omega)
      by_cases hq0 : q = 0
      · have hn4 : n < 4 := by omega
        refine ⟨n % 2, n / 2, ?_, ?_, ?_⟩
        · exact moser_of_lt_two (Nat.mod_lt n (by omega))
        · exact moser_of_lt_two (by omega)
        · omega
      · have hq_lt : q < n := by
          dsimp [q]
          have h4 : 4 ≤ n := by omega
          exact Nat.div_lt_self (by omega) (by omega)
        obtain ⟨x, y, hx, hy, hqeq⟩ := ih q hq_lt
        let d0 := d % 2
        let d1 := d / 2
        refine ⟨4 * x + d0, 4 * y + d1, ?_, ?_, ?_⟩
        · exact moser_combine hx (Nat.mod_lt d (by omega))
        · exact moser_combine hy (by omega)
        · omega

/-- 若 `x ∈ A` 且 `y ∈ A`，则 `x + 2*y` 的四进制最低位分别为 `x % 4` 与 `y % 4`。 -/
lemma moser_low_digits {x y : ℕ} (hx : MoserSet x) (hy : MoserSet y) :
    (x + 2 * y) % 4 = x % 4 + 2 * (y % 4) ∧
    (x + 2 * y) / 4 = x / 4 + 2 * (y / 4) := by
  have hx4 : x % 4 < 2 := moser_mod_lt_two hx
  have hy4 : y % 4 < 2 := moser_mod_lt_two hy
  have hxdec : x = 4 * (x / 4) + x % 4 := by omega
  have hydec : y = 4 * (y / 4) + y % 4 := by omega
  have hsmall : x % 4 + 2 * (y % 4) < 4 := by omega
  constructor
  · omega
  · omega

/-- 唯一性：同一 `n` 的 Moser 表示 `(x,y)` 唯一。 -/
theorem moser_unique (n : ℕ) :
    ∀ x y x' y' : ℕ,
      MoserSet x → MoserSet y → n = x + 2 * y →
      MoserSet x' → MoserSet y' → n = x' + 2 * y' →
      x = x' ∧ y = y' := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro x y x' y' hx hy hxy hx' hy' hxy'
      by_cases hzero : n = 0
      · subst n
        have hx0 : x = 0 := by omega
        have hy0 : y = 0 := by omega
        have hx0' : x' = 0 := by omega
        have hy0' : y' = 0 := by omega
        subst x; subst y; subst x'; subst y'
        exact ⟨rfl, rfl⟩
      have h1 := moser_low_digits hx hy
      have h2 := moser_low_digits hx' hy'
      have hmod : x % 4 + 2 * (y % 4) = x' % 4 + 2 * (y' % 4) := by
        rw [← h1.1, ← h2.1, ← hxy, ← hxy']
      have hx4 : x % 4 < 2 := moser_mod_lt_two hx
      have hy4 : y % 4 < 2 := moser_mod_lt_two hy
      have hx4' : x' % 4 < 2 := moser_mod_lt_two hx'
      have hy4' : y' % 4 < 2 := moser_mod_lt_two hy'
      have hxm : x % 4 = x' % 4 := by omega
      have hym : y % 4 = y' % 4 := by omega
      have hq : x / 4 + 2 * (y / 4) = x' / 4 + 2 * (y' / 4) := by
        rw [← h1.2, ← h2.2, ← hxy, ← hxy']
      have hnq_lt : n / 4 < n := by
        by_cases hn0 : n < 4
        · have : n / 4 = 0 := by omega
          omega
        · exact Nat.div_lt_self (by omega) (by omega)
      have hxq : MoserSet (x / 4) := (moser_extract hx).2
      have hyq : MoserSet (y / 4) := (moser_extract hy).2
      have hxq' : MoserSet (x' / 4) := (moser_extract hx').2
      have hyq' : MoserSet (y' / 4) := (moser_extract hy').2
      have hn1 : n / 4 = x / 4 + 2 * (y / 4) := by rw [hxy, h1.2]
      have hn2 : n / 4 = x' / 4 + 2 * (y' / 4) := by rw [hxy', h2.2]
      have hrec := ih (n / 4) hnq_lt (x / 4) (y / 4) (x' / 4) (y' / 4)
        hxq hyq hn1 hxq' hyq' hn2
      constructor <;> omega

/-- **Moser 定理（1962）**：`A = MoserSet` 是 `x + 2y` 的唯一表示基。 -/
theorem moser_unique_representation (n : ℕ) :
    ∃! p : ℕ × ℕ, MoserSet p.1 ∧ MoserSet p.2 ∧ n = p.1 + 2 * p.2 := by
  obtain ⟨x, y, hx, hy, hxy⟩ := moser_exists n
  refine ⟨(x, y), ⟨hx, hy, hxy⟩, ?_⟩
  rintro ⟨x', y'⟩ ⟨hx', hy', hxy'⟩
  obtain ⟨rfl, rfl⟩ := (moser_unique n x y x' y' hx hy hxy hx' hy' hxy')
  rfl

end ErdosTuran
