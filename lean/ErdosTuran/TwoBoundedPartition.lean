import ErdosTuran.TwoBoundedMain

set_option maxHeartbeats 1000000

/-!
# 2-bounded 基的划分版定理（Nešetřil–Serra 2004 Theorem 3，`d = 2, h = 2`）

NS 2004 Theorem 3：若 `A = A₁ ∪ … ∪ A_r` 是 `(d, h)`-bounded 基的有限划分，
则**某个部分** `A_i` 具有 `h`-ET 性质。

NS 原文证明机制（已核对 Acta Arith. 115(3) (2004), 245–254, p.249）：

> Proof of Theorem 3. … consider the following coloring of `S(n)`:
> `c₀(S(n)) = (c(S(n)); α(n))`, where `c(S(n))` is the coloring given in (2) and
> `α(n) = i` if `a₁ ∈ A_i`. … Hence, there is a positive integer `m` which admits at
> least `2^{N/h−1}` different expressions as a sum of two elements in `A_{α(N)}`.
> Since `A` is partitioned into a finite number of parts, there are infinitely many
> values of `N` with the same value `α(N)`.

本文件在 Lean 中完整实现该机制：

* `partIndex`：由覆盖假设给每个 `a ∈ A` 指派所属块 `i`（即 NS 的 `α(n)`）；
* `twoBounded_partition_repCount_lower`：对每个 `N ≥ 2`，存在块 `i` 与 `m, s`
  使 `N ≤ 2 s` 且 `2^(s-1) ≤ repCount (A_i) m`
  （即 `m` 有 `2^(s-1)` 种「两个元素同在 `A_i`」的表示）；
* `twoBounded_partition_some_part_ET`：某个块的表示函数无界（`h`-ET 性质）。
  证明用 NS 的「抽屉原理 + `N → ∞`」思路：若每块都有界，则存在统一上界 `M`，
  但 `2^(N/2-1)` 随 `N` 趋于无穷，矛盾。

零 sorry、零自定义 axiom。
-/

namespace ErdosTuran

open scoped BigOperators
open Finset

/-- 由覆盖假设给每个 `a ∈ A` 指派所属块索引（对应 NS 2004 的 `α(n)`）。 -/
noncomputable def partIndex {A : Set ℕ} {r : ℕ} (hr : 0 < r) (parts : Fin r → Set ℕ)
    (hcover : ∀ a ∈ A, ∃ i : Fin r, a ∈ parts i) : ℕ → Fin r := by
  classical
  intro a
  exact if ha : a ∈ A then Classical.choose (hcover a ha) else ⟨0, hr⟩

/-- `partIndex` 给出的索引确实覆盖该元素（`Classical.choose_spec`）。 -/
lemma partIndex_mem {A : Set ℕ} {r : ℕ} (hr : 0 < r) (parts : Fin r → Set ℕ)
    (hcover : ∀ a ∈ A, ∃ i : Fin r, a ∈ parts i) (a : ℕ) (ha : a ∈ A) :
    a ∈ parts (partIndex hr parts hcover a) := by
  classical
  show a ∈ parts (if ha : a ∈ A then Classical.choose (hcover a ha) else ⟨0, hr⟩)
  rw [dif_pos ha]
  exact Classical.choose_spec (hcover a ha)

/-- **划分版定量定理**（NS 2004 Theorem 3 的 `d = 2, h = 2` 形式）：

    若 `A` 以 `f` 为 2-bounded，`parts : Fin r → Set ℕ` 覆盖 `A`，则对每个 `N ≥ 2`
    存在块索引 `i` 与 `m, s` 使 `N ≤ 2 s` 且 `2^(s-1) ≤ repCount (parts i) m`。

    即：存在一个整数 `m`，它有至少 `2^(s-1)` 种「两个加数都落在同一块 `parts i` 中」
    的表示——这正是 NS 原文的 “`m` admits at least `2^{N/h−1}` different expressions
    as a sum of two elements in `A_{α(N)}`”。 -/
theorem twoBounded_partition_repCount_lower {A : Set ℕ} {f : ℕ → ℕ} {r : ℕ} (hr : 0 < r)
    (parts : Fin r → Set ℕ) (hcover : ∀ a ∈ A, ∃ i : Fin r, a ∈ parts i)
    (h2f : IsBoundedBy A f) (N : ℕ) (hN : 2 ≤ N) :
    ∃ (i : Fin r) (m s : ℕ), N ≤ 2 * s ∧ 2 ^ (s - 1) ≤ repCount (parts i) m := by
  obtain ⟨t, m, s, h1, h2⟩ :=
    twoBounded_tagged_repCount_lower h2f N hN parts (partIndex hr parts hcover)
      (fun a ha => partIndex_mem hr parts hcover a ha)
  exact ⟨t, m, s, h1, h2⟩

/-- **划分版主定理**（Nešetřil–Serra 2004 Theorem 3，`d = 2, h = 2`）：
    若 `A` 以 `f` 为 2-bounded 且 `parts : Fin r → Set ℕ` 覆盖 `A`（`r ≥ 1`），
    则**存在某个块** `i` 使其表示函数无界，即 `parts i` 具有二阶 Erdős–Turán 性质。

    对应 NS 原文 “Since `A` is partitioned into a finite number of parts, there are
    infinitely many values of `N` with the same value `α(N)`”：若每块都有界则可取
    统一上界 `M`，但定理保证对任意 `N` 都有 `2^(N/2-1) ≤ repCount (parts i) m ≤ M`，
    与 `2^(N/2-1) → ∞` 矛盾。

    注：块的互不相交性在本证明中并不需要，只需覆盖。 -/
theorem twoBounded_partition_some_part_ET {A : Set ℕ} {f : ℕ → ℕ} {r : ℕ} (hr : 0 < r)
    (parts : Fin r → Set ℕ) (hcover : ∀ a ∈ A, ∃ i : Fin r, a ∈ parts i)
    (h2f : IsBoundedBy A f) :
    ∃ (i : Fin r), ¬ IsBounded (parts i) := by
  classical
  by_contra hcon
  -- 每块都有界：`∃ M, ∀ n, repCount (parts i) n ≤ M`
  have hexists : ∀ i : Fin r, ∃ M : ℕ, ∀ n : ℕ, repCount (parts i) n ≤ M := by
    intro i
    by_contra hni
    exact hcon ⟨i, hni⟩
  choose Mi hMi using hexists
  -- 统一上界
  set M : ℕ := (Finset.univ : Finset (Fin r)).sup Mi with hMdef
  have hMle : ∀ (i : Fin r) (n : ℕ), repCount (parts i) n ≤ M := by
    intro i n
    have h1 : Mi i ≤ M := by
      rw [hMdef]
      exact Finset.le_sup (Finset.mem_univ i)
    exact le_trans (hMi i n) h1
  -- 取 `N = 2 * (M + 2)`，此时 `N/2 - 1 = M + 1`
  set N : ℕ := 2 * (M + 2) with hNdef
  have hNpos : 2 ≤ N := by omega
  obtain ⟨i, m, s, hs_ge, hlow⟩ :=
    twoBounded_partition_repCount_lower hr parts hcover h2f N hNpos
  have hle : 2 ^ (s - 1) ≤ M := le_trans hlow (hMle i m)
  have hdiv : N / 2 ≤ s := by omega
  have hexp : N / 2 - 1 ≤ s - 1 := by omega
  have hpow : 2 ^ (N / 2 - 1) ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by omega) hexp
  have hNdiv : N / 2 = M + 2 := by
    rw [hNdef, ← Nat.mul_comm (M + 2) 2, Nat.mul_div_cancel (M + 2) (by omega)]
  rw [hNdiv] at hpow
  -- `M < 2^(M+1)`
  have hbig : M < 2 ^ (M + 1) := by
    have h1 : M < 2 ^ M := Nat.lt_two_pow_self
    have h2 : 2 ^ M ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (n := 2) (by omega) (by omega)
    omega
  exact absurd (le_trans hpow hle) (not_le_of_gt hbig)

/-- **论文精确形式**：划分版下存在块 `i` 与 `m` 使 `2^(N/2 - 1) ≤ repCount (parts i) m`
    （对应 NS 2004 原文的 `2^{N/h−1}`，`h = 2`）。 -/
theorem twoBounded_partition_repCount_ge_two_pow {A : Set ℕ} {f : ℕ → ℕ} {r : ℕ} (hr : 0 < r)
    (parts : Fin r → Set ℕ) (hcover : ∀ a ∈ A, ∃ i : Fin r, a ∈ parts i)
    (h2f : IsBoundedBy A f) (N : ℕ) (hN : 2 ≤ N) :
    ∃ (i : Fin r) (m : ℕ), 2 ^ (N / 2 - 1) ≤ repCount (parts i) m := by
  obtain ⟨i, m, s, hs_ge, hlow⟩ :=
    twoBounded_partition_repCount_lower hr parts hcover h2f N hN
  refine ⟨i, m, ?_⟩
  have hdiv : N / 2 ≤ s := by omega
  have hexp : N / 2 - 1 ≤ s - 1 := by omega
  have hpow : 2 ^ (N / 2 - 1) ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by omega) hexp
  omega

end ErdosTuran
