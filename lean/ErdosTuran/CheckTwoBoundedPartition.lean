import ErdosTuran.TwoBoundedPartition

/-!
# CheckTwoBoundedPartition：NS 2004 定理 3（划分版）的独立核验

本文件独立核验：

* 泛化定理 `twoBounded_tagged_repCount_lower`（Ramsey 着色追加标签坐标 `α(n)`）；
* 划分版定量定理 `twoBounded_partition_repCount_lower`；
* 划分版主定理 `twoBounded_partition_some_part_ET`（某一块具二阶 ET 性质）；
* 论文精确形式 `2^(N/2-1)` 的两个推论；
* `IsBoundedBy A f → IsAsymptoticBasis A`；
* 具体实例：`Set.univ` 的偶/奇二分满足覆盖假设，划分版主定理给出
  「偶数集或奇数集至少有一个表示函数无界」；
* 全部公理依赖仅为 Lean 标准三条（`propext` / `Classical.choice` / `Quot.sound`），
  即**零 `sorry`、零自定义 axiom**。

`twoBounded_partition_some_part_ET` 即 Nešetřil–Serra 2004 (Acta Arith. 115.3)
《The Erdős–Turán property for a class of bases》Theorem 3 在 `d = 2, h = 2`
情形下的形式化：有限划分的某一部分具有 `h`-ET 性质。
-/

namespace ErdosTuran

/-- 偶数部分。 -/
def partEven : Set ℕ := {n | n % 2 = 0}

/-- 奇数部分。 -/
def partOdd : Set ℕ := {n | n % 2 = 1}

/-- 二分：第 0 块是偶数，第 1 块是奇数。 -/
def twoParts : Fin 2 → Set ℕ := fun i => if i = 0 then partEven else partOdd

/-- `Set.univ` 是 2-bounded 基：取 `f k = k + 1`，用 `n = n + 0` 分解。 -/
theorem univ_isBoundedBy_succ : IsBoundedBy (Set.univ : Set ℕ) (fun k => k + 1) := by
  intro n
  have h0 : binSupport (0 : ℕ) = ∅ := by
    ext x
    simp [binSupport]
  refine ⟨n, Set.mem_univ _, 0, Set.mem_univ _, rfl, ?_⟩
  rw [h0]
  exact (Finset.card_union_le _ _).trans (by simp)

/-- 偶/奇二分覆盖 `Set.univ`。 -/
theorem univ_cover_even_odd : ∀ a ∈ (Set.univ : Set ℕ), ∃ i : Fin 2, a ∈ twoParts i := by
  intro a _
  rcases Nat.mod_two_eq_zero_or_one a with h | h
  · refine ⟨⟨0, by omega⟩, ?_⟩
    simp [twoParts, partEven, h]
  · refine ⟨⟨1, by omega⟩, ?_⟩
    simp [twoParts, partOdd, h]

/-- **具体实例**：把 2-bounded 基 `Set.univ` 分成偶数集与奇数集，
    则至少有一块的表示函数无界（NS 2004 Theorem 3 的 `d = 2, h = 2` 形式）。 -/
theorem univ_partition_some_part_ET : ∃ i : Fin 2, ¬ IsBounded (twoParts i) := by
  refine twoBounded_partition_some_part_ET (A := Set.univ) (f := fun k => k + 1)
    (r := 2) (by omega) twoParts univ_cover_even_odd univ_isBoundedBy_succ

/-- 划分版定量定理在 `Set.univ` 上的具体实例（`N = 4`）。 -/
example : ∃ (i : Fin 2) (m s : ℕ), 4 ≤ 2 * s ∧ 2 ^ (s - 1) ≤ repCount (twoParts i) m :=
  twoBounded_partition_repCount_lower (A := Set.univ) (f := fun k => k + 1)
    (r := 2) (by omega) twoParts univ_cover_even_odd univ_isBoundedBy_succ 4 (by omega)

/-- 论文精确形式的划分版实例（`N = 6`）：某一块存在 `m` 使 `2^2 ≤ repCount`。 -/
example : ∃ (i : Fin 2) (m : ℕ), 2 ^ (6 / 2 - 1) ≤ repCount (twoParts i) m :=
  twoBounded_partition_repCount_ge_two_pow (A := Set.univ) (f := fun k => k + 1)
    (r := 2) (by omega) twoParts univ_cover_even_odd univ_isBoundedBy_succ 6 (by omega)

/-- 论文精确形式（非划分版）实例：`N = 6` 时存在 `m` 使 `2^2 ≤ repCount univ m`。 -/
example : ∃ m : ℕ, 2 ^ (6 / 2 - 1) ≤ repCount (Set.univ : Set ℕ) m :=
  twoBounded_repCount_ge_two_pow (A := Set.univ) (f := fun k => k + 1)
    univ_isBoundedBy_succ 6 (by omega)

/-- 2-bounded 分解蕴含渐近基。 -/
example : IsAsymptoticBasis (Set.univ : Set ℕ) :=
  IsBoundedBy_isAsymptoticBasis univ_isBoundedBy_succ

/-- 2-bounded 渐近基的表示函数无界（NS 2004 Theorem 2 的结论形式）。 -/
theorem twoBounded_basis_not_bounded {A : Set ℕ} {f : ℕ → ℕ}
    (h2f : IsBoundedBy A f) (_hA : IsAsymptoticBasis A) : ¬ IsBounded A := by
  rintro ⟨M, hM⟩
  obtain ⟨m, s, hs_ge, hlow⟩ :=
    twoBounded_repCount_lower (A := A) (f := f) h2f (2 * M + 2) (by omega)
  have h1 : M + 1 ≤ s := by omega
  have h2 : 2 ^ M ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (n := 2) (by omega) (by omega)
  have h3 : M < 2 ^ M := Nat.lt_two_pow_self
  have h4 : M < repCount A m := by omega
  exact absurd (hM m) (by omega)

-- 公理核查：仅标准三条。
#print axioms twoBounded_tagged_repCount_lower
#print axioms twoBounded_repCount_lower
#print axioms twoBounded_repCount_ge_two_pow
#print axioms IsBoundedBy_isAsymptoticBasis
#print axioms twoBounded_partition_repCount_lower
#print axioms twoBounded_partition_some_part_ET
#print axioms twoBounded_partition_repCount_ge_two_pow
#print axioms partIndex_mem
#print axioms univ_partition_some_part_ET
#print axioms twoBounded_basis_not_bounded

end ErdosTuran
