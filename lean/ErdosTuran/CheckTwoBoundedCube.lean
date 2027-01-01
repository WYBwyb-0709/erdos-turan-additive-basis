import ErdosTuran.TwoBoundedCube
import ErdosTuran.TwoBoundedPartition

/-!
# CheckTwoBoundedCube：NS 2008 Theorem 4.1 / Corollary 4.2 的独立核验

本文件独立核验：

* 核心恒等式 `cubeElem_eq_sum_selVec`：以 `h₀ = ∑_j u j` 为基点、`h j = v j - u j`
  为步长的 Hilbert 立方，其第 `J` 个元素恰是选择向量 `selVec s J` 对应的和；
* 选择向量编码 `selVec` 的正确性与单射性；
* **NS 2008 Theorem 4.1**：`twoBounded_hilbertCube`——2-bounded 基含任意大的
  非退化 Hilbert 立方；
* **NS 2008 Corollary 4.2**：`twoBounded_hilbertCube_unbounded`——2-bounded 加法基
  满足 Erdős–Turán 性质（**第二条独立路线**，不经 NS 2004 Theorem 2 的计数）；
* 具体实例：`Set.univ` 是 2-bounded 基，故含任意大的 Hilbert 立方，且其
  表示函数无界；
* 全部公理依赖仅为 Lean 标准三条（`propext` / `Classical.choice` / `Quot.sound`），
  即**零 `sorry`、零自定义 axiom**。

对照 NS 2008 综述 §4 原文：

> **Theorem 4.1.** Any 2–bounded base contains arbitrarily large Hilbert cubes.
>
> **Corollary 4.2 ([22]).** A 2–bounded additive basis verifies the ET conjecture.
-/

namespace ErdosTuran

open scoped BigOperators
open Finset

/-- `Set.univ` 是 2-bounded 基：取 `f k = k + 1`，用 `n = n + 0` 分解。 -/
theorem univ_isBoundedBy_succ : IsBoundedBy (Set.univ : Set ℕ) (fun k => k + 1) := by
  intro n
  have h0 : binSupport (0 : ℕ) = ∅ := by
    ext x
    simp [binSupport]
  refine ⟨n, Set.mem_univ _, 0, Set.mem_univ _, rfl, ?_⟩
  rw [h0]
  exact (Finset.card_union_le _ _).trans (by simp)

/-- `selVec` 的编码行为（具体计算）。 -/
example : selVec 3 ({0, 2} : Finset (Fin 3)) 0 = true := by decide

example : selVec 3 ({0, 2} : Finset (Fin 3)) 1 = false := by decide

example : selVec 3 ({0, 2} : Finset (Fin 3)) 2 = true := by decide

example : selVec 3 ({0, 2} : Finset (Fin 3)) 3 = false := by decide

/-- `selVec` 与子集成员关系一致。 -/
example : selVec 3 ({0, 2} : Finset (Fin 3)) 2 = true ↔
    (2 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) :=
  selVec_eq_true_iff (s := 3) ({0, 2} : Finset (Fin 3)) (2 : Fin 3)

/-- `selVec` 是单射的。 -/
example {J₁ J₂ : Finset (Fin 3)} (h : selVec 3 J₁ = selVec 3 J₂) : J₁ = J₂ :=
  selVec_inj h

/-- 核心恒等式的具体验证：`u j = j`，`v j = j + 10`。 -/
example : cubeElem (∑ j : Fin 2, (j : ℕ)) (fun j => ((j : ℕ) + 10) - (j : ℕ))
    ({0, 1} : Finset (Fin 2))
    = (∑ j : Fin 2, if selVec 2 ({0, 1} : Finset (Fin 2)) (j : ℕ) then (j : ℕ) + 10 else (j : ℕ)) := by
  exact cubeElem_eq_sum_selVec (fun j => (j : ℕ)) (fun j => (j : ℕ) + 10) _ (by omega)

/-- **NS 2008 Theorem 4.1 的具体实例**：`Set.univ` 含任意大的非退化 Hilbert 立方。
    取 `N = 8`，得到维数 `s ≥ 4`。 -/
theorem univ_has_large_hilbertCube :
    ∃ (s : ℕ) (h0 : ℕ) (h : Fin s → ℕ),
      8 ≤ 2 * s ∧ HilbertCube (Set.univ : Set ℕ) s h0 h ∧ CubeNondegenerate h0 h :=
  twoBounded_hilbertCube (A := Set.univ) (f := fun k => k + 1) univ_isBoundedBy_succ 8 (by omega)

/-- **NS 2008 Corollary 4.2 的具体实例**：`Set.univ` 的表示函数无界
    （即 `Set.univ` 满足 Erdős–Turán 性质）。 -/
theorem univ_hilbertCube_unbounded : ¬ IsBounded (Set.univ : Set ℕ) :=
  twoBounded_hilbertCube_unbounded (A := Set.univ) (f := fun k => k + 1) univ_isBoundedBy_succ

/-- 两条路线的结论一致：NS 2004 Theorem 2 的计数路线也给出同一结论。 -/
theorem univ_not_bounded_by_2004 : ¬ IsBounded (Set.univ : Set ℕ) := by
  rintro ⟨M, hM⟩
  obtain ⟨m, s, hs_ge, hlow⟩ :=
    twoBounded_repCount_lower (A := Set.univ) (f := fun k => k + 1)
      univ_isBoundedBy_succ (2 * M + 2) (by omega)
  have h1 : M + 1 ≤ s := by omega
  have h2 : 2 ^ M ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (n := 2) (by omega) (by omega)
  have h3 : M < 2 ^ M := Nat.lt_two_pow_self
  have h4 : M < repCount (Set.univ : Set ℕ) m := by omega
  exact absurd (hM m) (by omega)

/-- 两条独立路线给出的定理在类型上可互换使用。 -/
example {A : Set ℕ} {f : ℕ → ℕ} (h2f : IsBoundedBy A f) : ¬ IsBounded A :=
  twoBounded_hilbertCube_unbounded h2f

/-- NS 2004 划分版路线仍然可用（薄层重构后 API 未变）。 -/
example {A : Set ℕ} {f : ℕ → ℕ} {r : ℕ} (hr : 0 < r)
    (parts : Fin r → Set ℕ) (hcover : ∀ a ∈ A, ∃ i : Fin r, a ∈ parts i)
    (h2f : IsBoundedBy A f) :
    ∃ (i : Fin r), ¬ IsBounded (parts i) :=
  twoBounded_partition_some_part_ET hr parts hcover h2f

-- 公理核查：仅标准三条。
#print axioms selVec_eq_true_iff
#print axioms selVec_inj
#print axioms sum_filter_v
#print axioms sum_filter_u
#print axioms sum_selVec
#print axioms cubeElem_eq_sum_selVec
#print axioms twoBounded_hilbertCube
#print axioms twoBounded_hilbertCube_unbounded
#print axioms twoBounded_pairs_exists
#print axioms twoBounded_tagged_repCount_lower
#print axioms twoBounded_repCount_lower
#print axioms twoBounded_partition_some_part_ET
#print axioms valPattern_lt
#print axioms univ_has_large_hilbertCube
#print axioms univ_hilbertCube_unbounded
#print axioms univ_not_bounded_by_2004

end ErdosTuran
