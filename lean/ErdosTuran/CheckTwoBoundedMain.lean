import ErdosTuran.TwoBoundedMain

/-!
# CheckTwoBoundedMain：NS 2004 定理 2（d = 2, h = 2）的独立核验

本文件独立核验主定理 `twoBounded_repCount_lower`：

* `Set.univ` 确实是 2-bounded 基（取 `f k = k + 1`）；
* 主定理在该基上给出具体的 `(m, s)` 存在性实例；
* 由主定理推出「2-bounded 渐近基的表示函数无界」；
* 主定理的公理依赖仅为 Lean 标准三条（`propext` / `Classical.choice` / `Quot.sound`），
  即**零 `sorry`、零自定义 axiom**。

`twoBounded_repCount_lower` 即 Nešetřil–Serra 2004 (Acta Arith. 115.3)
《The Erdős–Turán property for a class of bases》Theorem 2 在 `d = 2, h = 2`
情形下的定量形式：`A` 为 2-bounded 渐近基时 `r_A` 无界，且定量为 `2^{N/2-1}`。
-/

namespace ErdosTuran

/-- `Set.univ` 是 2-bounded 基：取 `f k = k + 1`，用 `n = n + 0` 分解。 -/
theorem univ_isBoundedBy_succ : IsBoundedBy (Set.univ : Set ℕ) (fun k => k + 1) := by
  intro n
  have h0 : binSupport (0 : ℕ) = ∅ := by
    ext x
    simp [binSupport]
  refine ⟨n, Set.mem_univ _, 0, Set.mem_univ _, rfl, ?_⟩
  rw [h0]
  exact (Finset.card_union_le _ _).trans (by simp)

/-- 主定理在 `Set.univ` 上的具体实例（`N = 2`）：存在 `m, s` 使
    `2 ≤ 2 s` 且 `2^(s-1) ≤ repCount univ m`。 -/
example : ∃ m s : ℕ, 2 ≤ 2 * s ∧ 2 ^ (s - 1) ≤ repCount (Set.univ : Set ℕ) m :=
  twoBounded_repCount_lower (A := Set.univ) (f := fun k => k + 1)
    univ_isBoundedBy_succ 2 (by omega)

/-- 主定理在 `Set.univ` 上的具体实例（`N = 6`）。 -/
example : ∃ m s : ℕ, 6 ≤ 2 * s ∧ 2 ^ (s - 1) ≤ repCount (Set.univ : Set ℕ) m :=
  twoBounded_repCount_lower (A := Set.univ) (f := fun k => k + 1)
    univ_isBoundedBy_succ 6 (by omega)

/-- 主定理的推论：2-bounded 渐近基的表示函数无界（NS 2004 Theorem 2 的结论形式）。 -/
theorem twoBounded_basis_not_bounded {A : Set ℕ} {f : ℕ → ℕ}
    (h2f : IsBoundedBy A f) (_hA : IsAsymptoticBasis A) : ¬ IsBounded A := by
  rintro ⟨M, hM⟩
  obtain ⟨m, s, hs_ge, hlow⟩ :=
    twoBounded_repCount_lower (A := A) (f := f) h2f (2 * M + 2) (by omega)
  have h1 : M + 1 ≤ s := by omega
  have h2 : 2 ^ M ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : M < 2 ^ M := Nat.lt_two_pow_self
  have h4 : M < repCount A m := by omega
  exact absurd (hM m) (by omega)

-- 公理核查：仅标准三条。
#print axioms twoBounded_repCount_lower
#print axioms card_filter_lt_image
#print axioms pair_min_determines
#print axioms univ_isBoundedBy_succ
#print axioms twoBounded_basis_not_bounded

end ErdosTuran
