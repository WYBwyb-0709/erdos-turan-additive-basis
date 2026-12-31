import ErdosTuran.FiniteRamsey

/-!
# CheckFiniteRamsey：有限超图 Ramsey 的独立核验

核对 `kSubsets` 枚举、k=1 / k=2 定理的具体实例，以及公理洁净性。
零 sorry、零自定义 axiom。
-/

namespace ErdosTuran

/-- `kSubsets 4 2` 恰有 6 个元素。 -/
example : (kSubsets 4 2).card = 6 := by
  decide

/-- `kSubsets` 成员判定与 card=2 等价。 -/
example : ({0, 3} : Finset (Fin 4)) ∈ kSubsets 4 2 := by
  decide

/-- k=1 的齐次集实例：对 `Fin 5 → Fin 2` 的任意着色存在 3 元齐次集。 -/
example : FiniteRamsey 1 2 3 := finiteRamsey_one 2 3

/-- k=2 的齐次集实例：对任意 2-着色存在 3 元齐次集（图 Ramsey）。 -/
example : FiniteRamsey 2 2 3 := finiteRamsey_two 2 3

/-- 聚焦序列存在性给出显式有限界。 -/
example : ∃ N : ℕ, ∀ C : Finset (Fin N) → Fin 2,
    ∃ a : Fin 3 → Fin N, ∃ φ : Fin 3 → Fin 2, IsFocused N 2 3 C a φ :=
  focused_exists 2 3

-- 公理核查：仅标准三条。
#print axioms finiteRamsey_one
#print axioms finiteRamsey_two
#print axioms focused_exists

end ErdosTuran
