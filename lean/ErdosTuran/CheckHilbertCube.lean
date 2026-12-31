import ErdosTuran.HilbertCube

/-!
# CheckHilbertCube：Hilbert 立方 ⇒ ET 性质的独立核验

核对 `cubeElem` / `cubeValues` / `cubeCenter` 在 `Fin 3` 上的具体取值，
并验证 `repCount_ge_two_pow_pred_of_hilbertCube` 的公理洁净性。
不依赖任何新公理，零 sorry。
-/

namespace ErdosTuran

/-- 维数 3、步长 `2^i` 的立方元素集合为 `{0,1,2,3,4,5,6,7}`。 -/
example : cubeValues 0 (fun i : Fin 3 => 2 ^ (i : ℕ)) =
    ({0, 1, 2, 3, 4, 5, 6, 7} : Finset ℕ) := by
  decide

/-- 该立方的中心为 `1+2+4 = 7`。 -/
example : cubeCenter 0 (fun i : Fin 3 => 2 ^ (i : ℕ)) = 7 := by
  decide

/-- 对 `Set.univ`，`repCount univ 7 = 4 = 2^2`，与 `|V|/2` 的界一致。 -/
example : repCount (Set.univ : Set ℕ)
    (cubeCenter 0 (fun i : Fin 3 => 2 ^ (i : ℕ))) = 4 := by
  rw [repCount_univ]
  decide

/-- `Set.univ` 含任意维数的非退化 Hilbert 立方（步长 `2^i`）。 -/
example : ∀ k : ℕ, ∃ h0 : ℕ, ∃ h : Fin k → ℕ,
    HilbertCube (Set.univ : Set ℕ) k h0 h ∧ CubeNondegenerate h0 h :=
  univ_has_hilbertCubes

/-- 由 `hilbertCube_unbounded` 重新推出 `Set.univ` 的表示函数无界，与 `univ_isBasis_and_unbounded` 一致。 -/
example : ¬ IsBounded (Set.univ : Set ℕ) :=
  hilbertCube_unbounded Set.univ univ_has_hilbertCubes

-- 公理核查：仅标准三条。
#print axioms hilbertCube_unbounded
#print axioms repCount_ge_two_pow_pred_of_hilbertCube

end ErdosTuran
