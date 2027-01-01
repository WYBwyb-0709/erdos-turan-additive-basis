import ErdosTuran.SparseBlockCount

/-!
# CheckSparseBlockCount：NS 2008 Cor 4.3 密度下界完整整数形式的独立核验

本文件独立核验：

* `sparseBlock_count_lower` 的三个具体实例
  （`n = 5, l = 2`：下界 `2^{2−1} = 2`；`n = 1, l = 2`：下界 `2^0 = 1`；
  `n = 16, l = 2`：下界 `2^{4−2} = 4`，精确值 8）；
* 公理依赖：`sparseBlock_count_lower` 仅依赖
  `propext` / `Classical.choice` / `Quot.sound`，即**零 `sorry`、零自定义 axiom**。
-/

namespace ErdosTuran

open Classical

/-- `n = 5, l = 2`：`K = ⌊log₂ 5⌋ = 2`，下界 `2^{2−1} = 2 ≤ |X_2 ∩ [0,5)| = 4`。 -/
example : 2 ≤ ((Finset.range 5).filter (fun x => SparseBlock 2 x)).card := by
  have h := sparseBlock_count_lower (l := 2) (by omega) (n := 5) (by omega)
  have hlog : Nat.log2 5 = 2 := by decide
  rw [hlog] at h
  have hp : (2 : ℕ) ^ (2 - 2 / 2) = 2 := by decide
  rw [hp] at h
  exact h

/-- `n = 1, l = 2`：`K = 0`，下界 `2^0 = 1 ≤ |X_2 ∩ [0,1)| = 1`（`0 ∈ X_2`）。 -/
example : 1 ≤ ((Finset.range 1).filter (fun x => SparseBlock 2 x)).card := by
  have h := sparseBlock_count_lower (l := 2) (by omega) (n := 1) (by omega)
  have hlog : Nat.log2 1 = 0 := by decide
  rw [hlog] at h
  have hp : (2 : ℕ) ^ (0 - 0 / 2) = 1 := by decide
  rw [hp] at h
  exact h

/-- `n = 16, l = 2`：`K = 4`，下界 `2^{4−2} = 4 ≤ |X_2 ∩ [0,16)| = 8`。 -/
example : 4 ≤ ((Finset.range 16).filter (fun x => SparseBlock 2 x)).card := by
  have h := sparseBlock_count_lower (l := 2) (by omega) (n := 16) (by omega)
  have hlog : Nat.log2 16 = 4 := by decide
  rw [hlog] at h
  have hp : (2 : ℕ) ^ (4 - 4 / 2) = 4 := by decide
  rw [hp] at h
  exact h

end ErdosTuran

/-! #### 公理依赖核查（零 sorry、零自定义 axiom） -/

#print axioms ErdosTuran.sparseBlock_count_lower
