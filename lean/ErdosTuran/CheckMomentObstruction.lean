import Mathlib.Data.Nat.Basic
import ErdosTuran.MomentObstruction

/-!
# 矩障碍定理核验（第三十一轮）

核对 `moment_obstruction_vacuous` 的空洞性（对任意 K≥1、N 成立）并检查公理依赖。
-/

namespace ErdosTuran

example : 10 + 1 ≤ 1 * (2 * 10 + 1) := moment_obstruction_vacuous 1 10 (by omega)
example : 1000 + 1 ≤ 3 * (2 * 1000 + 1) := moment_obstruction_vacuous 3 1000 (by omega)
example : 324 + 1 ≤ 6 * (2 * 324 + 1) := moment_obstruction_vacuous 6 324 (by omega)

/-- K=0 时不可能覆盖任何 N≥0（因为 N+1 > 0）。 -/
example {N : ℕ} (h : N + 1 ≤ 0 * (2 * N + 1)) : False := by omega

#print axioms moment_obstruction
#print axioms moment_obstruction_vacuous

end ErdosTuran
