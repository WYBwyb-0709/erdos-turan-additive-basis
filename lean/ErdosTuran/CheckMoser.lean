import Mathlib.Data.Nat.Basic
import ErdosTuran.Moser

/-!
# Moser 定理独立核验（第三十一轮）

用 `moser_of_lt_two` / `moser_append` 复算四进制 0/1 数字集的具体成员，
用最低位 `moser_mod_lt_two` 排除非成员，并核对唯一表示实例与公理依赖。
-/

namespace ErdosTuran

private lemma h1 : MoserSet 1 := moser_of_lt_two (by omega)
private lemma h4 : MoserSet 4 := moser_append 1 0 h1 (by omega)
private lemma h5 : MoserSet 5 := moser_append 1 1 h1 (by omega)
private lemma h16 : MoserSet 16 := moser_append 4 0 h4 (by omega)
private lemma h20 : MoserSet 20 := moser_append 5 0 h5 (by omega)
private lemma h17 : MoserSet 17 := moser_append 4 1 h4 (by omega)
private lemma h68 : MoserSet 68 := moser_append 17 0 h17 (by omega)
private lemma h21 : MoserSet 21 := moser_append 5 1 h5 (by omega)

example : MoserSet 0 := moser_zero
example : MoserSet 1 := h1
example : MoserSet 4 := h4
example : MoserSet 5 := h5
example : MoserSet 16 := h16
example : MoserSet 21 := h21
example : MoserSet 68 := h68

/-- 四进制含数字 2 或 3 的数不在集合中。 -/
example : ¬ MoserSet 2 := by intro h; have := moser_mod_lt_two h; omega
example : ¬ MoserSet 3 := by intro h; have := moser_mod_lt_two h; omega
example : ¬ MoserSet 22 := by intro h; have := moser_mod_lt_two h; omega

/-- 具体唯一表示实例：`21 = 21 + 2*0`，`22 = 20 + 2*1`，`100 = 68 + 2*16`。 -/
example : MoserSet 21 ∧ MoserSet 0 ∧ 21 = 21 + 2 * 0 := ⟨h21, moser_zero, by omega⟩
example : MoserSet 20 ∧ MoserSet 1 ∧ 22 = 20 + 2 * 1 := ⟨h20, h1, by omega⟩
example : MoserSet 68 ∧ MoserSet 16 ∧ 100 = 68 + 2 * 16 := ⟨h68, h16, by omega⟩

/-- 局部化唯一性：在 `n = 22` 处不能取 `x' = 2`（`2 ∉ A`）。 -/
example (hx' : MoserSet 2) : False := by
  have := moser_mod_lt_two hx'
  omega

#print axioms MoserSet
#print axioms moser_exists
#print axioms moser_unique
#print axioms moser_unique_representation

end ErdosTuran
