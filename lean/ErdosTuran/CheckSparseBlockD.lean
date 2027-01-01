import ErdosTuran.SparseBlockD

/-!
# CheckSparseBlockD：`d`-进稀疏块（NS 2008 Cor 4.3 的 `d`-进推广）的独立核验

本文件独立核验第 38 轮 `SparseBlockD.lean` 的全部结果：

* **基础层**：`d`-进截断恒等式 `div_add_div_add_carryD` 与逐位加法恒等式
  `carryD_add_eq`（二进制 `div_add_div_add_carry` / `carry_add_eq` 的 `d`-进同构）；
* **机制层**：`support_block_le_d`——`X_{d,l}` 中任意两数之和满足
  `|S_d(x) ∪ S_d(y)| ≤ l·|S_d(x+y)|`（精确界，无 `+l` 余项）；
* `sparseBlockD_isBoundedBy`：`X_{d,l}` 的每个加法基都是 `d`-进 2-bounded
  （`IsBoundedByD`，界函数 `f(k) = l·k`）；
* **具体实例（`d = 3, l = 2`）**：`4 = 11₃` 与 `5 = 12₃` 是 `X_{3,2}` 成员、
  `9 = 100₃` 不是；支撑的数值决定（`S₃(4) = {0,1}`、`S₃(9) = {2}`）；
  计数实例 `|S₃(4) ∪ S₃(5)| = 2 ≤ 2·1`；
* 全部公理依赖仅为 Lean 标准三条（`propext` / `Classical.choice` / `Quot.sound`），
  即**零 `sorry`、零自定义 axiom**。

对照 NS 2008 综述 §4 原文（Corollary 4.3 证明结尾）：

> The proof of Theorem 4.1 easily extends to `d`-adic expansions with `d ≥ 2`.
-/

namespace ErdosTuran

/-! #### 数值实例：`d = 3, l = 2` 的成员判定 -/

/-- `dDigit 3 4 0 = 1`（`4 = 11₃` 的个位）。 -/
example : dDigit 3 4 0 = 1 := by decide

/-- `dDigit 3 4 1 = 1`（`4 = 11₃` 的三位位）。 -/
example : dDigit 3 4 1 = 1 := by decide

/-- `dDigit 3 4 2 = 0`（`4 = 11₃` 的九位位为 0）。 -/
example : dDigit 3 4 2 = 0 := by decide

/-- `dDigit 3 9 2 = 1`（`9 = 100₃` 的九位位为 1）。 -/
example : dDigit 3 9 2 = 1 := by decide

/-- `4 ∈ X_{3,2}`：`4 = 11₃`，位置 `2·m`（`m ≥ 1`）的系数全为 0
    （`4 < 3² = 9`，故位 `≥ 2` 全零）。 -/
theorem sparseBlockD_3_2_4 : SparseBlockD 3 2 4 := by
  intro m hm
  refine dDigit_zero_of_lt (by omega) ?_
  have h2 : (2 : ℕ) ≤ 2 * m := by omega
  have h9 : (3 : ℕ) ^ 2 ≤ 3 ^ (2 * m) := Nat.pow_le_pow_right (by omega) h2
  omega

/-- `5 ∈ X_{3,2}`：`5 = 12₃`（位 0 = 1、位 1 = 2、位 ≥ 2 全零）。 -/
theorem sparseBlockD_3_2_5 : SparseBlockD 3 2 5 := by
  intro m hm
  refine dDigit_zero_of_lt (by omega) ?_
  have h2 : (2 : ℕ) ≤ 2 * m := by omega
  have h9 : (3 : ℕ) ^ 2 ≤ 3 ^ (2 * m) := Nat.pow_le_pow_right (by omega) h2
  omega

/-- `9 = 100₃ ∉ X_{3,2}`：位置 `2 = 2·1` 的系数为 1。 -/
example : ¬ SparseBlockD 3 2 9 := by
  intro h
  -- 注意：`h 1` 的类型为 `dDigit 3 9 (2 * 1) = 0`，须显式注解成
  -- `dDigit 3 9 2 = 0`（omega 对 application 内部的 `2 * 1` 不做化简，两式是不同原子）
  have h1 : dDigit 3 9 2 = 0 := h 1 (by omega)
  have h2 : dDigit 3 9 2 = 1 := by decide
  omega

/-! #### 支撑的数值决定 -/

/-- `S₃(4) = {0, 1}`（`4 = 11₃`）。 -/
example : dSupp 3 4 = {0, 1} := by decide

/-- `S₃(9) = {2}`（`9 = 100₃`）。 -/
example : dSupp 3 9 = {2} := by decide

/-- `S₃(0) = ∅`。 -/
example : dSupp 3 0 = ∅ := by
  ext i
  simp [dSupp, dDigit]

/-! #### 计数实例：精确界 `2 ≤ 2·1` -/

/-- 核心计数实例：`x = 4`、`y = 5`（`d = 3, l = 2`）时
    `|S₃(4) ∪ S₃(5)| = 2 ≤ 2·|S₃(9)| = 2·1`
    （`4 + 5 = 9 = 100₃`，支撑收缩为单个强制零位像 `{2}`）。 -/
example : (dSupp 3 4 ∪ dSupp 3 5).card ≤ 2 * (dSupp 3 9).card :=
  support_block_le_d (by omega) sparseBlockD_3_2_4 sparseBlockD_3_2_5 (by omega)

/-- 计数实例的数值核对：`|S₃(4) ∪ S₃(5)| = 2`。 -/
example : (dSupp 3 4 ∪ dSupp 3 5).card = 2 := by decide

/-- 计数实例的数值核对：`|S₃(9)| = 1`。 -/
example : (dSupp 3 9).card = 1 := by decide

/-! #### `d`-进 2-bounded 与集合层面的实例 -/

/-- `X_{d,l}` 的成员条件与 `SparseBlockDSet` 的联系。 -/
example {d l x : ℕ} (h : x ∈ SparseBlockDSet d l) : SparseBlockD d l x :=
  sparseBlockD_mem_iff.mp h

/-- `0` 属于每个 `X_{d,l}`。 -/
example (d l : ℕ) : 0 ∈ SparseBlockDSet d l :=
  zero_mem_SparseBlockDSet d l

/-- **`d`-进 2-bounded 的实例化**：由 `sparseBlockD_3_2_4` / `sparseBlockD_3_2_5`
    与 `support_block_le_d` 组装 `IsBoundedByD` 的单点验证框架
    （任何包含 `4` 与 `5` 的 `X_{3,2}` 子集对其和 `9` 满足精确界）。 -/
example {A : Set ℕ} (_h4 : (4 : ℕ) ∈ A) (_h5 : (5 : ℕ) ∈ A) :
    (dSupp 3 4 ∪ dSupp 3 5).card ≤ (fun k => 2 * k) (dSupp 3 9).card := by
  have h := support_block_le_d (d := 3) (l := 2) (by omega)
    sparseBlockD_3_2_4 sparseBlockD_3_2_5 (by omega)
  rw [Nat.mul_comm 2 (dSupp 3 9).card] at h
  exact h

end ErdosTuran

/-! #### 公理依赖核查（零 sorry、零自定义 axiom） -/

#print axioms ErdosTuran.div_add_div_add_carryD
#print axioms ErdosTuran.carryD_add_eq
#print axioms ErdosTuran.dDigit_all_zero
#print axioms ErdosTuran.dSupp_nonempty
#print axioms ErdosTuran.dcarry_terminal
#print axioms ErdosTuran.dcarry_no_bit
#print axioms ErdosTuran.carry_one_gives_bit_d
#print axioms ErdosTuran.support_block_gives_bit_d
#print axioms ErdosTuran.support_block_le_d
#print axioms ErdosTuran.sparseBlockD_isBoundedBy
#print axioms ErdosTuran.zero_mem_SparseBlockDSet
