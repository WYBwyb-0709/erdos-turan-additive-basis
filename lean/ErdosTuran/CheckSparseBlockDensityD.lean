import ErdosTuran.SparseBlockDensityD

/-!
# 核验：`d`-进密度精确计数（`SparseBlockDensityD`）

`d = 3, l = 2` 的数值实例与公理核查。零 sorry、零自定义 axiom。
-/

open ErdosTuran

/-! #### 数值实例：`d = 3`、`l = 2` -/

-- `4 = 11₃ < 3² = 9` 与 `5 = 12₃ < 9`：小于 `d^l` 的数自动是成员
example : SparseBlockD 3 2 4 := sparseBlockD_of_lt (by omega) (by omega) (by decide)
example : SparseBlockD 3 2 5 := sparseBlockD_of_lt (by omega) (by omega) (by decide)

-- `9 = 100₃`：强制零位 `2 = 2·1` 的系数为 `1`，不是成员
example : ¬ SparseBlockD 3 2 9 := by
  intro h
  have h2 : dDigit 3 9 2 = 1 := by decide
  have h3 : dDigit 3 9 (2 * 1) = 0 := h 1 (by omega)
  rw [show (2:ℕ) * 1 = 2 from rfl] at h3
  omega

-- 成员的第 2 位系数为 0（对照）
example : dDigit 3 4 2 = 0 := by decide
example : dDigit 3 5 2 = 0 := by decide

/-! #### 密度等式的数值特例 -/

-- `k = 0`：`|X_{3,2} ∩ [0,1)| = 3^{0−⌊(0−1)/2⌋} = 1`
open Classical in
example : ((Finset.range (3 ^ 0)).filter (fun x => SparseBlockD 3 2 x)).card = 1 := by
  have h := sparseBlockD_density (d := 3) (l := 2) (by omega) (by omega) 0
  rw [h]
  have hexp : (0:ℕ) - (0 - 1) / 2 = 0 := by omega
  rw [hexp, Nat.pow_zero]

-- `k = 1`：`|X_{3,2} ∩ [0,3)| = 3^{1−0} = 3`（位 0 自由，系数 0/1/2 各一）
open Classical in
example : ((Finset.range (3 ^ 1)).filter (fun x => SparseBlockD 3 2 x)).card = 3 := by
  have h := sparseBlockD_density (d := 3) (l := 2) (by omega) (by omega) 1
  rw [h]
  have hexp : (1:ℕ) - (1 - 1) / 2 = 1 := by omega
  rw [hexp]
  decide

-- `k = 2`：`|X_{3,2} ∩ [0,9)| = 3^{2−0} = 9`（位 0,1 自由）
open Classical in
example : ((Finset.range (3 ^ 2)).filter (fun x => SparseBlockD 3 2 x)).card = 9 := by
  have h := sparseBlockD_density (d := 3) (l := 2) (by omega) (by omega) 2
  rw [h]
  have hexp : (2:ℕ) - (2 - 1) / 2 = 2 := by omega
  rw [hexp]
  decide

-- `k = 3`：`|X_{3,2} ∩ [0,27)| = 3^{3−⌊2/3⌋} = 3^2 = 9`（位 0,1 自由、位 2 强制零）
open Classical in
example : ((Finset.range (3 ^ 3)).filter (fun x => SparseBlockD 3 2 x)).card = 9 := by
  have h := sparseBlockD_density (d := 3) (l := 2) (by omega) (by omega) 3
  rw [h]
  have hexp : (3:ℕ) - (3 - 1) / 2 = 2 := by omega
  rw [hexp]
  decide

-- `k = 4`：`|X_{3,2} ∩ [0,81)| = 3^{4−1} = 27`（位 0,1,3 自由、位 2 强制零）
open Classical in
example : ((Finset.range (3 ^ 4)).filter (fun x => SparseBlockD 3 2 x)).card = 27 := by
  have h := sparseBlockD_density (d := 3) (l := 2) (by omega) (by omega) 4
  rw [h]
  have hexp : (4:ℕ) - (4 - 1) / 2 = 3 := by omega
  rw [hexp]
  decide

/-! #### 公理核查 -/

#print axioms sparseBlockD_density
#print axioms sparseBlockD_of_lt
#print axioms dDigit_add_d_pow_of_ne
#print axioms div_mul_add_lt
#print axioms div_mul_cancel
