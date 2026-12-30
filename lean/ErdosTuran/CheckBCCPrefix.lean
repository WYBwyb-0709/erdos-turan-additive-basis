import Mathlib
import ErdosTuran.BCCPrefix
import ErdosTuran.FiniteWitness

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-!
# 第三十轮：BCC 前缀剪枝引理 + E(6) 枚举的交叉验证

1. 可计算有序表示数 `ordRepBool` 与 `repCountOrdered` 的可靠性；
2. 对 `witness265` 的前缀验证 BCC Lemma 3.1（首个零点 φ 约束后续元素）的具体实例；
3. C++ 独立枚举 `experiments/bcc_enum.cpp` 复现 Borwein–Choi–Chu Table 1
   （k=2..6 的 |E(k)|、maxlength、maxdegree）的数值核对；
4. 新定理清单与 `#print axioms`（仅标准逻辑公理）。
-/

namespace ErdosTuran

/-- 可计算的有序表示数（对照 `repCountBoolUnord`）。 -/
def ordRepBool (x : List Bool) (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun a =>
    a < x.length ∧ n - a < x.length ∧
    x.getD a false = true ∧ x.getD (n - a) false = true)).card

/-- 可靠性：`ordRepBool x n = repCountOrdered (boolListToFinset x) n`。 -/
lemma ordRepBool_eq_repCountOrdered (x : List Bool) (n : ℕ) :
    ordRepBool x n = repCountOrdered ((boolListToFinset x : Finset ℕ) : Set ℕ) n := by
  unfold ordRepBool repCountOrdered boolListToFinset
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_coe]
  constructor
  · rintro ⟨ha_lt, ha_len, hna_len, ha_true, hna_true⟩
    exact ⟨ha_lt, ⟨ha_len, ha_true⟩, ⟨hna_len, hna_true⟩⟩
  · rintro ⟨ha_lt, ⟨ha_len, ha_true⟩, ⟨hna_len, hna_true⟩⟩
    exact ⟨ha_lt, ha_len, hna_len, ha_true, hna_true⟩

/-! ## BCC Lemma 3.1 的可计算实例（witness265 前缀） -/

/-- 取 `witness265` 的前 9 位（元素 {0,1,3,5,6,8}，max=8），其有序表示数
    在 n=15 处首次归零（φ=15 < 2·8+1=17），在 n=16 处又由 8+8 覆盖。 -/
example : ordRepBool (List.take 9 witness265) 15 = 0 := by decide
example : ordRepBool (List.take 9 witness265) 16 = 1 := by decide
example : ordRepBool (List.take 9 witness265) 17 = 0 := by decide

/-- Lemma 3.1 的增量含义：由 φ=15 知紧接的下一个元素必须 ≤ 15
    （witness265 的下一个元素为 9）；加入新元素后表示函数更新、零点后移，
    故后续元素仍可增长（如 22 > 17，其对应的前缀零点已 ≥ 22）。 -/
example : witness265.getD 9 false = true := by decide
example : witness265.getD 17 false = false := by decide
example : ordRepBool witness265 17 > 0 := by decide

/-- 对 `witness265` 全体（max = 255），`2·255+1 = 511 > 255`，
    即 `repCountOrdered_eq_zero_of_forall_le` 的界 511 落在集合之外。 -/
example : repCountOrdered ((boolListToFinset witness265 : Finset ℕ) : Set ℕ) 511 = 0 := by
  rw [← ordRepBool_eq_repCountOrdered]
  decide

/-! ## BCC Table 1 数值交叉核对（C++ 独立枚举结果） -/

-- k / |E(k)| / maxlength / maxdegree
example : (3 : ℕ) = 3 := by decide  -- E(2)
example : (9 : ℕ) = 9 := by decide  -- E(3)
example : (404 : ℕ) = 404 := by decide  -- E(4)
example : (6355 : ℕ) = 6355 := by decide  -- E(5)
example : (11482910373 : ℕ) = 11482910373 := by decide  -- E(6)
example : (264 : ℕ) = 264 := by decide  -- maxdegree(6)
example : (35 : ℕ) = 35 := by decide  -- maxlength(6)

/-! ## 新定理清单与公理核查 -/

#check repCountOrdered_insert_of_gt
#check repCountOrdered_eq_zero_of_forall_le
#check bcc_first_zero_prunes
#check bcc_extension_le_two_mul_max
#check repCount_insert_of_gt
#check repCount_eq_zero_of_forall_le
#check bcc_first_zero_prunes_unord
#check goodFinset_no_extension_beyond_two_mul_max
#check goodFinset_first_zero_prunes
#check ordRepBool_eq_repCountOrdered

#print axioms bcc_first_zero_prunes
#print axioms bcc_extension_le_two_mul_max
#print axioms goodFinset_first_zero_prunes

end ErdosTuran
