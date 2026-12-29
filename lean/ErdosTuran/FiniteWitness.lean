import Mathlib
import ErdosTuran.AdditiveBasis
import ErdosTuran.Koenig

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-!
# 第29轮：König 有限接口的显式大见证与内核真证

`Koenig.lean` 已把 Erdős–Turán 猜想精确归约为
  `∀ M, ∃ N, ∀ F, GoodFinset M N F → False`（`conjecture_iff_finite_threshold`），
其中 `GoodFinset M N F` 表示 `F ⊆ [0,N]`、`[0,N] ⊆ F+F` 且 `∀ n ≤ N, r_F(n) ≤ M`。
因此证明某个具体 N 上 `GoodFinset 3 N F` 可行，即给出有限阈值 N(3) 的**严格下界**
  `N(3) > N`（因为阈值必须使所有 F 都不满足 GoodFinset）。

本轮把 M=3 的前沿从文献记载的 Grekos 计算终点 233、以及本仓库 SaT 扫描的 265，
以 **Lean 内核 `decide` 真证**形式接入：
1. `repCountBoolUnord` / `goodBitsBool`：完全可计算的无序表示判定器；
2. `goodBitsBool_true_imp_GoodFinset`：可靠性（布尔真 ⇒ `GoodFinset`）；
3. `witness265`：35 个元素的显式有限集，内核真证 `GoodFinset 3 265`；
4. `finite_threshold_3_gt_265`：对接 `conjecture_iff_finite_threshold` 的下界推论。

零额外公理（仅 propext/Classical.choice/Quot.sound，全程内核 decide 归约，无 native_decide 原生编译信任），主定理仍是唯一 sorry。
-/

namespace ErdosTuran

/-- 布尔表的 true 位集合（限 [0, x.length)）。 -/
def boolListToFinset (x : List Bool) : Finset ℕ :=
  (Finset.range x.length).filter (fun a => x.getD a false = true)

/-- 可计算的无序表示数：只枚举 a ≤ n/2（即 a ≤ n−a）。 -/
def repCountBoolUnord (x : List Bool) (n : ℕ) : ℕ :=
  ((Finset.range (n / 2 + 1)).filter (fun a =>
    a < x.length ∧ n - a < x.length ∧
    x.getD a false = true ∧ x.getD (n - a) false = true)).card

/-- 可靠性核心：`repCountBoolUnord x n = repCount (boolListToFinset x) n`。 -/
lemma repCountBoolUnord_eq_repCount (x : List Bool) (n : ℕ) :
    repCountBoolUnord x n = repCount ((boolListToFinset x : Finset ℕ) : Set ℕ) n := by
  unfold repCountBoolUnord repCount boolListToFinset
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_coe]
  constructor
  · rintro ⟨ha_half, ha_len, hna_len, ha_true, hna_true⟩
    have ha_le_n : a ≤ n := by omega
    have ha_le_sub : a ≤ n - a := by omega
    exact ⟨Nat.lt_succ_of_le ha_le_n, ⟨ha_len, ha_true⟩, ⟨hna_len, hna_true⟩, ha_le_sub⟩
  · rintro ⟨ha_le_n, ⟨ha_len, ha_true⟩, ⟨hna_len, hna_true⟩, ha_le_sub⟩
    exact ⟨by omega, ha_len, hna_len, ha_true, hna_true⟩

/-- 可计算的 `GoodFinset` 判据：对每个 n ≤ N 检查 1 ≤ r ≤ M。 -/
def goodBitsBool (M N : ℕ) (x : List Bool) : Bool :=
  (List.range (N + 1)).all (fun n =>
    decide (1 ≤ repCountBoolUnord x n ∧ repCountBoolUnord x n ≤ M))

/-- 可靠性：若可计算判据为真，则对应 Finset 满足 `GoodFinset M N`。 -/
lemma goodBitsBool_true_imp_GoodFinset {M N : ℕ} {x : List Bool}
    (hxlen : x.length = N + 1) (hgood : goodBitsBool M N x = true) :
    GoodFinset M N (boolListToFinset x) := by
  constructor
  · intro a ha
    simp only [boolListToFinset, Finset.mem_filter, Finset.mem_range] at ha
    rw [hxlen] at ha
    exact Nat.lt_succ_iff.mp ha.1
  · intro n hn
    have hall : ∀ m ∈ List.range (N + 1),
        decide (1 ≤ repCountBoolUnord x m ∧ repCountBoolUnord x m ≤ M) = true := by
      intro m hm
      have := List.all_eq_true.mp hgood m hm
      exact this
    have hnmem : n ∈ List.range (N + 1) := by
      simp only [List.mem_range]
      omega
    have hb := hall n hnmem
    simp only [decide_eq_true_eq] at hb
    simpa only [repCountBoolUnord_eq_repCount] using hb

/-! ## M = 3 的显式有限接口见证（N = 265） -/

/-- CaDiCaL153 独立求解得到、并经 Python 独立复核的无序有限接口见证：
    35 个元素，覆盖 [0,265] 且 ∀ n ≤ 265, 1 ≤ r_A(n) ≤ 3。 -/
def witness265 : List Bool := [
  true, true, false, true, false, true, true, false, true, true, false, true,
  false, false, false, false, true, false, false, false, false, false, true, false,
  false, true, true, false, false, false, false, false, false, false, false, false,
  false, false, true, false, true, false, false, false, false, false, false, false,
  true, false, false, false, false, false, false, true, false, false, false, false,
  false, false, false, false, false, false, true, false, true, false, false, false,
  false, false, false, false, false, false, false, false, false, false, true, false,
  false, false, false, false, false, true, false, true, false, false, false, false,
  false, false, false, false, false, true, false, false, false, false, false, false,
  false, false, false, false, false, true, false, false, false, false, false, false,
  false, false, true, false, false, false, false, false, false, false, false, false,
  false, false, false, false, false, true, false, false, false, false, false, false,
  false, false, false, false, false, true, false, false, false, false, false, false,
  false, false, false, false, false, true, false, false, false, false, false, false,
  false, false, false, false, false, true, false, false, false, false, false, false,
  false, false, false, false, false, true, false, false, false, false, false, false,
  false, false, false, false, false, true, false, false, false, false, false, false,
  false, false, false, false, false, true, false, false, false, false, false, false,
  false, false, false, false, false, true, false, false, false, false, false, false,
  false, false, false, true, false, false, false, false, false, false, false, false,
  false, false, false, true, false, false, false, false, false, false, false, false,
  false, false, false, true, false, false, false, false, false, false, false, false,
  false, false
]

/-- 内核真证：判定器在 witness265 上返回 true。 -/
example : goodBitsBool 3 265 witness265 = true := by decide

/-- 内核真证：witness265 的长度为 266。 -/
example : witness265.length = 266 := by decide

/-- **M=3 有限接口直到 N=265 可行的 Lean 内核真证**（零额外公理，纯内核 decide 归约）。 -/
theorem goodFinset_three_265 :
    ∃ F : Finset ℕ, GoodFinset 3 265 F := by
  refine ⟨boolListToFinset witness265, ?_⟩
  exact goodBitsBool_true_imp_GoodFinset (by decide) (by decide)

/-- 对接 `conjecture_iff_finite_threshold`：M=3 的有限阈值必须严格大于 265。 -/
theorem finite_threshold_three_gt_265 :
    ¬ (∀ F : Finset ℕ, GoodFinset 3 265 F → False) := by
  obtain ⟨F, hF⟩ := goodFinset_three_265
  intro h
  exact h F hF

end ErdosTuran
