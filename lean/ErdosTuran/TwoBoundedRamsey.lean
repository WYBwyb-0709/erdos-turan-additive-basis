import ErdosTuran.TwoBoundedColor

/-!
# 2-bounded 基的 Ramsey 抽取基础（M3 第七阶段 A）

本文件为 Nešetřil–Serra 2004 Theorem 2（`d = 2, h = 2`）的完整形式化准备基础构件：

* `sum_orderEmb`：按 `orderEmbOfFin` 的升序枚举展开 `Finset.sum`；
* `finiteRamsey_fintype`：任意有限颜色类型（`Fintype α`）的有限超图 Ramsey 定理；
* `card_filter_lt_orderEmbOfFin` 及其逆 `orderEmbOfFin_eq_of_card_filter_lt`：
  用“严格小于某元素的元素个数”刻画升序排名；
* `telescope_gap`：严格递增列的相邻差望远镜求和。

零 sorry、零自定义 axiom。
-/

namespace ErdosTuran

open scoped BigOperators
open Finset

/-- 按 `orderEmbOfFin` 的升序枚举展开求和。 -/
lemma sum_orderEmb {α : Type*} [LinearOrder α] [DecidableEq α] (s : Finset α) {k : ℕ}
    (h : s.card = k) (f : α → ℕ) :
    s.sum f = ∑ i : Fin k, f (s.orderEmbOfFin h i) := by
  have hh := Finset.sum_map (Finset.univ : Finset (Fin k)) (s.orderEmbOfFin h).toEmbedding f
  rw [Finset.map_orderEmbOfFin_univ] at hh
  exact hh

/-- 任意有限颜色类型的超图 Ramsey 定理（由 `finiteRamsey_general` 经颜色重标号得到）。 -/
theorem finiteRamsey_fintype (k : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (n : ℕ) :
    ∃ L : ℕ, ∀ C : Finset (Fin L) → α,
      ∃ Z : Finset (Fin L), Z.card = n ∧
        ∀ U ∈ kSubsets L k, U ⊆ Z → ∀ V ∈ kSubsets L k, V ⊆ Z → C U = C V := by
  obtain ⟨L, hL⟩ := finiteRamsey_general k (Fintype.card α) n
  let e := Fintype.equivFin α
  refine ⟨L, ?_⟩
  intro C
  obtain ⟨Z, hZcard, hZhom⟩ := hL (fun U => e (C U))
  exact ⟨Z, hZcard, fun U hU hUZ V hV hVZ => e.injective (hZhom U hU hUZ V hV hVZ)⟩

/-- 升序枚举的第 `i` 个元素之前恰有 `i` 个元素。 -/
lemma card_filter_lt_orderEmbOfFin {α : Type*} [LinearOrder α] [DecidableEq α]
    (U : Finset α) {k : ℕ} (h : U.card = k) (i : Fin k) :
    (U.filter (fun x => x < U.orderEmbOfFin h i)).card = (i : ℕ) := by
  have hset : U.filter (fun x => x < U.orderEmbOfFin h i) =
      (Finset.univ.filter (fun j : Fin k => j < i)).image (U.orderEmbOfFin h) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      have hxrange : x ∈ Set.range (U.orderEmbOfFin h) := by
        rw [Finset.range_orderEmbOfFin]; exact hx.1
      obtain ⟨j, rfl⟩ := hxrange
      exact ⟨j, (U.orderEmbOfFin h).lt_iff_lt.mp hx.2, rfl⟩
    · rintro ⟨j, hjlt, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem U h j, (U.orderEmbOfFin h).lt_iff_lt.mpr hjlt⟩
  rw [hset, Finset.card_image_of_injective _ (U.orderEmbOfFin h).injective]
  have : (Finset.univ.filter (fun j : Fin k => j < i)) = Finset.Iio i := by
    ext x; simp
  rw [this]; simp

/-- 若 `U` 中有 `q`，且 `U` 中严格小于 `q` 的元素恰有 `j` 个，则 `q` 是 `U` 的第 `j` 个元素。 -/
lemma orderEmbOfFin_eq_of_card_filter_lt {α : Type*} [LinearOrder α] [DecidableEq α]
    (U : Finset α) {k : ℕ} (h : U.card = k) {q : α} (hq : q ∈ U) {j : ℕ}
    (hj : (U.filter (fun x => x < q)).card = j) (hj' : j < k) :
    U.orderEmbOfFin h ⟨j, hj'⟩ = q := by
  have hqrange : q ∈ Set.range (U.orderEmbOfFin h) := by
    rw [Finset.range_orderEmbOfFin]; exact hq
  obtain ⟨i, hi⟩ := hqrange
  have hval : (U.filter (fun x => x < U.orderEmbOfFin h i)).card = j := by
    rw [hi]; exact hj
  have hthis := card_filter_lt_orderEmbOfFin U h i
  rw [hthis] at hval
  have hieq : i = ⟨j, hj'⟩ := Fin.ext hval
  rw [← hi, hieq]

/-- 严格递增列的数值下界（有界版本）：若 `a` 在 `< t` 上严格递增，则 `t ≤ a t`。 -/
lemma le_self_of_strictMono {a : ℕ → ℕ} :
    ∀ t : ℕ, (∀ u, u < t → a u < a (u + 1)) → t ≤ a t := by
  intro t
  induction t with
  | zero => intro _; exact Nat.zero_le _
  | succ t ih =>
      intro ha
      have h1 := ih (fun u hu => ha u (by omega))
      have h2 := ha t (Nat.lt_succ_self t)
      omega

/-- 相邻差望远镜求和（有界版本）：
    `a 0 + ∑_{u=1}^{t} (a u - a (u-1) - 1) = a t - t`。 -/
lemma telescope_gap {a : ℕ → ℕ} :
    ∀ t : ℕ, (∀ u, u < t → a u < a (u + 1)) →
      a 0 + ∑ u ∈ Finset.Ico 1 (t + 1), (a u - a (u - 1) - 1) = a t - t := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
      intro ha
      have hIco : Finset.Ico 1 (t + 2) = insert (t + 1) (Finset.Ico 1 (t + 1)) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hIco, Finset.sum_insert (by simp)]
      have hih := ih (fun u hu => ha u (by omega))
      have h1 := le_self_of_strictMono t (fun u hu => ha u (by omega))
      have h2 := ha t (Nat.lt_succ_self t)
      simp only [Nat.add_sub_cancel]
      omega

end ErdosTuran
