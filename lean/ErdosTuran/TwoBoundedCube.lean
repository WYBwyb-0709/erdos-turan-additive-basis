import ErdosTuran.TwoBoundedPairs
import ErdosTuran.HilbertCube

set_option maxHeartbeats 1000000

/-!
# 2-bounded 基含任意大的 Hilbert 立方（Nešetřil–Serra 2008 Theorem 4.1）

NS 2008 综述 §4 的核心机制（逐字依据）：

> **Theorem 4.1.** Any 2–bounded base contains arbitrarily large Hilbert cubes.
>
> **Corollary 4.2 ([22]).** A 2–bounded additive basis verifies the ET conjecture.

NS 2008 §4 的证明把「同一个模式放在两个不同窗口」读出的两个值配成一对，
再把各对求和得到一个 Hilbert 立方。本文件把这一构造**从 NS 2004 的机器骨架中
直接导出**，不必重做 NS 2008 那套独立的超图 Ramsey 论证：

* `TwoBoundedPairs.lean` 的骨架给出 `s` 对 `(u j, v j)`（`j < s`），满足
  * `u j < v j`（同一非空模式 `β.1.2 (idx j)` 读自两个严格递增的窗口）；
  * `∀ σ : ℕ → Bool`，`S σ = ∑_j (if σ j then v j else u j) ∈ A`；
  * `σ ↦ S σ` 单射。
* 取 `h₀ = ∑_j u j`，`h j = v j - u j`，则
  `cubeElem h₀ h J = ∑_{j ∈ J} v j + ∑_{j ∉ J} u j = S (selVec J)`，
  于是 `HilbertCube A s h₀ h` 成立；单射性给出 `CubeNondegenerate h₀ h`。

这正是 NS 2008 §4 中「`a_i = Σ_j α_{⌈i/2⌉,j} 2^{z_i-l+j}`，`A' = {a_1,a_2}+{a_3,a_4}+⋯`，
`h_0 = a_1+a_3+⋯+a_{2k-1}`，`h_i = a_{2i}-a_{2i-1}`」在 Lean 中的对应物。

由此得到到 Erdős–Turán 结论的**第二条独立路线**：
`twoBounded_hilbertCube_unbounded : IsBoundedBy A f → ¬ IsBounded A`，
它不经过 NS 2004 Theorem 2 的 `repCount` 计数，而是直接用
`repCount_ge_two_pow_pred_of_hilbertCube`。

零 sorry、零自定义 axiom。
-/

namespace ErdosTuran

open scoped BigOperators
open Finset

/-! #### 由子集生成的选择向量

NS 2004 的骨架以 `σ : ℕ → Bool` 索引「每个位置取锚点真位还是假位」。
这里把 `Finset (Fin s)` 的子集 `J` 编码成这样的选择向量 `selVec s J`。 -/

/-- 由子集 `J ⊆ [0, s)` 生成的选择向量：`selVec s J n = true` 当且仅当
`n < s` 且 `⟨n, _⟩ ∈ J`。 -/
def selVec (s : ℕ) (J : Finset (Fin s)) : ℕ → Bool :=
  fun n => decide (n < s ∧ (∃ j : Fin s, j.val = n ∧ j ∈ J))

lemma selVec_eq_true_iff {s : ℕ} (J : Finset (Fin s)) (j : Fin s) :
    selVec s J (j : ℕ) = true ↔ j ∈ J := by
  rw [selVec, decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨j', hjval, hjmem⟩ := h.2
    have hjeq : j' = j := Fin.ext hjval
    rw [hjeq] at hjmem
    exact hjmem
  · intro hj
    exact ⟨j.isLt, ⟨j, rfl, hj⟩⟩

lemma selVec_inj {s : ℕ} {J₁ J₂ : Finset (Fin s)} (h : selVec s J₁ = selVec s J₂) :
    J₁ = J₂ := by
  ext j
  constructor
  · intro hj
    have h1 := selVec_eq_true_iff J₁ j
    have h2 := selVec_eq_true_iff J₂ j
    rw [h] at h1
    exact h2.mp (h1.mpr hj)
  · intro hj
    have h1 := selVec_eq_true_iff J₁ j
    have h3 := selVec_eq_true_iff J₂ j
    rw [← h] at h3
    exact h1.mp (h3.mpr hj)

/-! #### 求和拆分 -/

lemma sum_filter_v {s : ℕ} (v : Fin s → ℕ) (J : Finset (Fin s)) :
    (∑ j : Fin s, (if j ∈ J then v j else 0)) = J.sum v := by
  classical
  have hfilter : (Finset.univ : Finset (Fin s)).filter (fun j => j ∈ J) = J := by
    ext x
    simp
  rw [← Finset.sum_filter (fun j => j ∈ J) v, hfilter]

lemma sum_filter_u {s : ℕ} (u : Fin s → ℕ) (J : Finset (Fin s)) :
    (∑ j : Fin s, (if j ∈ J then 0 else u j)) = (Finset.univ \ J).sum u := by
  classical
  have hfilter : (Finset.univ : Finset (Fin s)).filter (fun j => j ∉ J) = Finset.univ \ J := by
    ext x
    simp
  have hpoint : ∀ j : Fin s, (if j ∈ J then 0 else u j) = (if j ∉ J then u j else 0) := by
    intro j
    by_cases hj : j ∈ J <;> simp [hj]
  rw [Finset.sum_congr rfl (fun j _ => hpoint j)]
  rw [← Finset.sum_filter (fun j => j ∉ J) u, hfilter]

/-- 选择向量求和 = 「在 `J` 中取 `v`」+「不在 `J` 中取 `u`」。 -/
lemma sum_selVec {s : ℕ} (u v : Fin s → ℕ) (J : Finset (Fin s)) :
    (∑ j : Fin s, if selVec s J (j : ℕ) then v j else u j)
      = J.sum v + (Finset.univ \ J).sum u := by
  classical
  have hpoint : ∀ j : Fin s,
      (if selVec s J (j : ℕ) then v j else u j) = (if j ∈ J then v j else u j) := by
    intro j
    have h1 := selVec_eq_true_iff J j
    by_cases hj : j ∈ J
    · have hb : selVec s J (j : ℕ) = true := h1.mpr hj
      simp [hb, hj]
    · have hb : selVec s J (j : ℕ) = false := by
        by_contra hc
        have htrue : selVec s J (j : ℕ) = true := Bool.eq_true_of_not_eq_false hc
        exact hj (h1.mp htrue)
      simp [hb, hj]
  have hsplit : (∑ j : Fin s, (if j ∈ J then v j else u j))
      = (∑ j : Fin s, (if j ∈ J then v j else 0))
        + (∑ j : Fin s, (if j ∈ J then 0 else u j)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by split <;> simp_all
  rw [Finset.sum_congr rfl (fun j _ => hpoint j)]
  rw [hsplit, sum_filter_v, sum_filter_u]

/-- **核心恒等式**：以 `h₀ = ∑_j u j` 为基点、`h j = v j - u j` 为步长的
Hilbert 立方，其第 `J` 个元素恰是选择向量 `selVec s J` 对应的和。 -/
lemma cubeElem_eq_sum_selVec {s : ℕ} (u v : Fin s → ℕ) (J : Finset (Fin s))
    (huv : ∀ j : Fin s, u j ≤ v j) :
    cubeElem (∑ j : Fin s, u j) (fun j => v j - u j) J
      = ∑ j : Fin s, if selVec s J (j : ℕ) then v j else u j := by
  classical
  have hsplit : (∑ j : Fin s, u j) = J.sum u + (Finset.univ \ J).sum u := by
    have hdisj : Disjoint J (Finset.univ \ J) := by
      rw [Finset.disjoint_left]
      intro x hxJ hx
      simp only [Finset.mem_sdiff] at hx
      exact hx.2 hxJ
    have hunion : J ∪ (Finset.univ \ J) = Finset.univ := by
      ext x
      simp
    have h1 : (∑ j : Fin s, u j) = (J ∪ (Finset.univ \ J)).sum u := by rw [hunion]
    exact h1.trans (Finset.sum_union hdisj)
  have hsub : ∀ j ∈ J, u j + (v j - u j) = v j := by
    intro j _
    exact Nat.add_sub_of_le (huv j)
  have hjoin : J.sum u + J.sum (fun j => v j - u j) = J.sum v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj => hsub j hj
  unfold cubeElem
  calc
    (∑ j : Fin s, u j) + J.sum (fun j => v j - u j)
        = (J.sum u + J.sum (fun j => v j - u j)) + (Finset.univ \ J).sum u := by
          rw [hsplit]
          omega
    _ = J.sum v + (Finset.univ \ J).sum u := by rw [hjoin]
    _ = ∑ j : Fin s, if selVec s J (j : ℕ) then v j else u j := (sum_selVec u v J).symm

/-! #### 主定理：2-bounded 基含任意大的 Hilbert 立方 -/

/-- **NS 2008 Theorem 4.1（形式化）**：若 `A` 以 `f` 为 2-bounded，则对每个 `N ≥ 2`
存在维数 `s`（满足 `N ≤ 2 s`）的非退化 Hilbert 立方 `H_s ⊆ A`。 -/
theorem twoBounded_hilbertCube {A : Set ℕ} {f : ℕ → ℕ} (h2f : IsBoundedBy A f)
    (N : ℕ) (hN : 2 ≤ N) :
    ∃ (s : ℕ) (h0 : ℕ) (h : Fin s → ℕ),
      N ≤ 2 * s ∧ HilbertCube A s h0 h ∧ CubeNondegenerate h0 h := by
  obtain ⟨t, s, u, v, m, hs_ge, hmem, hsum, hinj, huv⟩ :=
    twoBounded_pairs_exists h2f N hN (P := fun _ => A) (tag := fun _ => ())
      (by intro a ha; simpa using ha)
  refine ⟨s, ∑ j : Fin s, u j, fun j => v j - u j, hs_ge, ?_, ?_⟩
  · intro J
    have h1 := cubeElem_eq_sum_selVec u v J (fun j => le_of_lt (huv j))
    have h2 := hmem (selVec s J)
    rw [h1]
    exact h2
  · intro J₁ J₂ heq
    have h1 := cubeElem_eq_sum_selVec u v J₁ (fun j => le_of_lt (huv j))
    have h2 := cubeElem_eq_sum_selVec u v J₂ (fun j => le_of_lt (huv j))
    rw [h1, h2] at heq
    have h3 := hinj (selVec s J₁) (selVec s J₂) heq
    apply selVec_inj
    funext n
    by_cases hn : n < s
    · exact h3 ⟨n, hn⟩
    · have hb : selVec s J₁ n = false ∧ selVec s J₂ n = false := by
        constructor <;> simp [selVec, hn]
      exact hb.1.trans hb.2.symm

/-- **NS 2008 Corollary 4.2（第二条独立路线）**：2-bounded 加法基满足 Erdős–Turán 性质。

    这条路线不经过 NS 2004 Theorem 2 的 `repCount` 计数，而是直接用
    「非退化 Hilbert 立方 ⇒ `repCount` 无界」。 -/
theorem twoBounded_hilbertCube_unbounded {A : Set ℕ} {f : ℕ → ℕ} (h2f : IsBoundedBy A f) :
    ¬ IsBounded A := by
  rintro ⟨M, hM⟩
  obtain ⟨s, h0, h, hs_ge, hcube, hnd⟩ :=
    twoBounded_hilbertCube h2f (2 * M + 4) (by omega)
  have hs1 : 1 ≤ s := by omega
  have hlow := repCount_ge_two_pow_pred_of_hilbertCube A hs1 h0 h hcube hnd
  have hup := hM (cubeCenter h0 h)
  have hsp : M + 1 ≤ s - 1 := by omega
  have hbig : M < 2 ^ (s - 1) := by
    have hp : M + 1 < 2 ^ (M + 1) := Nat.lt_two_pow_self
    have hle : 2 ^ (M + 1) ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by omega) hsp
    omega
  omega

end ErdosTuran
