import ErdosTuran.AdditiveBasis
import Mathlib.Data.Finset.Powerset
import Mathlib.Combinatorics.Colex

/-!
# Hilbert 立方与 Erdős–Turán 性质（M3 第一阶段）

按 Nešetřil–Serra 2008 综述 §4 的论证，提炼出与超图 Ramsey 解耦的纯初等核心：

若 `A ⊆ ℕ₀` 含任意维数的非退化 Hilbert 立方
`H_k = { h₀ + ∑_{i∈J} h_i : J ⊆ [0,k) }`（非退化指 `J ↦ h₀ + ∑_{i∈J} h_i` 单射），
则 `A` 的表示函数无界，从而 `A` 满足 Erdős–Turán 性质。

具体地，令 `n = 2h₀ + ∑_{i<k} h_i`。值集合 `V = { cubeElem h₀ h J : J ⊆ univ }`
在 `v ↦ n - v` 下封闭（J 与补集配对），故 `V` 的每个元素都给出一个有序表示，
于是 `|V| ≤ R_A(n) ≤ 2·r_A(n)`。非退化时 `|V| = 2^k`，故 `r_A(n) ≥ 2^(k-1)`。

本文件零 sorry、零自定义 axiom；后续 M3 只需用有限 k-子集超图 Ramsey 证明
2-bounded 基含任意大非退化 Hilbert 立方，即可自动接入本文件的 `hilbertCube_unbounded`。
-/

namespace ErdosTuran

/-- Hilbert 立方中由指标子集 `J` 确定的元素：`h₀ + ∑_{i∈J} h_i`。 -/
def cubeElem (h0 : ℕ) {k : ℕ} (h : Fin k → ℕ) (J : Finset (Fin k)) : ℕ :=
  h0 + J.sum h

/-- `A` 含维数 `k`、基点 `h₀`、步长 `h` 的 Hilbert 立方。 -/
def HilbertCube (A : Set ℕ) (k : ℕ) (h0 : ℕ) (h : Fin k → ℕ) : Prop :=
  ∀ J : Finset (Fin k), cubeElem h0 h J ∈ A

/-- 非退化：不同指标子集给出不同立方元素（等价于 `|H_k| = 2^k`）。 -/
def CubeNondegenerate {k : ℕ} (h0 : ℕ) (h : Fin k → ℕ) : Prop :=
  ∀ J₁ J₂ : Finset (Fin k), cubeElem h0 h J₁ = cubeElem h0 h J₂ → J₁ = J₂

/-- Hilbert 立方的值集合 `V`。 -/
def cubeValues (h0 : ℕ) {k : ℕ} (h : Fin k → ℕ) : Finset ℕ :=
  (Finset.univ.powerset : Finset (Finset (Fin k))).image (cubeElem h0 h)

/-- Hilbert 立方的中心整数 `n = 2h₀ + ∑_{i<k} h_i`，使 `n = v + (n - v)` 对立方中每个 `v` 成立。 -/
def cubeCenter (h0 : ℕ) {k : ℕ} (h : Fin k → ℕ) : ℕ :=
  2 * h0 + Finset.univ.sum h

/-! #### 补集配对等式 -/

lemma cubeElem_compl_sum {k : ℕ} (h : Fin k → ℕ) (J : Finset (Fin k)) :
    J.sum h + (Finset.univ \ J).sum h = Finset.univ.sum h := by
  have hdisj : Disjoint J (Finset.univ \ J) := by
    rw [Finset.disjoint_left]
    intro x hxJ hx
    simp only [Finset.mem_sdiff] at hx
    exact hx.2 hxJ
  have hunion : J ∪ (Finset.univ \ J) = Finset.univ := by
    ext x
    simp
  rw [← Finset.sum_union hdisj, hunion]

lemma cubeElem_add_compl (h0 : ℕ) {k : ℕ} (h : Fin k → ℕ) (J : Finset (Fin k)) :
    cubeElem h0 h J + cubeElem h0 h (Finset.univ \ J) = cubeCenter h0 h := by
  unfold cubeElem cubeCenter
  have hs := cubeElem_compl_sum h J
  omega

/-- 补集仍在幂集中。 -/
lemma compl_mem_powerset {k : ℕ} (J : Finset (Fin k)) :
    Finset.univ \ J ∈ (Finset.univ.powerset : Finset (Finset (Fin k))) := by
  simp

/-! #### 值集合封闭性与表示数下界 -/

lemma cubeValues_subset_of_hilbertCube (A : Set ℕ) (k : ℕ) (h0 : ℕ) (h : Fin k → ℕ)
    (hC : HilbertCube A k h0 h) :
    ∀ v ∈ cubeValues h0 h, v ∈ A := by
  intro v hv
  simp only [cubeValues, Finset.mem_image] at hv
  rcases hv with ⟨J, hJ, rfl⟩
  exact hC J

lemma cubeValues_compl_closed (h0 : ℕ) {k : ℕ} (h : Fin k → ℕ) :
    ∀ v ∈ cubeValues h0 h, cubeCenter h0 h - v ∈ cubeValues h0 h := by
  intro v hv
  simp only [cubeValues, Finset.mem_image] at hv
  rcases hv with ⟨J, hJ, rfl⟩
  simp only [cubeValues, Finset.mem_image]
  refine ⟨Finset.univ \ J, compl_mem_powerset J, ?_⟩
  have heq := cubeElem_add_compl h0 h J
  unfold cubeElem at heq ⊢
  omega

/-- 核心引理：`|V| ≤ R_A(cubeCenter)`，即值集合的每个元素都是一个有序表示的首项。 -/
lemma cubeValues_card_le_ordered (A : Set ℕ) (k : ℕ) (h0 : ℕ) (h : Fin k → ℕ)
    (hC : HilbertCube A k h0 h) :
    (cubeValues h0 h).card ≤ repCountOrdered A (cubeCenter h0 h) := by
  unfold repCountOrdered
  apply Finset.card_le_card
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_range]
  have hvA : v ∈ A := cubeValues_subset_of_hilbertCube A k h0 h hC v hv
  have hvcomp : cubeCenter h0 h - v ∈ cubeValues h0 h := cubeValues_compl_closed h0 h v hv
  have hvcompA : cubeCenter h0 h - v ∈ A :=
    cubeValues_subset_of_hilbertCube A k h0 h hC (cubeCenter h0 h - v) hvcomp
  have hvle : v ≤ cubeCenter h0 h := by
    simp only [cubeValues, Finset.mem_image] at hv
    rcases hv with ⟨J, hJ, rfl⟩
    unfold cubeElem cubeCenter
    have hs := cubeElem_compl_sum h J
    omega
  exact ⟨by omega, hvA, hvcompA⟩

/-- 无序表示下界：`|V| ≤ 2·r_A(cubeCenter)`。 -/
lemma cubeValues_card_le_two_mul_repCount (A : Set ℕ) (k : ℕ) (h0 : ℕ) (h : Fin k → ℕ)
    (hC : HilbertCube A k h0 h) :
    (cubeValues h0 h).card ≤ 2 * repCount A (cubeCenter h0 h) :=
  (cubeValues_card_le_ordered A k h0 h hC).trans
    (repCountOrdered_le_two_mul_repCount A (cubeCenter h0 h))

/-- 值集合基数恒不超过 `2^k`。 -/
lemma cubeValues_card_le_two_pow {k : ℕ} (h0 : ℕ) (h : Fin k → ℕ) :
    (cubeValues h0 h).card ≤ 2 ^ k := by
  unfold cubeValues
  calc
    ((Finset.univ.powerset : Finset (Finset (Fin k))).image (cubeElem h0 h)).card
        ≤ (Finset.univ.powerset : Finset (Finset (Fin k))).card := Finset.card_image_le
    _ = 2 ^ k := by simp

/-- 非退化立方的值集合基数恰为 `2^k`。 -/
lemma cubeValues_card_eq_two_pow {k : ℕ} (h0 : ℕ) (h : Fin k → ℕ)
    (hnd : CubeNondegenerate h0 h) :
    (cubeValues h0 h).card = 2 ^ k := by
  unfold cubeValues at ⊢
  unfold CubeNondegenerate at hnd
  rw [Finset.card_image_of_injective]
  · simp
  · intro J₁ J₂ heq
    exact hnd J₁ J₂ heq

/-- 非退化 Hilbert 立方给出的逐点表示下界：`r_A(cubeCenter) ≥ 2^(k-1)`（k ≥ 1）。 -/
lemma repCount_ge_two_pow_pred_of_hilbertCube (A : Set ℕ) {k : ℕ} (hk : 1 ≤ k)
    (h0 : ℕ) (h : Fin k → ℕ) (hC : HilbertCube A k h0 h)
    (hnd : CubeNondegenerate h0 h) :
    2 ^ (k - 1) ≤ repCount A (cubeCenter h0 h) := by
  have hcard := cubeValues_card_le_two_mul_repCount A k h0 h hC
  rw [cubeValues_card_eq_two_pow h0 h hnd] at hcard
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    simp [Nat.pow_succ, Nat.mul_comm]
  rw [hpow] at hcard
  omega

/-- **结构性定理**：若 `A` 含任意维数的非退化 Hilbert 立方，则 `¬ IsBounded A`。
    这是 Nešetřil–Serra Corollary 4.2 的纯初等后半段，不依赖超图 Ramsey。 -/
theorem hilbertCube_unbounded (A : Set ℕ)
    (hCubes : ∀ k : ℕ, ∃ h0 : ℕ, ∃ h : Fin k → ℕ,
      HilbertCube A k h0 h ∧ CubeNondegenerate h0 h) :
    ¬ IsBounded A := by
  rintro ⟨M, hM⟩
  let k := M + 2
  have hk : 1 ≤ k := by omega
  obtain ⟨h0, h, hcube, hnd⟩ := hCubes k
  have hlow := repCount_ge_two_pow_pred_of_hilbertCube A hk h0 h hcube hnd
  have hup := hM (cubeCenter h0 h)
  have hbig : M < 2 ^ (k - 1) := by
    dsimp [k]
    have hp : M + 1 < 2 ^ (M + 1) := Nat.lt_two_pow_self
    omega
  omega

/-- 二进制支撑唯一性（由 `Finset.equivBitIndices` 给出）：`J ↦ ∑_{i∈J} 2^i` 单射。 -/
lemma pow_two_sum_injective {k : ℕ} :
    Function.Injective (fun J : Finset (Fin k) => J.sum (fun i => 2 ^ (i : ℕ))) := by
  let emb : Fin k ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  intro J₁ J₂ heq
  have hmap : J₁.map emb = J₂.map emb := by
    apply Finset.equivBitIndices.symm.injective
    rw [Finset.equivBitIndices_symm_apply, Finset.equivBitIndices_symm_apply]
    simpa [emb, Finset.sum_map] using heq
  exact Finset.map_injective emb hmap

/-- 健全性检验：`Set.univ` 含任意维数的非退化 Hilbert 立方（取 `h₀=0, h_i=2^i`）。
    由 `hilbertCube_unbounded` 可重新推出 `univ_isBasis_and_unbounded` 的无界性。 -/
lemma univ_has_hilbertCubes :
    ∀ k : ℕ, ∃ h0 : ℕ, ∃ h : Fin k → ℕ,
      HilbertCube (Set.univ : Set ℕ) k h0 h ∧ CubeNondegenerate h0 h := by
  intro k
  refine ⟨0, fun i => 2 ^ (i : ℕ), ?_, ?_⟩
  · intro J
    exact Set.mem_univ _
  · intro J₁ J₂ heq
    apply pow_two_sum_injective
    simpa [cubeElem] using heq

end ErdosTuran
