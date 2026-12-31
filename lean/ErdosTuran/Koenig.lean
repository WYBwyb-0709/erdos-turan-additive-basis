import ErdosTuran.AdditiveBasis
import Mathlib.Order.KonigLemma
import Mathlib.Data.Set.Card

noncomputable section
open Classical
set_option linter.style.haveILetI false

/-!
# D1 有限归约的机器检验（Kőnig 无穷引理）

本文件把 `proof_attempts.md` 的 D1 归约从"论证草稿"升级为**经 Lean 编译检验的定理**。
核心工具是 mathlib 的 `exists_seq_forall_proj_of_forall_finite`（逆向系统的 Kőnig 引理，
`Mathlib/Order/KonigLemma.lean`）。

## 逻辑地位（务必阅读）

- 本归约是**已知结果**（Nathanson / 紧致性接口，见 `literature.md`），本文件是独立形式化，
  **不是新数学**，也**不证明猜想**。
- 主定理 `erdos_turan_additive_basis` 依然是 `sorry`；本文件只证明"猜想成立 ⟺ ∀M∃N 的有限命题"
  中"无穷 ⟹ 有限"方向的逆否命题，即若对每个 M 都存在一致有界的有限覆盖，
  则存在有界基（猜想为假）。
- 有限命题本身在 M≥3 时计算不可行（见 `experiments/`），故归约不直接给出证明。
- 定义域仍是 ℕ₀，表示函数仍是 `repCount`（无序）。
-/

namespace ErdosTuran

/-- 若两个集合在 [0,n] 上一致，则 repCount 相同。
    原因：表示 n 的任一 a 满足 a ≤ n 且 n-a ≤ n，故只用到 [0,n] 内的成员资格。 -/
lemma repCount_congr_on {A B : Set ℕ} {n : ℕ}
    (h : ∀ a ≤ n, (a ∈ A) = (a ∈ B)) : repCount A n = repCount B n := by
  unfold repCount
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨har, haA, hnaA, hale⟩
    have ha_le_n : a ≤ n := Nat.lt_succ_iff.mp har
    have hna_le_n : n - a ≤ n := Nat.sub_le _ _
    refine ⟨har, ?_, ?_, hale⟩
    · rw [← h a ha_le_n]
      exact haA
    · rw [← h (n - a) hna_le_n]
      exact hnaA
  · rintro ⟨har, haB, hnaB, hale⟩
    have ha_le_n : a ≤ n := Nat.lt_succ_iff.mp har
    have hna_le_n : n - a ≤ n := Nat.sub_le _ _
    refine ⟨har, ?_, ?_, hale⟩
    · rw [h a ha_le_n]
      exact haB
    · rw [h (n - a) hna_le_n]
      exact hnaB

/-- 有限 0-1 串 s : Fin (N+1) → Bool 对应的集合 A_s = {a ≤ N | s(a)=true}。 -/
def setOfBits (N : ℕ) (s : Fin (N + 1) → Bool) : Set ℕ :=
  {a | ∃ h : a ≤ N, s ⟨a, Nat.lt_succ_iff.mpr h⟩ = true}

/-- 截断：把长度 j+1 的串限制为长度 i+1（i ≤ j）。 -/
def truncBits {i j : ℕ} (hij : i ≤ j) (s : Fin (j + 1) → Bool) : Fin (i + 1) → Bool :=
  fun a => s ⟨a.val, by omega⟩

/-- 有限集 A ⊆ [0,N] 的"好"性质：覆盖 [0,N] 且所有表示数 ≤ M。
    这是 D1 归约的有限命题，也是 E1 搜索的判据。 -/
def GoodFinset (M : ℕ) (N : ℕ) (A : Finset ℕ) : Prop :=
  (∀ a ∈ A, a ≤ N) ∧
  (∀ n ≤ N, 1 ≤ repCount (↑A : Set ℕ) n ∧ repCount (↑A : Set ℕ) n ≤ M)

/-- bit 串版本的"好"性质。 -/
def GoodBits (M : ℕ) (N : ℕ) (s : Fin (N + 1) → Bool) : Prop :=
  ∀ n ≤ N, 1 ≤ repCount (setOfBits N s) n ∧ repCount (setOfBits N s) n ≤ M

/-- 把 Finset 编码为 bit 串时，对应的集合恰为原 Finset。 -/
lemma setOfBits_of_finset {N : ℕ} (A : Finset ℕ) (hA : ∀ a ∈ A, a ≤ N) :
    setOfBits N (fun a : Fin (N + 1) => decide (a.val ∈ A)) = (↑A : Set ℕ) := by
  ext a
  constructor
  · rintro ⟨ha_le, hval⟩
    simp only [decide_eq_true_eq] at hval
    exact hval
  · intro haA
    refine ⟨hA a haA, ?_⟩
    simp only [decide_eq_true_eq]
    exact haA

/-- **D1 有限归约（机器检验）**：若对每个 N 存在 A_N ⊆ [0,N] 覆盖 [0,N]
    且所有表示数 ≤ M，则存在全局基 B 使所有表示数 ≤ M。
    因此该假设直接否定猜想。 -/
theorem finiteReduction_to_bounded_basis (M : ℕ)
    (h : ∀ N : ℕ, ∃ A : Finset ℕ, GoodFinset M N A) :
    ∃ B : Set ℕ, IsBasis B ∧ ∀ n, repCount B n ≤ M := by
  let α : ℕ → Type := fun i => {s : Fin (i + 1) → Bool // GoodBits M i s}
  haveI : Finite (α 0) := by infer_instance
  haveI : ∀ i : ℕ, Nonempty (α i) := by
    intro i
    rcases h i with ⟨A, hA⟩
    let s : Fin (i + 1) → Bool := fun a => decide (a.val ∈ A)
    refine ⟨⟨s, ?_⟩⟩
    intro n hn
    rw [setOfBits_of_finset A hA.1]
    exact hA.2 n hn
  let π : {i j : ℕ} → (hij : i ≤ j) → α j → α i := fun {i j} hij s =>
    ⟨truncBits hij s.val, by
      intro n hn
      have hagree : ∀ a ≤ n,
          (a ∈ setOfBits i (truncBits hij s.val)) = (a ∈ setOfBits j s.val) := by
        intro a ha
        have hai : a ≤ i := le_trans ha hn
        apply propext
        constructor
        · rintro ⟨ha_le_i, hval⟩
          refine ⟨le_trans ha_le_i hij, ?_⟩
          simpa [truncBits] using hval
        · rintro ⟨ha_le_j, hval⟩
          refine ⟨hai, ?_⟩
          simpa [truncBits] using hval
      rw [repCount_congr_on hagree]
      exact s.property n (le_trans hn hij)
    ⟩
  have hpi_refl : ∀ ⦃i⦄ (a : α i), π rfl.le a = a := by
    intro i a
    apply Subtype.ext
    funext x
    simp [π, truncBits]
  have hpi_trans : ∀ ⦃i j k⦄ (hij : i ≤ j) (hjk : j ≤ k) (a : α k),
      π hij (π hjk a) = π (hij.trans hjk) a := by
    intro i j k hij hjk a
    apply Subtype.ext
    funext x
    simp [π, truncBits]
  have hpi_fin : ∀ i (a : α i), {b : α (i + 1) | π (Nat.le_add_right i 1) b = a}.Finite := by
    intro i a
    exact Set.toFinite _
  obtain ⟨f, hf⟩ :=
    exists_seq_forall_proj_of_forall_finite (α := α) π hpi_refl hpi_trans hpi_fin
  let B : Set ℕ := {a | (f a).val ⟨a, Nat.lt_succ_self a⟩ = true}
  have hBagree : ∀ i, ∀ a ≤ i, (a ∈ B) = (a ∈ setOfBits i (f i).val) := by
    intro i a hai
    apply propext
    constructor
    · intro hb
      refine ⟨hai, ?_⟩
      have heq : (f i).val ⟨a, by omega⟩ = (f a).val ⟨a, Nat.lt_succ_self a⟩ := by
        have hc := hf hai
        have := congrArg (fun s : α a => s.val ⟨a, Nat.lt_succ_self a⟩) hc
        simpa [π, truncBits] using this
      rw [heq]
      exact hb
    · rintro ⟨_, hval⟩
      have heq : (f i).val ⟨a, by omega⟩ = (f a).val ⟨a, Nat.lt_succ_self a⟩ := by
        have hc := hf hai
        have := congrArg (fun s : α a => s.val ⟨a, Nat.lt_succ_self a⟩) hc
        simpa [π, truncBits] using this
      change (f a).val ⟨a, Nat.lt_succ_self a⟩ = true
      exact heq ▸ hval
  refine ⟨B, ?_, ?_⟩
  · intro n
    have hcongr : repCount B n = repCount (setOfBits n (f n).val) n :=
      repCount_congr_on (fun a ha => hBagree n a ha)
    rw [hcongr]
    exact (f n).property n le_rfl |>.1
  · intro n
    have hcongr : repCount B n = repCount (setOfBits n (f n).val) n :=
      repCount_congr_on (fun a ha => hBagree n a ha)
    rw [hcongr]
    exact (f n).property n le_rfl |>.2

/-- D1 归约的逆否形式：若猜想对每个渐近基成立，则对每个 M 存在有限阈值 N(M)，
    使任何覆盖 [0,N] 的有限集必有某点表示数 > M。
    即：猜想的证明可以归约为证明一个有限可判定命题（对每个 M）。 -/
theorem erdos_turan_implies_finite_threshold
    (hconj : ∀ A : Set ℕ, IsAsymptoticBasis A → ¬ IsBounded A)
    (M : ℕ) : ∃ N : ℕ, ∀ A : Finset ℕ, GoodFinset M N A → False := by
  by_contra hno
  have hno' : ∀ N : ℕ, ∃ A : Finset ℕ, GoodFinset M N A := by
    intro N
    by_contra hN
    apply hno
    refine ⟨N, ?_⟩
    intro A hA
    exact hN ⟨A, hA⟩
  obtain ⟨B, hBbasis, hBbdd⟩ := finiteReduction_to_bounded_basis M hno'
  exact hconj B ⟨0, fun n _ => hBbasis n⟩ ⟨M, hBbdd⟩

/-- 另一方向：若存在有界渐近基（猜想为假），则存在 M 使对每个 N 都有 GoodFinset M N。
    构造：先把渐近基扩成全局基 B（asymptotic_basis_bounded_to_basis），
    再对每个 N 取 F_N = B ∩ [0,N]；因表示 n≤N 的元素必 ≤N，故 r_{F_N}(n)=r_B(n)。 -/
lemma bounded_basis_to_finite_hypothesis (A : Set ℕ) (hAsym : IsAsymptoticBasis A)
    (hBdd : IsBounded A) : ∃ M : ℕ, ∀ N : ℕ, ∃ F : Finset ℕ, GoodFinset M N F := by
  obtain ⟨B, hBbasis, M, hM⟩ := asymptotic_basis_bounded_to_basis A hAsym hBdd
  refine ⟨M, ?_⟩
  intro N
  let F : Finset ℕ := (Finset.range (N + 1)).filter (fun a => a ∈ B)
  refine ⟨F, ?_⟩
  constructor
  · intro a ha
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
  · intro n hn
    have hcongr : repCount (↑F : Set ℕ) n = repCount B n := by
      apply repCount_congr_on
      intro a ha_le_n
      apply propext
      constructor
      · intro haF
        exact (Finset.mem_filter.mp haF).2
      · intro haB
        refine Finset.mem_filter.mpr ⟨?_, haB⟩
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans ha_le_n hn))
    rw [hcongr]
    exact ⟨hBbasis n, hM n⟩

/-- **D1 完整等价（机器检验）**：Erdős–Turán 猜想成立
    ⟺ 对每个 M 都存在有限阈值 N(M)，使任何覆盖 [0,N] 的有限集都有某点表示数 > M。
    这是把无穷问题精确归约为 ∀M∃N 的有限可判定命题。 -/
theorem conjecture_iff_finite_threshold :
    (∀ A : Set ℕ, IsAsymptoticBasis A → ¬ IsBounded A) ↔
    (∀ M : ℕ, ∃ N : ℕ, ∀ F : Finset ℕ, GoodFinset M N F → False) := by
  constructor
  · intro hconj M
    exact erdos_turan_implies_finite_threshold hconj M
  · intro hfin A hAsym hBdd
    obtain ⟨M, hM⟩ := bounded_basis_to_finite_hypothesis A hAsym hBdd
    obtain ⟨N, hN⟩ := hfin M
    obtain ⟨F, hF⟩ := hM N
    exact hN F hF

end ErdosTuran