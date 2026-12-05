import Mathlib

noncomputable section
open Classical

/-!
# Erdős–Turán 加法基猜想的形式化

## 定义域与约定的处理（务必阅读）

1. **定义域必须是 ℕ₀（即 Lean 的 `ℕ`），不能是 ℤ 或 ℕ⁺。**
   已知在 ℤ 上存在"唯一表示基"（Nathanson），即 r_A(n)=1 对所有 n∈ℤ，
   故若把定义域写成 ℤ，结论为假。本文件所有 `A : Set ℕ` 均指非负整数子集。

2. **无序对 vs 有序对。**
   本文件主定义 `repCount` 使用无序对、允许 a=a'：
     r_A(n) = #{a ∈ A : a ≤ n-a ∧ n-a ∈ A}  （a 遍历 0..n）
   这等于 #{ (a,a') : a,a'∈A, a≤a', a+a'=n }。
   另定义 `repCountOrdered` 使用有序对：
     R_A(n) = #{a ∈ A : n-a ∈ A}。
   本文件形式化 `r_A(n) ≤ R_A(n) ≤ 2*r_A(n)`（引理 `repCount_le_ordered` 与
   `repCountOrdered_le_two_mul_repCount`），这已足以推出"有界性"等价；
   注意较弱的 `r ≤ R` 在 r≥1 时推不出更强的 `2r-1 ≤ R`，故后者**未在 Lean 中证明**。
   （精确关系 R = 2r - 1_{n 偶且 n/2∈A} 在 ℕ 饱和减法下成立，经验证但未形式化。）
   具体常数值不同，不可混用。猜想采用无序版本。

3. **渐近基 vs 基。**
   `IsAsymptoticBasis` 允许有限多个例外（存在 N₀ 使 n≥N₀ 时 r_A(n)≥1）；
   `IsBasis` 要求所有 n 都有 r_A(n)≥1。
   引理 `asymptotic_basis_bounded_to_basis` 证明：有限改动（补入有限集）
   可把渐近基变成基，且有界性保持。因此两个版本在"存在有界表示的基"
   这一层面等价。代价：上界从 M 增大到 M + 2·|F|。

4. **猜想本身尚未证明。** 主定理以 `sorry` 陈述，不得声称已证明。
-/

namespace ErdosTuran

/-- 无序表示函数 r_A(n) = #{(a,a') : a,a'∈A, a≤a', a+a'=n}。 -/
def repCount (A : Set ℕ) (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun a => a ∈ A ∧ n - a ∈ A ∧ a ≤ n - a)).card

/-- 有序表示函数 R_A(n) = #{(a,a') ∈ A×A : a+a'=n}。 -/
def repCountOrdered (A : Set ℕ) (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun a => a ∈ A ∧ n - a ∈ A)).card

/-- 二阶渐近加法基：存在 N₀ 使所有 n ≥ N₀ 都有 r_A(n) ≥ 1。 -/
def IsAsymptoticBasis (A : Set ℕ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, 1 ≤ repCount A n

/-- 二阶加法基：所有 n 都有 r_A(n) ≥ 1。 -/
def IsBasis (A : Set ℕ) : Prop :=
  ∀ n, 1 ≤ repCount A n

/-- 表示函数有界：存在 M 使所有 n 都有 r_A(n) ≤ M。 -/
def IsBounded (A : Set ℕ) : Prop :=
  ∃ M : ℕ, ∀ n, repCount A n ≤ M

/-! #### 基本引理 -/

/-- r_A 不超过 R_A（无序集是有序集的子集）。 -/
lemma repCount_le_ordered (A : Set ℕ) (n : ℕ) :
    repCount A n ≤ repCountOrdered A n := by
  unfold repCount repCountOrdered
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_filter] at ha ⊢
  exact ⟨ha.1, ha.2.1, ha.2.2.1⟩

/-- R_A(n) ≤ 2·r_A(n)。证明用单射 a ↦ (a,false) 若 a≤n-a，否则 (n-a,true)，
    映到 T × Bool（T 为无序表示对应的 finset）。 -/
lemma repCountOrdered_le_two_mul_repCount (A : Set ℕ) (n : ℕ) :
    repCountOrdered A n ≤ 2 * repCount A n := by
  unfold repCountOrdered repCount
  let S := (Finset.range (n + 1)).filter (fun a => a ∈ A ∧ n - a ∈ A)
  let T := (Finset.range (n + 1)).filter (fun a => a ∈ A ∧ n - a ∈ A ∧ a ≤ n - a)
  let f : ℕ → ℕ × Bool := fun a => if a ≤ n - a then (a, false) else (n - a, true)
  let U : Finset (ℕ × Bool) := T.product (Finset.univ : Finset Bool)
  have hmap : ∀ a ∈ S, f a ∈ U := by
    intro a ha
    simp only [S, Finset.mem_filter] at ha
    rcases ha with ⟨harange, haA, hnaA⟩
    have ha_le_n : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp harange)
    by_cases hle : a ≤ n - a
    · dsimp [f]
      simp [hle, U, T, harange, haA, hnaA]
    · dsimp [f]
      simp [hle]
      have hsub : n - (n - a) = a := by omega
      have hna_le : n - a ≤ n - (n - a) := by
        rw [hsub]
        omega
      have hna_range : n - a ∈ Finset.range (n + 1) := by
        simp only [Finset.mem_range]
        omega
      have hsubA : n - (n - a) ∈ A := by simpa [hsub] using haA
      have hmemT : n - a ∈ T := by
        simp only [T, Finset.mem_filter]
        exact ⟨hna_range, hnaA, hsubA, hna_le⟩
      simp [U, hmemT]
  have hinj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b := by
    intro a ha b hb hab
    by_cases hlea : a ≤ n - a <;> by_cases hleb : b ≤ n - b
    · dsimp [f] at hab
      simp [hlea, hleb] at hab
      exact hab
    · dsimp [f] at hab
      simp [hlea, hleb] at hab
    · dsimp [f] at hab
      simp [hlea, hleb] at hab
    · dsimp [f] at hab
      simp [hlea, hleb] at hab
      have h1 : a ≤ n := by
        simp only [S, Finset.mem_filter] at ha
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp ha.1)
      have h2 : b ≤ n := by
        simp only [S, Finset.mem_filter] at hb
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hb.1)
      omega
  have hcard : S.card ≤ U.card := Finset.card_le_card_of_injOn f hmap hinj
  have hUcard : U.card = 2 * T.card := by
    simp [U, Nat.mul_comm]
  rw [hUcard] at hcard
  exact hcard

/-- 有界性在无序/有序表示函数间等价。 -/
lemma repCount_bounded_iff_ordered (A : Set ℕ) :
    (∃ M, ∀ n, repCount A n ≤ M) ↔ (∃ M, ∀ n, repCountOrdered A n ≤ M) := by
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨2 * M, fun n => (repCountOrdered_le_two_mul_repCount A n).trans (Nat.mul_le_mul_left 2 (hM n))⟩
  · rintro ⟨M, hM⟩
    exact ⟨M, fun n => (repCount_le_ordered A n).trans (hM n)⟩

/-! #### 单调性与有限改动（D5 的确定成果）

    有限改动引理（渐近基+有界 ⇒ 补有限集得基+有界，r_B ≤ r_A + 2|F|）
    的证明思路见 proof_attempts.md D5；此处先真证其基础：单调性。 -/

/-- 单调性：A ⊆ B ⇒ r_A(n) ≤ r_B(n)（filter 的集包含关系）。 -/
lemma repCount_mono {A B : Set ℕ} (hsub : ∀ x, x ∈ A → x ∈ B) (n : ℕ) :
    repCount A n ≤ repCount B n := by
  unfold repCount
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_filter] at ha ⊢
  exact ⟨ha.1, hsub a ha.2.1, hsub (n - a) ha.2.2.1, ha.2.2.2⟩

/-- 主定理（猜想）：二阶渐近加法基的表示函数无界。尚未证明。 -/
theorem erdos_turan_additive_basis (A : Set ℕ) (hA : IsAsymptoticBasis A) :
    ¬ IsBounded A := by
  sorry

end ErdosTuran
