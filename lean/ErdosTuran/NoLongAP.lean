import ErdosTuran.AdditiveBasis
import Mathlib.Tactic.Linarith

noncomputable section
open Classical
set_option linter.style.haveILetI false

/-!
# D6 局部结构：有界表示函数禁止长等差数列

主定理对象的**局部结构刻画**（此前仓库只有"取值结构"与"全局稀疏"）：

> 若 A 的（无序）表示数全局有界 by M，则 A 不含长度 2M+1 的等差数列
> a, a+d, ..., a+2Md（公差 d≥1）。

证明是纯初等的计数：取 n = 2a + 2Md。等差链的前 2M+1 项给出
M+1 个**无序**表示 (a+id, a+(2M-i)d)，i=0..M（因 i ≤ M ⟹ a+id ≤ a+(2M-i)d）。
这 M+1 个第一分量互不相同（d≥1），故 r_A(n) ≥ M+1，与 r_A(n) ≤ M 矛盾。

同理 2M+1 个**有序**表示给出 R_A(n) ≥ 2M+1，与 R≤2r 一致。

## 逻辑地位
- 经典初等计数的独立形式化，**非新数学**，**不证明/证伪** Erdős–Turán 猜想。
- 它给出"有界表示"的局部必要条件：A 中任意等差链长度 ≤ 2M（故 A 不可能
  包含任意长的等差结构）。这是主定理对象上此前未覆盖的结构维度。
- 主定理 `erdos_turan_additive_basis` 仍是唯一 sorry；本文件零 sorry、零 axiom。
-/

namespace ErdosTuran

/-- 有序版本：等差链给出 R_A(2a+2Md) ≥ 2M+1。
    锚点 i ↦ a+i*d（i=0..2M）互不相同（d≥1），且 n-(a+i*d)=a+(2M-i)*d ∈ A。 -/
lemma ap_ordered_repCount_lower {A : Set ℕ} {a d M : ℕ}
    (hd : 1 ≤ d) (hchain : ∀ i ≤ 2 * M, a + i * d ∈ A) :
    2 * M + 1 ≤ repCountOrdered A (2 * a + 2 * M * d) := by
  let n := 2 * a + 2 * M * d
  let S : Finset ℕ := (Finset.range (2 * M + 1)).image (fun i => a + i * d)
  have hdpos : 0 < d := by omega
  have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
    intro i j hij
    have hmul : i * d = j * d := Nat.add_left_cancel hij
    exact Nat.mul_right_cancel hdpos hmul
  have hScard : S.card = 2 * M + 1 := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hSsub : S ⊆ (Finset.range (n + 1)).filter (fun x => x ∈ A ∧ n - x ∈ A) := by
    intro x hx
    simp only [S, Finset.mem_image, Finset.mem_range] at hx
    rcases hx with ⟨i, hi, rfl⟩
    have hi2M : i ≤ 2 * M := by omega
    have hmul : (2 * M - i) * d + i * d = (2 * M) * d := by
      rw [← Nat.add_mul]
      have hc : 2 * M - i + i = 2 * M := Nat.sub_add_cancel hi2M
      rw [hc]
    have hsum : (a + i * d) + (a + (2 * M - i) * d) = n := by
      dsimp [n]
      nlinarith [hmul]
    have hsub : n - (a + i * d) = a + (2 * M - i) * d := by
      apply Nat.sub_eq_of_eq_add
      dsimp [n]
      nlinarith [hmul]
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_, ?_⟩
    · rw [← hsum]
      omega
    · exact hchain i hi2M
    · rw [hsub]
      exact hchain (2 * M - i) (by omega)
  unfold repCountOrdered
  calc
    2 * M + 1 = S.card := hScard.symm
    _ ≤ ((Finset.range (n + 1)).filter (fun x => x ∈ A ∧ n - x ∈ A)).card :=
      Finset.card_le_card hSsub

/-- 无序版本：等差链给出 r_A(2a+2Md) ≥ M+1。
    锚点 i ↦ a+i*d（i=0..M）满足 a+i*d ≤ a+(2M-i)*d，故为无序表示。 -/
lemma ap_repCount_lower {A : Set ℕ} {a d M : ℕ}
    (hd : 1 ≤ d) (hchain : ∀ i ≤ 2 * M, a + i * d ∈ A) :
    M + 1 ≤ repCount A (2 * a + 2 * M * d) := by
  let n := 2 * a + 2 * M * d
  let S : Finset ℕ := (Finset.range (M + 1)).image (fun i => a + i * d)
  have hdpos : 0 < d := by omega
  have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
    intro i j hij
    have hmul : i * d = j * d := Nat.add_left_cancel hij
    exact Nat.mul_right_cancel hdpos hmul
  have hScard : S.card = M + 1 := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hSsub : S ⊆ (Finset.range (n + 1)).filter
      (fun x => x ∈ A ∧ n - x ∈ A ∧ x ≤ n - x) := by
    intro x hx
    simp only [S, Finset.mem_image, Finset.mem_range] at hx
    rcases hx with ⟨i, hi, rfl⟩
    have hiM : i ≤ M := by omega
    have hi2M : i ≤ 2 * M := by omega
    have hmul : (2 * M - i) * d + i * d = (2 * M) * d := by
      rw [← Nat.add_mul]
      have hc : 2 * M - i + i = 2 * M := Nat.sub_add_cancel hi2M
      rw [hc]
    have hsum : (a + i * d) + (a + (2 * M - i) * d) = n := by
      dsimp [n]
      nlinarith [hmul]
    have hsub : n - (a + i * d) = a + (2 * M - i) * d := by
      apply Nat.sub_eq_of_eq_add
      dsimp [n]
      nlinarith [hmul]
    have hle : a + i * d ≤ a + (2 * M - i) * d := by
      have hiLe : i ≤ 2 * M - i := by omega
      exact Nat.add_le_add_left (Nat.mul_le_mul_right d hiLe) a
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hsum]
      omega
    · exact hchain i hi2M
    · rw [hsub]
      exact hchain (2 * M - i) (by omega)
    · rw [hsub]
      exact hle
  unfold repCount
  calc
    M + 1 = S.card := hScard.symm
    _ ≤ ((Finset.range (n + 1)).filter
          (fun x => x ∈ A ∧ n - x ∈ A ∧ x ≤ n - x)).card :=
      Finset.card_le_card hSsub

/-- **主结果**：若 repCount 全局有界 by M，则不存在长度 2M+1（公差 ≥1）的等差数列含于 A。 -/
theorem bounded_repCount_no_long_ap {A : Set ℕ} {M : ℕ}
    (hM : ∀ n, repCount A n ≤ M) :
    ¬ ∃ a d : ℕ, 1 ≤ d ∧ ∀ i ≤ 2 * M, a + i * d ∈ A := by
  rintro ⟨a, d, hd, hchain⟩
  have hlo := ap_repCount_lower (A := A) (a := a) (d := d) (M := M) hd hchain
  have hhi := hM (2 * a + 2 * M * d)
  omega

/-- 公差为 1 的特例：不含长度 2M+1 的连续整数块。 -/
theorem bounded_repCount_no_long_run {A : Set ℕ} {M : ℕ}
    (hM : ∀ n, repCount A n ≤ M) :
    ¬ ∃ a : ℕ, ∀ i ≤ 2 * M, a + i ∈ A := by
  intro h
  rcases h with ⟨a, hchain⟩
  apply bounded_repCount_no_long_ap hM
  refine ⟨a, 1, by omega, ?_⟩
  intro i hi
  simpa using hchain i hi

/-- IsBounded 版本：有界表示 ⟹ 存在统一链长上界 L=2M，使任何长度 >L 的等差数列
    （公差 ≥1）都不能完全落入 A。 -/
theorem isBounded_no_long_ap {A : Set ℕ} (hA : IsBounded A) :
    ∃ L : ℕ, ∀ a d : ℕ, 1 ≤ d → ¬ (∀ i ≤ L, a + i * d ∈ A) := by
  rcases hA with ⟨M, hM⟩
  refine ⟨2 * M, ?_⟩
  intro a d hd hchain
  exact bounded_repCount_no_long_ap hM ⟨a, d, hd, hchain⟩

/-- 逆否形式：若 A 含任意长的等差数列，则 A 的表示函数无界。 -/
theorem arbitrarily_long_ap_not_bounded {A : Set ℕ}
    (h : ∀ L : ℕ, ∃ a d : ℕ, 1 ≤ d ∧ ∀ i ≤ L, a + i * d ∈ A) :
    ¬ IsBounded A := by
  intro hB
  rcases hB with ⟨M, hM⟩
  have hchain := h (2 * M)
  rcases hchain with ⟨a, d, hd, hmem⟩
  exact bounded_repCount_no_long_ap hM ⟨a, d, hd, hmem⟩

/-- 定量提取：含长度 2M+1 等差链 ⟹ 某点表示数 ≥ M+1。 -/
theorem long_ap_forces_large_repCount {A : Set ℕ} {a d M : ℕ}
    (hd : 1 ≤ d) (hchain : ∀ i ≤ 2 * M, a + i * d ∈ A) :
    ∃ n, M + 1 ≤ repCount A n :=
  ⟨2 * a + 2 * M * d, ap_repCount_lower hd hchain⟩

end ErdosTuran