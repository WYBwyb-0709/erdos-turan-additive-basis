import ErdosTuran.Koenig
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ENat.Basic

noncomputable section
open Classical
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

/-!
# Grekos–Haddad–Helou–Pihko (2003), Lemma 3.15：有限基的元素数下界

论文 §3 的 Lemma 3.15 断言：若 P 是 [0,x] 的基（[0,x] ⊆ P+P），则
  |P| ≥ (√(8x+9) − 1)/2.
等价的无根号形式是 8x+9 ≤ (2|P|+1)²，或 x+1 ≤ |P|(|P|+1)/2。

## 证明结构（纯有限组合，零外部输入）

1. 无序和集 S(F) = {a+b : a,b∈F, a≤b}，其 card ≤ 无序对数 T(F) = #{(a,b)∈F²: a≤b}。
2. 覆盖 [0,x] ⇒ range(x+1) ⊆ S(F)，故 x+1 ≤ |S(F)| ≤ |T(F)|。
3. 对换 (a,b)↦(b,a) 是 T(F) 与 {(a,b):b≤a} 的双射；二者并为 F×F、交为对角，
   对角 card ≤ |F|；故 2|T(F)| ≤ |F|² + |F|。
4. 合并得 2x+2 ≤ |F|²+|F|，展开即 8x+9 ≤ (2|F|+1)²。
5. 在 ℝ 中用 Real.sqrt_le_iff 取平方根，得论文的根号形式。

## 逻辑地位

这是文献已知结果，本文件是独立形式化，非新数学，不证明/证伪 Erdős–Turán 猜想。
所有声明均为真证（零 sorry、零 axiom）。
-/

namespace ErdosTuran

/-- 无序和集：S(F) = {a+b : a,b∈F, a≤b}。 -/
def sumsetUnord (F : Finset ℕ) : Finset ℕ :=
  ((F.product F).filter (fun p : ℕ × ℕ => p.1 ≤ p.2)).image (fun p : ℕ × ℕ => p.1 + p.2)

/-- 无序对数集：T(F) = {(a,b)∈F² : a≤b}。 -/
def unordPairs (F : Finset ℕ) : Finset (ℕ × ℕ) :=
  (F.product F).filter (fun p : ℕ × ℕ => p.1 ≤ p.2)

/-- 从 GoodFinset 提取覆盖前提（供两个下界版本复用）。 -/
lemma goodFinset_cover {M N : ℕ} {A : Finset ℕ} (hA : GoodFinset M N A) :
    ∀ n ≤ N, ∃ a ∈ A, ∃ b ∈ A, a + b = n := by
  intro n hn
  have hrep : 1 ≤ repCount (↑A : Set ℕ) n := (hA.2 n hn).1
  unfold repCount at hrep
  rw [Nat.succ_le_iff] at hrep
  rw [Finset.card_pos] at hrep
  rcases hrep with ⟨a, ha⟩
  simp only [Finset.mem_filter, Finset.mem_range] at ha
  rcases ha with ⟨har, haA, hnaA, hale⟩
  refine ⟨a, haA, n - a, hnaA, ?_⟩
  have ha_le_n : a ≤ n := Nat.lt_succ_iff.mp har
  omega

/-- |S(F)| ≤ |T(F)|（image 不增 card）。 -/
lemma card_sumsetUnord_le (F : Finset ℕ) : (sumsetUnord F).card ≤ (unordPairs F).card := by
  unfold sumsetUnord unordPairs
  exact Finset.card_image_le

/-- 覆盖 [0,x] ⇒ range(x+1) ⊆ S(F)。 -/
lemma range_subset_sumsetUnord {F : Finset ℕ} {x : ℕ}
    (hF : ∀ n ≤ x, ∃ a ∈ F, ∃ b ∈ F, a + b = n) :
    Finset.range (x + 1) ⊆ sumsetUnord F := by
  intro n hn
  have hnle : n ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rcases hF n hnle with ⟨a, ha, b, hb, hab⟩
  unfold sumsetUnord
  apply Finset.mem_image.mpr
  by_cases hle : a ≤ b
  · refine ⟨(a, b), ?_, ?_⟩
    · simp [unordPairs, ha, hb, hle]
    · simpa [hab]
  · refine ⟨(b, a), ?_, ?_⟩
    · simp [unordPairs, ha, hb, le_of_not_ge hle]
    · simpa [Nat.add_comm, hab]

/-- 对换 (a,b)↦(b,a) 把 T(F) 映到 {(a,b)∈F²:b≤a}（记为 U）。 -/
private lemma swap_mem_upper {F : Finset ℕ} {p : ℕ × ℕ} (hp : p ∈ unordPairs F) :
    (p.2, p.1) ∈ (F.product F).filter (fun q : ℕ × ℕ => q.2 ≤ q.1) := by
  have hmem : p.1 ∈ F ∧ p.2 ∈ F := by
    unfold unordPairs at hp
    simp at hp
    simpa using hp.1
  have hle : p.1 ≤ p.2 := by
    unfold unordPairs at hp
    have hpf := Finset.mem_filter.mp hp
    exact hpf.2
  simp only [Finset.mem_filter]
  exact ⟨by simpa using hmem.symm, hle⟩

/-- 对换在 T(F) 上是单射。 -/
private lemma swap_inj_on_unord {p q : ℕ × ℕ}
    (h : (p.2, p.1) = (q.2, q.1)) : p = q := by
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  simp at h
  exact Prod.ext h.2 h.1

/-- 2·|T(F)| ≤ |F|² + |F|。
    证明：T 与 U 对换等势；T∪U=F×F，T∩U=对角；对角 card≤|F|。 -/
lemma two_mul_card_unordPairs_le (F : Finset ℕ) :
    2 * (unordPairs F).card ≤ F.card * F.card + F.card := by
  let T := unordPairs F
  let U := (F.product F).filter (fun p : ℕ × ℕ => p.2 ≤ p.1)
  let D := (F.product F).filter (fun p : ℕ × ℕ => p.1 = p.2)
  have hTU : T.card ≤ U.card := by
    exact Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => (p.2, p.1))
      (by intro p hp; exact swap_mem_upper hp)
      (by intro p hp q hq h; exact swap_inj_on_unord h)
  have hUT : U.card ≤ T.card := by
    exact Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => (p.2, p.1))
      (by
        intro p hp
        simp [U] at hp
        simp [T, unordPairs]
        exact ⟨hp.1.symm, hp.2⟩)
      (by intro p hp q hq h; exact swap_inj_on_unord h)
  have hTUeq : T.card = U.card := le_antisymm hTU hUT
  have hUnion : T ∪ U = F.product F := by
    ext p
    simp only [T, U, unordPairs, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      rcases h with h | h
      · exact h.1
      · exact h.1
    · intro hp
      rcases le_total p.1 p.2 with hle | hle
      · exact Or.inl ⟨hp, hle⟩
      · exact Or.inr ⟨hp, hle⟩
  have hInter : T ∩ U = D := by
    ext p
    simp only [T, U, D, unordPairs, Finset.mem_inter, Finset.mem_filter]
    constructor
    · intro h
      exact ⟨h.1.1, le_antisymm h.1.2 h.2.2⟩
    · intro h
      exact ⟨⟨h.1, le_of_eq h.2⟩, ⟨h.1, le_of_eq h.2.symm⟩⟩
  have hDcard : D.card ≤ F.card := by
    refine Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.1) ?_ ?_
    · intro p hp
      simp [D] at hp
      exact hp.1.1
    · intro p hp q hq h
      simp [D] at hp hq
      apply Prod.ext
      · exact h
      · rw [← hp.2, ← hq.2]
        exact h
  have hcard : T.card + U.card = (F.product F).card + D.card := by
    rw [← Finset.card_union_add_card_inter T U, hUnion, hInter]
  calc
    2 * T.card = T.card + U.card := by omega
    _ = (F.product F).card + D.card := hcard
    _ = F.card * F.card + D.card := by simp [Finset.card_product]
    _ ≤ F.card * F.card + F.card := Nat.add_le_add_left hDcard _

/-- **Lemma 3.15（无根号版）**：覆盖 [0,x] ⇒ 8x+9 ≤ (2|F|+1)²。 -/
lemma card_lower_sq {F : Finset ℕ} {x : ℕ}
    (hF : ∀ n ≤ x, ∃ a ∈ F, ∃ b ∈ F, a + b = n) :
    8 * x + 9 ≤ (2 * F.card + 1) ^ 2 := by
  have hleS : (Finset.range (x + 1)).card ≤ (sumsetUnord F).card :=
    Finset.card_le_card (range_subset_sumsetUnord hF)
  rw [Finset.card_range] at hleS
  have hleT : x + 1 ≤ (unordPairs F).card := hleS.trans (card_sumsetUnord_le F)
  have h2T := two_mul_card_unordPairs_le F
  have hmain : 2 * x + 2 ≤ F.card * F.card + F.card := by omega
  nlinarith

/-- **Lemma 3.15（根号版，论文原表述）**：
    覆盖 [0,x] ⇒ (√(8x+9) − 1)/2 ≤ |F|（实数）。 -/
lemma card_lower_sqrt {F : Finset ℕ} {x : ℕ}
    (hF : ∀ n ≤ x, ∃ a ∈ F, ∃ b ∈ F, a + b = n) :
    (Real.sqrt (8 * x + 9 : ℝ) - 1) / 2 ≤ (F.card : ℝ) := by
  have hnat := card_lower_sq hF
  have hreal : (8 * x + 9 : ℝ) ≤ ((2 * F.card + 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast hnat
  have hnonneg : (0 : ℝ) ≤ ((2 * F.card + 1 : ℕ) : ℝ) := by positivity
  have hsqrt : Real.sqrt (8 * x + 9 : ℝ) ≤ ((2 * F.card + 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨hnonneg, hreal⟩
  norm_num at hsqrt ⊢
  nlinarith

/-- 对接 GoodFinset（无序覆盖）：GoodFinset M N A ⇒ 无根号下界。 -/
lemma goodFinset_card_lower_sq {M N : ℕ} {A : Finset ℕ} (hA : GoodFinset M N A) :
    8 * N + 9 ≤ (2 * A.card + 1) ^ 2 := by
  exact card_lower_sq (goodFinset_cover hA)

/-- 对接 GoodFinset 的根号版。 -/
lemma goodFinset_card_lower_sqrt {M N : ℕ} {A : Finset ℕ} (hA : GoodFinset M N A) :
    (Real.sqrt (8 * N + 9 : ℝ) - 1) / 2 ≤ (A.card : ℝ) := by
  exact card_lower_sqrt (goodFinset_cover hA)

end ErdosTuran