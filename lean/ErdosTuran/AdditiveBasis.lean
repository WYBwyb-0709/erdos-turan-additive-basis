import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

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
   本文件形式化精确关系 `R_A(n) + diag_A(n) = 2*r_A(n)`，其中
   `diag_A(n) = 1_{a=n/2∈A 且 n 偶}`（引理 `ordered_add_diag_eq_two_mul`，
   用 Slo/Seq/Shi 三分 + 对合 a↦n-a 真证），并由此推出
   `r ≤ R ≤ 2r`（`repCount_le_ordered`、`repCountOrdered_le_two_mul_repCount`）
   以及更强的不等式 `2r-1 ≤ R`（当 r≥1，`two_mul_repCount_sub_one_le_ordered`）。
   这已足以推出"有界性"等价。具体常数值不同，不可混用。猜想采用无序版本。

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

/-- 对角计数 diag_A(n) = 1_{n 偶且 n/2 ∈ A}，取值 0 或 1。
    它是"对角线"表示 a=a'=n/2 的贡献。 -/
def diagCount (A : Set ℕ) (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun a => a ∈ A ∧ a = n - a)).card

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

/-- 精确等式：R_A(n) + diag_A(n) = 2*r_A(n)。
    这是 Erdős–Turán 奇偶性论证的核心恒等式。
    证明：把有序集 S 按 a 与 n-a 的大小三分：
      Slo = {a<n-a}, Seq = {a=n-a}, Shi = {n-a<a}；
    对合 a↦n-a 给出 Slo≃Shi 的双射，故 |Slo|=|Shi|；
    而 r = |Slo|+|Seq|，R = |Slo|+|Seq|+|Shi|，diag=|Seq|，合并即得。 -/
lemma ordered_add_diag_eq_two_mul (A : Set ℕ) (n : ℕ) :
    repCountOrdered A n + diagCount A n = 2 * repCount A n := by
  let Slo := (Finset.range (n + 1)).filter (fun a => a ∈ A ∧ n - a ∈ A ∧ a < n - a)
  let Seq := (Finset.range (n + 1)).filter (fun a => a ∈ A ∧ n - a ∈ A ∧ a = n - a)
  let Shi := (Finset.range (n + 1)).filter (fun a => a ∈ A ∧ n - a ∈ A ∧ n - a < a)
  let S := (Finset.range (n + 1)).filter (fun a => a ∈ A ∧ n - a ∈ A)
  have hdisj1 : Disjoint Slo Seq := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    simp only [Slo, Seq, Finset.mem_filter] at h1 h2
    have hlt : a < n - a := h1.2.2.2
    have heq : a = n - a := h2.2.2.2
    rw [← heq] at hlt
    exact (lt_irrefl a hlt)
  have hdisj12 : Disjoint (Slo ∪ Seq) Shi := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    simp only [Finset.mem_union] at h1
    simp only [Shi, Finset.mem_filter] at h2
    rcases h1 with h1 | h1 <;> simp only [Slo, Seq, Finset.mem_filter] at h1 <;> omega
  have hunion : Slo ∪ Seq ∪ Shi = S := by
    ext a
    simp only [Slo, Seq, Shi, S, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      rcases h with (h | h) | h
      · exact ⟨h.1, h.2.1, h.2.2.1⟩
      · exact ⟨h.1, h.2.1, h.2.2.1⟩
      · exact ⟨h.1, h.2.1, h.2.2.1⟩
    · intro h
      rcases h with ⟨har, haA, hnaA⟩
      by_cases hlt : a < n - a
      · left; left; exact ⟨har, haA, hnaA, hlt⟩
      · by_cases heq : a = n - a
        · left; right; exact ⟨har, haA, hnaA, heq⟩
        · right; exact ⟨har, haA, hnaA, by omega⟩
  have hpart : S.card = Slo.card + Seq.card + Shi.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj12, Finset.card_union_of_disjoint hdisj1]
  have hSloShi : Slo.card = Shi.card := by
    let phi := fun a => n - a
    apply Finset.card_bij (fun a _ => phi a)
    · intro a ha
      simp only [Slo, Finset.mem_filter] at ha
      dsimp [phi]
      simp only [Shi, Finset.mem_filter]
      have ha_le_n : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha.1)
      have hsub : n - (n - a) = a := Nat.sub_sub_self ha_le_n
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [Finset.mem_range]; omega
      · exact ha.2.2.1
      · simpa [hsub] using ha.2.1
      · simpa [hsub] using ha.2.2.2
    · intro a₁ ha₁ a₂ ha₂ heq
      simp only [Slo, Finset.mem_filter] at ha₁ ha₂
      have h1 : a₁ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₁.1)
      have h2 : a₂ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₂.1)
      dsimp [phi] at heq
      omega
    · intro b hb
      simp only [Shi, Finset.mem_filter] at hb
      refine ⟨n - b, ?_, ?_⟩
      · simp only [Slo, Finset.mem_filter]
        have hb_le_n : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb.1)
        have hsub : n - (n - b) = b := Nat.sub_sub_self hb_le_n
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [Finset.mem_range]; omega
        · exact hb.2.2.1
        · simpa [hsub] using hb.2.1
        · simpa [hsub] using hb.2.2.2
      · have hb_le_n : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb.1)
        dsimp [phi]
        exact Nat.sub_sub_self hb_le_n
  have hr : repCount A n = Slo.card + Seq.card := by
    let T := (Finset.range (n + 1)).filter (fun a => a ∈ A ∧ n - a ∈ A ∧ a ≤ n - a)
    have hT : T = Slo ∪ Seq := by
      ext a
      simp only [T, Slo, Seq, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro h
        rcases h with ⟨har, haA, hnaA, hle⟩
        by_cases hlt : a < n - a
        · left; exact ⟨har, haA, hnaA, hlt⟩
        · right; exact ⟨har, haA, hnaA, by omega⟩
      · intro h
        rcases h with ⟨har, haA, hnaA, hlt⟩ | ⟨har, haA, hnaA, heq⟩
        · exact ⟨har, haA, hnaA, by omega⟩
        · exact ⟨har, haA, hnaA, by omega⟩
    unfold repCount
    change T.card = Slo.card + Seq.card
    rw [hT, Finset.card_union_of_disjoint hdisj1]
  have hdiag : diagCount A n = Seq.card := by
    let D := (Finset.range (n + 1)).filter (fun a => a ∈ A ∧ a = n - a)
    have hD : D = Seq := by
      ext a
      simp only [D, Seq, Finset.mem_filter]
      constructor
      · intro h
        rcases h with ⟨har, haA, heq⟩
        refine ⟨har, haA, ?_, heq⟩
        rw [← heq]
        exact haA
      · intro h
        rcases h with ⟨har, haA, hnaA, heq⟩
        exact ⟨har, haA, heq⟩
    unfold diagCount
    change D.card = Seq.card
    rw [hD]
  unfold repCountOrdered
  change S.card + diagCount A n = 2 * repCount A n
  rw [hdiag, hr, hpart, hSloShi]
  omega

/-- 对角计数 ≤ 1（对角至多一个元素）。 -/
lemma diagCount_le_one (A : Set ℕ) (n : ℕ) : diagCount A n ≤ 1 := by
  let D := (Finset.range (n + 1)).filter (fun a => a ∈ A ∧ a = n - a)
  have hDcard : D.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp only [D, Finset.mem_filter] at ha hb
    omega
  unfold diagCount
  change D.card ≤ 1
  exact hDcard

/-- 精确不等式：2*r_A(n) - 1 ≤ R_A(n)（当 r_A(n) ≥ 1）。
    这补上了此前只证 r ≤ R ≤ 2r 时缺失的强下界。 -/
lemma two_mul_repCount_sub_one_le_ordered (A : Set ℕ) (n : ℕ) (hr : 1 ≤ repCount A n) :
    2 * repCount A n - 1 ≤ repCountOrdered A n := by
  have hmain := ordered_add_diag_eq_two_mul A n
  have hd := diagCount_le_one A n
  omega

/-- 奇数 n 的对角计数为 0：a = n-a ⇒ 2a = n 为偶，与 n 奇矛盾。 -/
lemma diagCount_odd_eq_zero (A : Set ℕ) (k : ℕ) : diagCount A (2*k+1) = 0 := by
  let D := (Finset.range (2*k+2)).filter (fun a => a ∈ A ∧ a = 2*k+1 - a)
  have hDempty : D = ∅ := by
    ext a
    simp [D]
    intro h
    omega
  unfold diagCount
  change D.card = 0
  rw [hDempty, Finset.card_empty]

/-- Erdős–Turán 奇偶性推论：奇数 n 的有序表示数 R_A(n) = 2*r_A(n) 必为偶数。
    由精确等式 R + diag = 2r 与 diag(奇)=0 直接得出。 -/
lemma repCountOrdered_odd_even (A : Set ℕ) (k : ℕ) :
    repCountOrdered A (2*k+1) = 2 * repCount A (2*k+1) := by
  have h := ordered_add_diag_eq_two_mul A (2*k+1)
  rw [diagCount_odd_eq_zero] at h
  omega

/-- 有界性在无序/有序表示函数间等价。 -/
lemma repCount_bounded_iff_ordered (A : Set ℕ) :
    (∃ M, ∀ n, repCount A n ≤ M) ↔ (∃ M, ∀ n, repCountOrdered A n ≤ M) := by
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨2 * M, fun n => (repCountOrdered_le_two_mul_repCount A n).trans (Nat.mul_le_mul_left 2 (hM n))⟩
  · rintro ⟨M, hM⟩
    exact ⟨M, fun n => (repCount_le_ordered A n).trans (hM n)⟩

/-! #### 单调性与有限改动（D5 的确定成果） -/

/-- 单调性：A ⊆ B ⇒ r_A(n) ≤ r_B(n)（filter 的集包含关系）。 -/
lemma repCount_mono {A B : Set ℕ} (hsub : ∀ x, x ∈ A → x ∈ B) (n : ℕ) :
    repCount A n ≤ repCount B n := by
  unfold repCount
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_filter] at ha ⊢
  exact ⟨ha.1, hsub a ha.2.1, hsub (n - a) ha.2.2.1, ha.2.2.2⟩

/-- 有限改动引理（逐点版）：A ∪ F 的表示数 ≤ A 的 + 2·|F|。
    证明：B 的任一表示 a ↦ (a, n-a) 要么两端都在 A（落入 TA），
    要么用到 F：若 a∈F 落入 FF，若 n-a∈F 落入 G；
    FF.card≤|F|，G.card≤|F|（因 a↦n-a 在 a≤n 上单射）。 -/
lemma repCount_union_le_add_card (A : Set ℕ) (F : Finset ℕ) (n : ℕ) :
    repCount ({x | x ∈ A ∨ x ∈ F} : Set ℕ) n ≤ repCount A n + 2 * F.card := by
  let TB := (Finset.range (n+1)).filter (fun a => (a ∈ A ∨ a ∈ F) ∧ (n - a ∈ A ∨ n - a ∈ F) ∧ a ≤ n - a)
  let TA := (Finset.range (n+1)).filter (fun a => a ∈ A ∧ n - a ∈ A ∧ a ≤ n - a)
  let FF := F.filter (fun x => x ≤ n)
  let G := (Finset.range (n+1)).filter (fun a => n - a ∈ F)
  suffices hmain : TB.card ≤ TA.card + 2 * F.card by
    simpa [repCount, TB, TA] using hmain
  have hsub : TB ⊆ TA ∪ FF ∪ G := by
    intro a ha
    simp only [Finset.mem_union]
    simp only [TB, Finset.mem_filter] at ha
    have ha_le_n : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha.1)
    rcases ha.2 with ⟨haAB, hnaAB, hale⟩
    rcases haAB with haA | haF
    · rcases hnaAB with hnaA | hnaF
      · left; left; simp only [TA, Finset.mem_filter]; exact ⟨ha.1, haA, hnaA, hale⟩
      · right; simp only [G, Finset.mem_filter]; exact ⟨ha.1, hnaF⟩
    · left; right; simp only [FF, Finset.mem_filter]; exact ⟨haF, ha_le_n⟩
  have hcardTB : TB.card ≤ (TA ∪ FF ∪ G).card := Finset.card_le_card hsub
  have hcardUnion : (TA ∪ FF ∪ G).card ≤ TA.card + FF.card + G.card := by
    calc
      (TA ∪ FF ∪ G).card ≤ (TA ∪ FF).card + G.card := Finset.card_union_le _ _
      _ ≤ (TA.card + FF.card) + G.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ = TA.card + FF.card + G.card := by omega
  have hFF : FF.card ≤ F.card := Finset.card_filter_le _ _
  have hG : G.card ≤ F.card := by
    let phi := fun a => n - a
    have hmap : ∀ a ∈ G, phi a ∈ F := by
      intro a ha
      simp only [G, Finset.mem_filter] at ha
      exact ha.2
    have hinj : ∀ a ∈ G, ∀ b ∈ G, phi a = phi b → a = b := by
      intro a ha b hb hab
      have ha_le_n : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
      have hb_le_n : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)
      dsimp [phi] at hab
      omega
    exact Finset.card_le_card_of_injOn phi hmap hinj
  calc
    TB.card ≤ (TA ∪ FF ∪ G).card := hcardTB
    _ ≤ TA.card + FF.card + G.card := hcardUnion
    _ ≤ TA.card + F.card + F.card := Nat.add_le_add (Nat.add_le_add_left hFF _) hG
    _ = TA.card + 2 * F.card := by ring


/-- 渐近基+有界 ⇒ 存在（全局）基 B⊇A 且有界。
    构造 F=[0,N]，B=A∪F：小 n 用 0+n 覆盖，大 n 由 hN 覆盖；
    有界性由 repCount_union_le_add_card 保持。 -/
lemma asymptotic_basis_bounded_to_basis (A : Set ℕ) (hA : IsAsymptoticBasis A)
    (hBdd : IsBounded A) : ∃ B : Set ℕ, IsBasis B ∧ IsBounded B := by
  rcases hA with ⟨N, hN⟩
  rcases hBdd with ⟨M, hM⟩
  let F : Finset ℕ := Finset.range (N + 1)
  let B : Set ℕ := {x | x ∈ A ∨ x ∈ F}
  refine ⟨B, ?_, ?_⟩
  · intro n
    by_cases hn : n < N
    · have hnF : n ∈ F := by
        dsimp [F]
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_lt hn))
      have h0F : 0 ∈ F := by
        dsimp [F]
        exact Finset.mem_range.mpr (Nat.zero_lt_succ N)
      unfold repCount
      apply Finset.card_pos.mpr
      refine ⟨0, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_range, B]
      exact ⟨by omega, Or.inr h0F, Or.inr hnF, by omega⟩
    · have hge : n ≥ N := Nat.le_of_not_gt hn
      have hrA : 1 ≤ repCount A n := hN n hge
      unfold repCount at hrA ⊢
      -- 从 hrA 取出 A 的表示 a
      have hpos : 0 < ((Finset.range (n+1)).filter (fun a => a ∈ A ∧ n - a ∈ A ∧ a ≤ n - a)).card := by omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter] at ha
      apply Finset.card_pos.mpr
      refine ⟨a, ?_⟩
      simp only [Finset.mem_filter]
      exact ⟨ha.1, Or.inl ha.2.1, Or.inl ha.2.2.1, ha.2.2.2⟩
  · refine ⟨M + 2 * F.card, ?_⟩
    intro n
    exact (repCount_union_le_add_card A F n).trans (Nat.add_le_add_right (hM n) (2 * F.card))

/-- 具体实例：A=ℕ₀ 时 r_A(n) = ⌊n/2⌋+1（故无界）。
    这验证了形式化定义的正确性，并给出一个真正的无界性定理。 -/
lemma repCount_univ (n : ℕ) : repCount (Set.univ : Set ℕ) n = n / 2 + 1 := by
  let S := (Finset.range (n+1)).filter (fun a => a ∈ (Set.univ : Set ℕ) ∧ n - a ∈ (Set.univ : Set ℕ) ∧ a ≤ n - a)
  suffices hcard : S.card = n / 2 + 1 by
    simpa [repCount, S] using hcard
  have hS : S = Finset.range (n/2 + 1) := by
    ext a
    simp only [S, Finset.mem_filter, Finset.mem_range, Set.mem_univ, true_and]
    constructor
    · intro ha
      have h2a : 2 * a ≤ n := by omega
      omega
    · intro ha
      have h2a : 2 * a ≤ n := by omega
      constructor
      · omega
      · omega
  rw [hS, Finset.card_range]

/-- ℕ₀ 是全基（IsBasis），且表示函数无界。 -/
lemma univ_isBasis_and_unbounded : IsBasis (Set.univ : Set ℕ) ∧ ¬ IsBounded (Set.univ : Set ℕ) := by
  constructor
  · intro n
    rw [repCount_univ]
    omega
  · intro hBdd
    rcases hBdd with ⟨M, hM⟩
    have h := hM (2 * M)
    rw [repCount_univ] at h
    omega

/-- 主定理（猜想）：二阶渐近加法基的表示函数无界。尚未证明。 -/
theorem erdos_turan_additive_basis (A : Set ℕ) (hA : IsAsymptoticBasis A) :
    ¬ IsBounded A := by
  sorry

end ErdosTuran