import ErdosTuran.TwoBoundedSetup

set_option maxHeartbeats 1000000

/-!
# 稀疏块集合与「每个基都 2-bounded」（Nešetřil–Serra 2008 Corollary 4.3）

NS 2008 综述 §4 的 Corollary 4.3 原文：

> **Corollary 4.3.** For every `ε > 0` there is a set `X ⊂ ℕ` with `X(n) > n^{1−ε}`
> such that every additive basis `A ⊂ X` is 2–bounded. In particular `A` verifies the
> ET–Conjecture.
>
> Proof. Let `l` be a positive integer and consider the set `X` of integers `x` whose
> binary expansion `x = Σ_{i≥0} x_i 2^i` verifies `x_{lm} = 0` for each `m ≥ 1`.
> For every pair `x, x' ∈ X` and each interval `I_m = [lm+1, l(m+1)]`, if
> `(S(x) ∪ S(x')) ∩ I_m` is nonempty then `S(x + x') ∩ I_m` is nonempty as well.
> Therefore, `|S(x) ∪ S(x')| ≤ l|S(x + x')|`, and every base `A ⊂ X` is 2–bounded.

本文件形式化该构造的**机制部分**（`l·|S(x+x')|` 的精确界）：

* `SparseBlock l x`：位置 `l·m`（`m ≥ 1`）在 `x` 的二进制展开中全为 0；
* `blockIdx` / `blockI`：块编号与块区间 `I_m = [l·m+1, l·(m+1)]`（`m ≥ 0`），
  它们两两不交且恰好覆盖 `ℕ_{≥1}`；每个块的末端 `l·(m+1)` 是强制零位，
  故块内自由位至多 `l−1` 个；
* `carry_one_gives_bit` / `support_block_gives_bit`（块传递）：
  `(S(x) ∪ S(y)) ∩ I_m ≠ ∅ ⇒ S(x+y) ∩ I_m ≠ ∅`——NS 原文的核心论断，
  用逐位加法恒等式与进位链最大元论证；
* `support_block_le`：`|S(x) ∪ S(y)| ≤ l·|S(x+y)|`（精确界，无 `+l` 余项）；
* `sparseBlock_isBoundedBy`：`X_l` 的每个（exact）加法基都是 2-bounded，
  界函数为 `f(k) = l·k`。

零 sorry、零自定义 axiom。
-/

namespace ErdosTuran

/-! #### 稀疏块集合 -/

/-- `SparseBlock l x`：`x` 的二进制展开中，位置 `l·m`（`m ≥ 1`）全为 0。

    这正是 NS 2008 Corollary 4.3 中的集合 `X`（`l` 为固定正整数）。 -/
def SparseBlock (l : ℕ) (x : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → (l * m) ∉ Finset.equivBitIndices x

/-- 稀疏块集合中，强制零位 `l·m` 的二进制位为 0。 -/
lemma sparseBlock_bitAt_zero {l x : ℕ} (h : SparseBlock l x) {m : ℕ} (hm : 1 ≤ m) :
    bitAt x (l * m) = 0 := by
  have hne : l * m ∉ Finset.equivBitIndices x := h m hm
  have hnot : ¬ (bitAt x (l * m) = 1) := fun h1 => hne ((mem_binSupport_iff x (l * m)).mpr h1)
  have hlt := bitAt_lt_two x (l * m)
  omega

/-! #### 块编号与块区间 -/

/-- 位置 `t ≥ 1` 所属块编号：块 `I_m = [l·m+1, l·(m+1)]`。 -/
def blockIdx (l t : ℕ) : ℕ := (t - 1) / l

/-- 块区间 `I_m`。 -/
def blockI (l m : ℕ) : Finset ℕ := Finset.Icc (l * m + 1) (l * (m + 1))

lemma mem_blockI {l m t : ℕ} : t ∈ blockI l m ↔ l * m + 1 ≤ t ∧ t ≤ l * (m + 1) := by
  simp [blockI]

lemma blockI_card (l m : ℕ) : (blockI l m).card = l := by
  have hexp : l * (m + 1) = l * m + l := by rw [Nat.mul_add, Nat.mul_one]
  simp only [blockI, Nat.card_Icc, hexp]
  omega

lemma blockI_disjoint {l m m' : ℕ} (h : m < m') :
    Disjoint (blockI l m) (blockI l m') := by
  rw [Finset.disjoint_left]
  intro t ht ht'
  have hle : l * (m + 1) ≤ l * m' := Nat.mul_le_mul (Nat.le_refl l) (by omega)
  have h1 := (Finset.mem_Icc.mp ht).2
  have h2 := (Finset.mem_Icc.mp ht').1
  omega

lemma blockIdx_spec {l t : ℕ} (hl : 0 < l) (h : 1 ≤ t) :
    l * blockIdx l t + 1 ≤ t ∧ t ≤ l * (blockIdx l t + 1) := by
  simp only [blockIdx]
  have h1 : (t - 1) / l * l ≤ t - 1 := Nat.div_mul_le_self (t - 1) l
  have hlt : (t - 1) / l < (t - 1) / l + 1 := by omega
  have h2 := Nat.lt_mul_of_div_lt (a := t - 1) (c := l) (b := (t - 1) / l + 1) hlt hl
  have hc1 : l * ((t - 1) / l) = (t - 1) / l * l := Nat.mul_comm _ _
  have hc2 : l * ((t - 1) / l + 1) = ((t - 1) / l + 1) * l := Nat.mul_comm _ _
  constructor
  · omega
  · omega

lemma blockIdx_eq {l m s : ℕ} (_hl : 0 < l)
    (h1 : l * m + 1 ≤ s) (h2 : s ≤ l * (m + 1)) : blockIdx l s = m := by
  simp only [blockIdx]
  refine Nat.div_eq_of_lt_le (k := m) (n := l) (m := s - 1) ?_ ?_
  · have hh : l * m ≤ s - 1 := by omega
    rw [Nat.mul_comm]
    exact hh
  · have hh : s - 1 < l * (m + 1) := by omega
    rw [Nat.mul_comm]
    exact hh

/-! #### 块内进位传播 -/

/-- 进位链引理：`carry x y t = 1`、`t ≤ b`、位置 `b` 上两数位皆 0，
    则 `S(x+y)` 在 `[t, b]` 中必有元素。

    取 `[t, b]` 内「进位为 1」的位置中的最大者 `s₁`：
    * 若 `s₁ = b`，末端两位皆 0 迫使结果位为 1；
    * 否则若 `s₁` 处结果位为 0，进位传到 `s₁+1`，与最大性矛盾。 -/
lemma carry_one_gives_bit {l x y : ℕ} (hx : SparseBlock l x) (hy : SparseBlock l y)
    {m t : ℕ} (_ht : l * m + 1 ≤ t) (ht2 : t ≤ l * (m + 1))
    (hc : carry x y t = 1) :
    ∃ s, t ≤ s ∧ s ≤ l * (m + 1) ∧ bitAt (x + y) s = 1 := by
  classical
  have hmc : 1 ≤ m + 1 := by omega
  have hb1 := sparseBlock_bitAt_zero hx hmc
  have hb2 := sparseBlock_bitAt_zero hy hmc
  set I : Finset ℕ := Finset.Icc t (l * (m + 1)) with hIdef
  have htI : t ∈ I := by simp [hIdef, ht2]
  have hmemI : ∀ s, t ≤ s → s ≤ l * (m + 1) → s ∈ I := by
    intro s hs1 hs2
    simp only [hIdef, Finset.mem_Icc]
    exact ⟨hs1, hs2⟩
  -- 取块内「进位为 1」的位置中的最大者
  set S : Finset ℕ := I.filter (fun s => carry x y s = 1) with hSdef
  have hSne : S.Nonempty := by
    refine ⟨t, ?_⟩
    simp only [hSdef, Finset.mem_filter]
    exact ⟨htI, hc⟩
  set s₁ : ℕ := S.max' hSne with hs₁def
  have hs₁S : s₁ ∈ S := by
    rw [hs₁def]
    exact Finset.max'_mem S hSne
  have hs₁I : s₁ ∈ I := (Finset.mem_filter.mp hs₁S).1
  have hs₁c : carry x y s₁ = 1 := (Finset.mem_filter.mp hs₁S).2
  have hs₁pair : t ≤ s₁ ∧ s₁ ≤ l * (m + 1) := by
    simpa only [hIdef, Finset.mem_Icc] using hs₁I
  have hs₁le : s₁ ≤ l * (m + 1) := hs₁pair.2
  have hs₁ge : t ≤ s₁ := hs₁pair.1
  by_cases heq : s₁ = l * (m + 1)
  · -- 末端：两位都是 0，进位 1 迫使结果位为 1
    have heq2 := carry_add_eq x y s₁
    have hb1' : bitAt x s₁ = 0 := by
      rw [heq]
      exact hb1
    have hb2' : bitAt y s₁ = 0 := by
      rw [heq]
      exact hb2
    have hc' := carry_le_one x y (s₁ + 1)
    have hd := bitAt_le_one (x + y) s₁
    exact ⟨s₁, hs₁ge, hs₁le, by omega⟩
  · -- 非末端：若 s₁ 处结果位为 0，则进位传到 s₁+1，与 s₁ 的最大性矛盾
    have heq2 := carry_add_eq x y s₁
    have hbx := bitAt_le_one x s₁
    have hby := bitAt_le_one y s₁
    have hd := bitAt_le_one (x + y) s₁
    have hc2 := carry_le_one x y (s₁ + 1)
    by_cases hz : bitAt (x + y) s₁ = 1
    · exact ⟨s₁, hs₁ge, hs₁le, hz⟩
    · have hcarry1 : carry x y (s₁ + 1) = 1 := by omega
      have hs₁₁mem : s₁ + 1 ∈ S := by
        simp only [hSdef, Finset.mem_filter]
        exact ⟨hmemI (s := s₁ + 1) (by omega) (by omega), hcarry1⟩
      have hs₁₁le : s₁ + 1 ≤ s₁ := by
        have := Finset.le_max' S (s₁ + 1) hs₁₁mem
        simpa only [hs₁def] using this
      omega

/-- **块内支撑传递**：`S(x) ∪ S(y)` 在块 `I_m` 中非空 ⇒ `S(x+y)` 在同一块非空。

    这是 NS 2008 论证「`(S(x) ∪ S(x')) ∩ I_m ≠ ∅ ⇒ S(x+x') ∩ I_m ≠ ∅`」的进位版本。 -/
lemma support_block_gives_bit {l x y : ℕ} (hx : SparseBlock l x) (hy : SparseBlock l y)
    {m t : ℕ} (ht : l * m + 1 ≤ t) (ht2 : t ≤ l * (m + 1))
    (htS : t ∈ Finset.equivBitIndices x ∪ Finset.equivBitIndices y) :
    ∃ s, l * m + 1 ≤ s ∧ s ≤ l * (m + 1) ∧ bitAt (x + y) s = 1 := by
  classical
  have hmem : t ∈ Finset.equivBitIndices x ∨ t ∈ Finset.equivBitIndices y :=
    Finset.mem_union.mp htS
  have hab : 1 ≤ bitAt x t + bitAt y t := by
    rcases hmem with h | h
    · have := (mem_binSupport_iff x t).mp h
      omega
    · have := (mem_binSupport_iff y t).mp h
      omega
  have hbx := bitAt_le_one x t
  have hby := bitAt_le_one y t
  by_cases hc : carry x y t = 1
  · obtain ⟨s, h1, h2, h3⟩ := carry_one_gives_bit hx hy ht ht2 hc
    exact ⟨s, by omega, h2, h3⟩
  · have heq := carry_add_eq x y t
    have hbd := bitAt_le_one (x + y) t
    have hct := carry_le_one x y t
    have hc' := carry_le_one x y (t + 1)
    by_cases hd : bitAt (x + y) t = 1
    · exact ⟨t, ht, ht2, hd⟩
    · have hcarry : carry x y (t + 1) = 1 := by omega
      have hlt : t < l * (m + 1) := by
        have hmc : 1 ≤ m + 1 := by omega
        have hz1 : bitAt x (l * (m + 1)) = 0 := sparseBlock_bitAt_zero hx (by omega)
        have hz2 : bitAt y (l * (m + 1)) = 0 := sparseBlock_bitAt_zero hy (by omega)
        by_contra hcon
        have hteq : t = l * (m + 1) := by omega
        rw [hteq] at hab
        omega
      have hht : l * m + 1 ≤ t + 1 := by omega
      have hht2 : t + 1 ≤ l * (m + 1) := by omega
      obtain ⟨s, h1, h2, h3⟩ := carry_one_gives_bit hx hy hht hht2 hcarry
      exact ⟨s, by omega, h2, h3⟩

/-! #### 支撑计数：|S(x) ∪ S(y)| ≤ l·|S(x+y)| -/

/-! #### 单块的支撑计数 -/

/-- 单块的支撑计数：若位置 `l·(m+1)` 不在 `T` 中，则 `|(T ∩ I_m)| ≤ l − 1`
    （块末端是强制零位，块内其余 `l−1` 个位置可全被占用）。 -/
lemma blockI_part_card_le {l : ℕ} (hl : 0 < l) {T : Finset ℕ} {m : ℕ}
    (hnot : l * (m + 1) ∉ T) : (T ∩ blockI l m).card ≤ l - 1 := by
  classical
  have hexp : l * (m + 1) = l * m + l := by rw [Nat.mul_add, Nat.mul_one]
  have hmemI : l * (m + 1) ∈ blockI l m := by
    refine mem_blockI.mpr ⟨?_, Nat.le_refl _⟩
    rw [hexp]
    omega
  have hsub : T ∩ blockI l m ⊆ (blockI l m).erase (l * (m + 1)) := by
    intro t ht
    have hti : t ∈ T ∧ t ∈ blockI l m := Finset.mem_inter.mp ht
    refine Finset.mem_erase.mpr ⟨?_, hti.2⟩
    intro heq
    rw [heq] at hti
    exact hnot hti.1
  calc (T ∩ blockI l m).card ≤ ((blockI l m).erase (l * (m + 1))).card :=
        Finset.card_le_card hsub
    _ = (blockI l m).card - 1 := Finset.card_erase_of_mem hmemI
    _ = l - 1 := by rw [blockI_card]

/-- 计数辅助：`1 + c·(l−1) ≤ l·c`（`c ≥ 1, l ≥ 1`）。

    用于把「每块 ≤ l−1」与「头部 ≤ 1」合并为 `l·|S(x+y)|` 的整体界。 -/
lemma aux_split (c l : ℕ) (hl1 : 1 ≤ l) (hc : 1 ≤ c) : 1 + (l - 1) * c ≤ l * c := by
  have hls : l - 1 + 1 = l := by omega
  have h1 : l * c = (l - 1 + 1) * c := by rw [hls]
  rw [h1, Nat.add_mul, Nat.one_mul]
  omega

/-- 块分解计数引理：设 `T, K : Finset ℕ`、`l ≥ 1`。若
    (i) `T ∩ I_m` 非空时 `K ∩ I_m` 非空（块传递），且
    (ii) 每块 `(T ∩ I_m).card ≤ l − 1`（块末端为强制零位），
    则 `(T.filter (1 ≤ ·)).card ≤ (l−1)·K.card`。

    这是 NS 2008 Corollary 4.3 计数 `|S(x) ∪ S(y)| ≤ l·|S(x+y)|` 的核心：
    `S(x) ∪ S(y)` 去掉位置 0 后按两两不交的块 `I_m` 分解，每块至多 `l−1` 个，
    而非空块数不超过 `|K|`（每个非空块在 `K` 中都有像）。 -/
lemma card_filter_one_le_of_block {T K : Finset ℕ} {l : ℕ} (hl : 0 < l)
    (hblock : ∀ m : ℕ, (T ∩ blockI l m).Nonempty → (K ∩ blockI l m).Nonempty)
    (hble : ∀ m : ℕ, (T ∩ blockI l m).card ≤ l - 1) :
    (T.filter (fun t => 1 ≤ t)).card ≤ (l - 1) * K.card := by
  classical
  -- 非空块的编号集合 M：m ∈ M ⟺ T ∩ I_m 非空（这里用 image 表达）
  have hMsub : (T.filter (fun t => 1 ≤ t)).image (fun t => blockIdx l t)
      ⊆ (K.filter (fun s => 1 ≤ s)).image (fun s => blockIdx l s) := by
    intro m hm
    simp only [Finset.mem_image] at hm ⊢
    obtain ⟨t, ht1, hmt⟩ := hm
    simp only [Finset.mem_filter] at ht1
    have htge : 1 ≤ t := ht1.2
    have hspec := blockIdx_spec hl htge
    rw [hmt] at hspec
    obtain ⟨s, hs⟩ :=
      hblock m ⟨t, Finset.mem_inter.mpr ⟨ht1.1, mem_blockI.mpr hspec⟩⟩
    have hsi : s ∈ K ∧ s ∈ blockI l m := Finset.mem_inter.mp hs
    obtain ⟨hsb1, hsb2⟩ := mem_blockI.mp hsi.2
    exact ⟨s, Finset.mem_filter.mpr ⟨hsi.1, by omega⟩,
      blockIdx_eq hl hsb1 hsb2⟩
  have hMle : ((T.filter (fun t => 1 ≤ t)).image (fun t => blockIdx l t)).card ≤ K.card := by
    have h1 : ((T.filter (fun t => 1 ≤ t)).image (fun t => blockIdx l t)).card
        ≤ ((K.filter (fun s => 1 ≤ s)).image (fun s => blockIdx l s)).card :=
      Finset.card_le_card hMsub
    have h2 : ((K.filter (fun s => 1 ≤ s)).image (fun s => blockIdx l s)).card
        ≤ (K.filter (fun s => 1 ≤ s)).card := Finset.card_image_le
    have h3 : (K.filter (fun s => 1 ≤ s)).card ≤ K.card :=
      Finset.card_le_card (Finset.filter_subset _ K)
    omega
  -- T1 = 各块交集之并（块两两不交）
  have hT1bi : T.filter (fun t => 1 ≤ t)
      = ((T.filter (fun t => 1 ≤ t)).image (fun t => blockIdx l t)).biUnion
          (fun m => T ∩ blockI l m) := by
    ext t
    constructor
    · intro ht
      have htge : 1 ≤ t := (Finset.mem_filter.mp ht).2
      have hspec := blockIdx_spec hl htge
      exact Finset.mem_biUnion.mpr ⟨blockIdx l t,
        Finset.mem_image.mpr ⟨t, ht, rfl⟩,
        Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ht).1, mem_blockI.mpr hspec⟩⟩
    · intro ht
      simp only [Finset.mem_biUnion, Finset.mem_inter] at ht
      obtain ⟨m, hmM, htT, htI⟩ := ht
      have htge : 1 ≤ t := by
        obtain ⟨hsb1, hsb2⟩ := mem_blockI.mp htI
        omega
      exact Finset.mem_filter.mpr ⟨htT, htge⟩
  have hdisj :
      Set.PairwiseDisjoint
        (((T.filter (fun t => 1 ≤ t)).image (fun t => blockIdx l t) : Finset ℕ) : Set ℕ)
        (fun m => T ∩ blockI l m) := by
    intro i hi j hj hne
    show Disjoint (T ∩ blockI l i) (T ∩ blockI l j)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hd := blockI_disjoint (l := l) hlt
      rw [Finset.disjoint_left] at hd
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      have h1 : t ∈ T ∧ t ∈ blockI l i := Finset.mem_inter.mp ht1
      have h2 : t ∈ T ∧ t ∈ blockI l j := Finset.mem_inter.mp ht2
      exact hd h1.2 h2.2
    · have hd := blockI_disjoint (l := l) hgt
      rw [Finset.disjoint_left] at hd
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      have h1 : t ∈ T ∧ t ∈ blockI l i := Finset.mem_inter.mp ht1
      have h2 : t ∈ T ∧ t ∈ blockI l j := Finset.mem_inter.mp ht2
      exact hd h2.2 h1.2
  have hcardT1 : (T.filter (fun t => 1 ≤ t)).card
      = ∑ m ∈ (T.filter (fun t => 1 ≤ t)).image (fun t => blockIdx l t),
          (T ∩ blockI l m).card := by
    rw [← Finset.card_biUnion hdisj]
    exact congrArg Finset.card hT1bi
  have hsumle : ∑ m ∈ (T.filter (fun t => 1 ≤ t)).image (fun t => blockIdx l t),
      (T ∩ blockI l m).card
      ≤ ∑ m ∈ (T.filter (fun t => 1 ≤ t)).image (fun t => blockIdx l t), (l - 1) :=
    Finset.sum_le_sum (fun m _ => hble m)
  have hconst : ∑ m ∈ (T.filter (fun t => 1 ≤ t)).image (fun t => blockIdx l t), (l - 1)
      = (l - 1) * ((T.filter (fun t => 1 ≤ t)).image (fun t => blockIdx l t)).card := by
    rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
  have hmul : (l - 1) * ((T.filter (fun t => 1 ≤ t)).image (fun t => blockIdx l t)).card
      ≤ (l - 1) * K.card := Nat.mul_le_mul (Nat.le_refl (l - 1)) hMle
  omega

/-- **支撑计数界（NS 2008 Corollary 4.3）**：若 `x, y` 的位置 `l·m`（`m ≥ 1`）全为 0，则
    `|S(x) ∪ S(y)| ≤ l·|S(x+y)|`。

    论证：`S(x) ∪ S(y)` 去掉位置 0 后按块 `I_m = [l·m+1, l·(m+1)]` 分解；
    每块的末端 `l·(m+1)` 是强制零位，故每块至多 `l−1` 个元素；
    每个非空块在 `S(x+y)` 中必有元素（`support_block_gives_bit`），
    故非空块数 ≤ `|S(x+y)|`；位置 0 至多贡献 1，而 `x + y > 0` 保证
    `|S(x+y)| ≥ 1`，合并得 `|S(x) ∪ S(y)| ≤ 1 + (l−1)·|S(x+y)| ≤ l·|S(x+y)|`。 -/
theorem support_block_le {l x y : ℕ} (hx : SparseBlock l x) (hy : SparseBlock l y)
    (hl : 0 < l) :
    (Finset.equivBitIndices x ∪ Finset.equivBitIndices y).card
      ≤ l * (Finset.equivBitIndices (x + y)).card := by
  classical
  by_cases hxy : x + y = 0
  · -- 情形 1：x + y = 0 ⟹ x = y = 0 ⟹ 两侧都是 0
    have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    subst hx0
    subst hy0
    have hE0 : Finset.equivBitIndices 0 = ∅ := by
      ext i
      simp
    rw [hE0]
    simp
  · -- 情形 2：x + y > 0
    have hKpos : 0 < (Finset.equivBitIndices (x + y)).card := by
      by_contra hcon
      push Not at hcon
      have hempty : Finset.equivBitIndices (x + y) = ∅ :=
        Finset.card_eq_zero.mp (by omega)
      have hsum : (Finset.equivBitIndices (x + y)).sum (fun i => 2 ^ i) = x + y := by simp
      rw [hempty, Finset.sum_empty] at hsum
      omega
    -- 头部：位置 0 的贡献至多 1
    have hT0 : ((Finset.equivBitIndices x ∪ Finset.equivBitIndices y).filter
        (fun t => t = 0)).card ≤ 1 := by
      have hsub : (Finset.equivBitIndices x ∪ Finset.equivBitIndices y).filter
          (fun t => t = 0) ⊆ {0} := by
        intro t ht
        simp only [Finset.mem_filter] at ht
        simp only [Finset.mem_singleton]
        exact ht.2
      calc ((Finset.equivBitIndices x ∪ Finset.equivBitIndices y).filter
            (fun t => t = 0)).card ≤ ({0} : Finset ℕ).card := Finset.card_le_card hsub
        _ = 1 := rfl
    -- 每块的界
    have hnotM : ∀ m : ℕ,
        l * (m + 1) ∉ Finset.equivBitIndices x ∪ Finset.equivBitIndices y := by
      intro m hmem
      have h1 := sparseBlock_bitAt_zero hx (by omega : 1 ≤ m + 1)
      have h2 := sparseBlock_bitAt_zero hy (by omega : 1 ≤ m + 1)
      rcases Finset.mem_union.mp hmem with h | h
      · have := (mem_binSupport_iff x (l * (m + 1))).mp h
        omega
      · have := (mem_binSupport_iff y (l * (m + 1))).mp h
        omega
    have hble : ∀ m : ℕ,
        ((Finset.equivBitIndices x ∪ Finset.equivBitIndices y) ∩ blockI l m).card ≤ l - 1 :=
      fun m => blockI_part_card_le hl (hnotM m)
    -- 块传递
    have hblock : ∀ m : ℕ,
        ((Finset.equivBitIndices x ∪ Finset.equivBitIndices y) ∩ blockI l m).Nonempty →
        ((Finset.equivBitIndices (x + y)) ∩ blockI l m).Nonempty := by
      intro m hne
      obtain ⟨t, ht⟩ := hne
      have hti : t ∈ Finset.equivBitIndices x ∪ Finset.equivBitIndices y
          ∧ t ∈ blockI l m := Finset.mem_inter.mp ht
      have hspec := mem_blockI.mp hti.2
      obtain ⟨s, hs1, hs2, hs3⟩ :=
        support_block_gives_bit hx hy hspec.1 hspec.2 hti.1
      exact ⟨s, Finset.mem_inter.mpr ⟨(mem_binSupport_iff (x + y) s).mpr hs3,
        mem_blockI.mpr ⟨hs1, hs2⟩⟩⟩
    -- 计数：T1 ≤ (l−1)·|S(x+y)|
    have hT1 : ((Finset.equivBitIndices x ∪ Finset.equivBitIndices y).filter
        (fun t => 1 ≤ t)).card ≤ (l - 1) * (Finset.equivBitIndices (x + y)).card :=
      card_filter_one_le_of_block hl hblock hble
    -- 头部与主体的分裂
    have hsplit : (Finset.equivBitIndices x ∪ Finset.equivBitIndices y).card
        = ((Finset.equivBitIndices x ∪ Finset.equivBitIndices y).filter
            (fun t => t = 0)).card
          + ((Finset.equivBitIndices x ∪ Finset.equivBitIndices y).filter
            (fun t => 1 ≤ t)).card := by
      have hdisj2 : Disjoint
          ((Finset.equivBitIndices x ∪ Finset.equivBitIndices y).filter
            (fun t => t = 0))
          ((Finset.equivBitIndices x ∪ Finset.equivBitIndices y).filter
            (fun t => 1 ≤ t)) := by
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        simp only [Finset.mem_filter] at ha1 ha2
        omega
      have hunion : (Finset.equivBitIndices x ∪ Finset.equivBitIndices y).filter
            (fun t => t = 0)
          ∪ (Finset.equivBitIndices x ∪ Finset.equivBitIndices y).filter
            (fun t => 1 ≤ t)
          = Finset.equivBitIndices x ∪ Finset.equivBitIndices y := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro (⟨hT, h0⟩ | ⟨hT, h1⟩)
          · exact hT
          · exact hT
        · intro hT
          rcases Nat.eq_zero_or_pos a with h0 | h1
          · exact Or.inl ⟨hT, h0⟩
          · exact Or.inr ⟨hT, by omega⟩
      calc (Finset.equivBitIndices x ∪ Finset.equivBitIndices y).card
          = ((Finset.equivBitIndices x ∪ Finset.equivBitIndices y).filter
              (fun t => t = 0)
            ∪ (Finset.equivBitIndices x ∪ Finset.equivBitIndices y).filter
              (fun t => 1 ≤ t)).card := by
            rw [hunion]
        _ = ((Finset.equivBitIndices x ∪ Finset.equivBitIndices y).filter
              (fun t => t = 0)).card
            + ((Finset.equivBitIndices x ∪ Finset.equivBitIndices y).filter
              (fun t => 1 ≤ t)).card :=
            Finset.card_union_of_disjoint hdisj2
    calc (Finset.equivBitIndices x ∪ Finset.equivBitIndices y).card
        = ((Finset.equivBitIndices x ∪ Finset.equivBitIndices y).filter
            (fun t => t = 0)).card
          + ((Finset.equivBitIndices x ∪ Finset.equivBitIndices y).filter
            (fun t => 1 ≤ t)).card := hsplit
      _ ≤ 1 + (l - 1) * (Finset.equivBitIndices (x + y)).card := by omega
      _ ≤ l * (Finset.equivBitIndices (x + y)).card :=
        aux_split (Finset.equivBitIndices (x + y)).card l (by omega) hKpos

/-! #### 稀疏块集合与 2-bounded -/

/-- NS 2008 Corollary 4.3 的集合 `X_l`：位置 `l·m`（`m ≥ 1`）全为 0 的整数集合。 -/
def SparseBlockSet (l : ℕ) : Set ℕ := {x | SparseBlock l x}

lemma sparseBlock_mem_iff {l x : ℕ} : x ∈ SparseBlockSet l ↔ SparseBlock l x := by
  simp [SparseBlockSet]

/-- 0 属于每个稀疏块集合。 -/
lemma zero_mem_SparseBlockSet (l : ℕ) : 0 ∈ SparseBlockSet l := by
  simp only [SparseBlockSet, Set.mem_ofPred_eq]
  intro m hm hmem
  have h1 : bitAt 0 (l * m) = 1 := (mem_binSupport_iff 0 (l * m)).mp hmem
  have h2 : bitAt 0 (l * m) = 0 := by simp [bitAt]
  omega

/-- **NS 2008 Corollary 4.3（机制部分）**：稀疏块集合 `X_l` 的每个加法基都是 2-bounded，
    界函数为 `f(k) = l·k`。 -/
theorem sparseBlock_isBoundedBy {l : ℕ} (hl : 0 < l) {A : Set ℕ}
    (hA : ∀ a ∈ A, SparseBlock l a)
    (hBasis : ∀ n : ℕ, ∃ x ∈ A, ∃ y ∈ A, n = x + y) :
    IsBoundedBy A (fun k => l * k) := by
  intro n
  obtain ⟨x, hx, y, hy, hn⟩ := hBasis n
  refine ⟨x, hx, y, hy, hn, ?_⟩
  have hle := support_block_le (hA x hx) (hA y hy) hl
  rw [← hn] at hle
  exact hle

end ErdosTuran
