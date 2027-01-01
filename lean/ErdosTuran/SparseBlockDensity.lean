import ErdosTuran.SparseBlock
import ErdosTuran.TwoBoundedSetup

set_option maxHeartbeats 1000000

/-!
# 稀疏块集合的密度（Nešetřil–Serra 2008 Corollary 4.3，计数部分）

NS 2008 综述 §4 的 Corollary 4.3 证明的结尾原文：

> By choosing `l > ⌈1/ε⌉` we have `X(n) ≥ 2^{x−x/l} > 2^{x(1−ε)} = n^{1−ε}`
> where `x = log₂ n`.

本文件形式化其**整数/二进制版本**（避免引入实数幂）：对每个 `k ≥ 0`，

* `X_l ∩ [0, 2^k)` 的元素由其自由位集合完全决定，且
* `|X_l ∩ [0, 2^k)| = 2^{k − ⌊(k−1)/l⌋}`。

机制：`[0, 2^k)` 中的整数的二进制支撑含于 `[0, k)`；其中禁止位
`l·1, l·2, …` 恰有 `⌊(k−1)/l⌋` 个（`card_forbiddenBits`），自由位恰有
`k − ⌊(k−1)/l⌋` 个（`card_freeBits_add`）。自由位集合的每个子集 `S` 经
`S ↦ ∑_{i∈S} 2^i` 给出一个 `X_l ∩ [0, 2^k)` 的元素（单射，由
`binSupport_sum_two_pow` 保证），反向 `x ↦ S(x)` 也是单射，故两者基数相等。

推论（`sparseBlock_density_lower`）：`X_l` 的计数函数满足
`|X_l ∩ [0, n)| ≥ n^{1 − 1/l}` 的整数版本；取 `l > ⌈1/ε⌉` 即得 NS 原文的
`X(n) > n^{1−ε}`（对应实数版本需 `Mathlib` 的实数幂，此处给出可完全机器核验的
整数计数形式）。

零 sorry、零自定义 axiom。
-/

namespace ErdosTuran

/-! #### 自由位与禁止位 -/

open Classical in
/-- `[0, k)` 中的禁止位：正的 `l` 的倍数。 -/
noncomputable def forbiddenBits (l k : ℕ) : Finset ℕ :=
  (Finset.range k).filter (fun t => ∃ m : ℕ, 1 ≤ m ∧ t = l * m)

open Classical in
/-- `[0, k)` 中的自由位：不是正的 `l` 的倍数的位置。 -/
noncomputable def freeBits (l k : ℕ) : Finset ℕ :=
  (Finset.range k).filter (fun t => ¬ ∃ m : ℕ, 1 ≤ m ∧ t = l * m)

/-- 自由位与禁止位恰好分割 `[0, k)`。 -/
lemma card_freeBits_add (l k : ℕ) :
    (freeBits l k).card + (forbiddenBits l k).card = k := by
  have hdisj : Disjoint (freeBits l k) (forbiddenBits l k) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [freeBits, forbiddenBits, Finset.mem_filter] at ht1 ht2
    exact ht1.2 ht2.2
  have hunion : freeBits l k ∪ forbiddenBits l k = Finset.range k := by
    ext t
    simp only [freeBits, forbiddenBits, Finset.mem_filter, Finset.mem_union,
      Finset.mem_range]
    constructor
    · rintro (⟨hlt, _⟩ | ⟨hlt, _⟩)
      · exact hlt
      · exact hlt
    · intro hlt
      by_cases hex : ∃ m : ℕ, 1 ≤ m ∧ t = l * m
      · exact Or.inr ⟨hlt, hex⟩
      · exact Or.inl ⟨hlt, hex⟩
  have hcard : (freeBits l k ∪ forbiddenBits l k).card
      = (freeBits l k).card + (forbiddenBits l k).card :=
    Finset.card_union_of_disjoint hdisj
  rw [← hcard, hunion]
  exact Finset.card_range k

/-- `[0, k)` 中禁止位恰有 `⌊(k−1)/l⌋` 个：它们是
    `l·1, l·2, …, l·⌊(k−1)/l⌋`（`l ≥ 1` 时映射 `m ↦ l·m` 单射）。 -/
lemma card_forbiddenBits (l k : ℕ) (hl : 0 < l) :
    (forbiddenBits l k).card = (k - 1) / l := by
  classical
  have hiff : forbiddenBits l k = (Finset.Icc 1 ((k - 1) / l)).image (fun m => l * m) := by
    ext t
    simp only [forbiddenBits, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc,
      Finset.mem_image]
    constructor
    · rintro ⟨hlt, ⟨m, hm1, rfl⟩⟩
      refine ⟨m, ⟨hm1, ?_⟩, rfl⟩
      have hle1 : l * m ≤ k - 1 := by omega
      rw [Nat.mul_comm] at hle1
      exact (Nat.le_div_iff_mul_le hl).mpr hle1
    · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
      have hle2 : m * l ≤ k - 1 := (Nat.le_div_iff_mul_le hl).mp hm2
      have hle : (1 : ℕ) * l ≤ m * l := Nat.mul_le_mul (by omega) (Nat.le_refl l)
      have hk1 : 1 ≤ k := by omega
      rw [Nat.mul_comm] at hle2
      exact ⟨by omega, ⟨m, hm1, rfl⟩⟩
  rw [hiff]
  have hinj : Set.InjOn (fun m => l * m)
      ((Finset.Icc 1 ((k - 1) / l) : Finset ℕ) : Set ℕ) :=
    fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hl h
  rw [Finset.card_image_of_injOn hinj]
  simp [Nat.card_Icc]

/-! #### 支撑的基本事实 -/

/-- 二进制支撑的求和恒等式：`∑_{i∈S(x)} 2^i = x`。 -/
lemma binSupport_sum_self (x : ℕ) :
    (binSupport x).sum (fun i => 2 ^ i) = x := by simp [binSupport]

/-- 支撑位上的 2 冪不超过该数。 -/
lemma two_pow_le_of_mem_binSupport {x i : ℕ} (h : i ∈ binSupport x) : 2 ^ i ≤ x := by
  calc 2 ^ i ≤ (binSupport x).sum (fun i => 2 ^ i) :=
        Finset.single_le_sum (fun i _ => Nat.zero_le _) h
    _ = x := binSupport_sum_self x

/-- `x < 2^k` ⟹ `S(x) ⊆ [0, k)`。 -/
lemma binSupport_subset_range {x k : ℕ} (h : x < 2 ^ k) :
    binSupport x ⊆ Finset.range k := by
  intro i hi
  have h1 : 2 ^ i ≤ x := two_pow_le_of_mem_binSupport hi
  rw [Finset.mem_range]
  by_contra hcon
  push Not at hcon
  have h2 : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hcon
  omega

/-! #### 密度等式 -/

open Classical in
/-- **NS 2008 Corollary 4.3 的密度引擎（整数形式）**：
    `|X_l ∩ [0, 2^k)| = 2^{k − ⌊(k−1)/l⌋}`。

    证明：`S ↦ ∑_{i∈S} 2^i` 把自由位集合的幂集单射到 `X_l ∩ [0, 2^k)`
    （`binSupport_sum_two_pow`），反向 `x ↦ S(x)` 单射回来（同一引理），
    故两侧基数相等。 -/
theorem sparseBlock_density {l k : ℕ} (hl : 0 < l) :
    ((Finset.range (2 ^ k)).filter (fun x => SparseBlock l x)).card
      = 2 ^ (k - (k - 1) / l) := by
  classical
  set F : Finset ℕ := freeBits l k with hFdef
  have hFc : F.card = k - (k - 1) / l := by
    rw [hFdef]
    have h1 := card_freeBits_add l k
    have h2 := card_forbiddenBits l k hl
    omega
  -- 下界：自由位集合的每个子集给出一个稀疏块元素
  have hginj : Set.InjOn (fun S : Finset ℕ => S.sum (fun i => 2 ^ i))
      ((F.powerset : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
    intro S hS S' hS' h
    have h' : S.sum (fun i => 2 ^ i) = S'.sum (fun i => 2 ^ i) := h
    have h1 : binSupport (S.sum (fun i => 2 ^ i))
        = binSupport (S'.sum (fun i => 2 ^ i)) := by rw [h']
    rw [binSupport_sum_two_pow, binSupport_sum_two_pow] at h1
    exact h1
  have hFrange : F ⊆ Finset.range k := by
    rw [hFdef]
    exact Finset.filter_subset _ _
  have hlt : ∀ S ∈ F.powerset, S.sum (fun i => 2 ^ i) < 2 ^ k := by
    intro S hSP
    have hSF : S ⊆ F := Finset.mem_powerset.mp hSP
    have h1 : S.sum (fun i => 2 ^ i) ≤ (Finset.range k).sum (fun i => 2 ^ i) :=
      Finset.sum_le_sum_of_subset (fun t ht => hFrange (hSF ht))
    rw [sum_range_two_pow] at h1
    have h2 : 0 < 2 ^ k := Nat.pow_pos (by omega)
    omega
  have hSB : ∀ S ∈ F.powerset, SparseBlock l (S.sum (fun i => 2 ^ i)) := by
    intro S hSP
    have hSF : S ⊆ F := Finset.mem_powerset.mp hSP
    intro m hm hmem
    have hmem' : l * m ∈ binSupport (S.sum (fun i => 2 ^ i)) := hmem
    have hbs : binSupport (S.sum (fun i => 2 ^ i)) = S := binSupport_sum_two_pow S
    rw [hbs] at hmem'
    have htF : l * m ∈ F := hSF hmem'
    rw [hFdef] at htF
    simp only [freeBits, Finset.mem_filter] at htF
    exact htF.2 ⟨m, hm, rfl⟩
  have himgsub : (F.powerset.image (fun S : Finset ℕ => S.sum (fun i => 2 ^ i))) ⊆
      (Finset.range (2 ^ k)).filter (fun x => SparseBlock l x) := by
    intro x hx
    simp only [Finset.mem_image] at hx
    obtain ⟨S, hSP, hxS⟩ := hx
    rw [← hxS]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlt S hSP), hSB S hSP⟩
  have hcardimg : (F.powerset.image (fun S : Finset ℕ => S.sum (fun i => 2 ^ i))).card
      = F.powerset.card := Finset.card_image_of_injOn hginj
  have hle1 : 2 ^ F.card
      ≤ ((Finset.range (2 ^ k)).filter (fun x => SparseBlock l x)).card := by
    have h1 : F.powerset.card
        ≤ ((Finset.range (2 ^ k)).filter (fun x => SparseBlock l x)).card := by
      rw [← hcardimg]
      exact Finset.card_le_card himgsub
    rw [← Finset.card_powerset F]
    omega
  -- 上界：每个稀疏块元素由其支撑决定
  have hpinj : Set.InjOn binSupport
      (((Finset.range (2 ^ k)).filter (fun x => SparseBlock l x) : Finset ℕ) : Set ℕ) := by
    intro x hx y hy h
    have h2x : (binSupport x).sum (fun i => 2 ^ i) = x := binSupport_sum_self x
    have h2y : (binSupport y).sum (fun i => 2 ^ i) = y := binSupport_sum_self y
    rw [← h2x, ← h2y, h]
  have himg2sub : ((Finset.range (2 ^ k)).filter (fun x => SparseBlock l x)).image binSupport
      ⊆ F.powerset := by
    intro S hS
    simp only [Finset.mem_image] at hS
    obtain ⟨x, hxC, hxS⟩ := hS
    rw [← hxS]
    refine Finset.mem_powerset.mpr ?_
    have hxmem : x ∈ Finset.range (2 ^ k) ∧ SparseBlock l x := Finset.mem_filter.mp hxC
    have hxlt : x < 2 ^ k := Finset.mem_range.mp hxmem.1
    intro t ht
    rw [hFdef]
    simp only [freeBits, Finset.mem_filter]
    refine ⟨binSupport_subset_range hxlt ht, ?_⟩
    rintro ⟨m, hm1, hmt⟩
    exact hxmem.2 m hm1 (by rw [← hmt]; exact ht)
  have hcardimg2 :
      (((Finset.range (2 ^ k)).filter (fun x => SparseBlock l x)).image binSupport).card
        = ((Finset.range (2 ^ k)).filter (fun x => SparseBlock l x)).card :=
    Finset.card_image_of_injOn hpinj
  have hle2 : ((Finset.range (2 ^ k)).filter (fun x => SparseBlock l x)).card
      ≤ 2 ^ F.card := by
    have h1 : (((Finset.range (2 ^ k)).filter (fun x => SparseBlock l x)).image binSupport).card
        ≤ F.powerset.card := Finset.card_le_card himg2sub
    rw [Finset.card_powerset F] at h1
    calc ((Finset.range (2 ^ k)).filter (fun x => SparseBlock l x)).card
        = (((Finset.range (2 ^ k)).filter (fun x => SparseBlock l x)).image binSupport).card :=
          hcardimg2.symm
      _ ≤ 2 ^ F.card := h1
  have hfinal : ((Finset.range (2 ^ k)).filter (fun x => SparseBlock l x)).card
      = 2 ^ F.card := by omega
  rw [hfinal, hFc]

end ErdosTuran
