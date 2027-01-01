import Mathlib.Combinatorics.Colex
import Mathlib.Data.Nat.Bitwise

/-!
# 二进制位、进位与支撑局部化（M3 第四阶段）

设 `S(n) = Finset.equivBitIndices n` 为二进制支撑（即 `n = ∑_{i∈S(n)} 2^i`）。
本文件建立 `x + y = n` 时 `S(x) ∪ S(y)` 相对于 `S(n)` 的精确局部化，
这是 Nešetřil–Serra Theorem 2 / 4.1 的算术内核：

* `bitAt n i = (n / 2^i) % 2 ∈ {0,1}`，且 `i ∈ S(n) ↔ bitAt n i = 1`；
* 进位 `carry x y m` 满足 `carry x y m ≤ 1` 与逐位加法恒等式
  `bitAt x m + bitAt y m + carry x y m = bitAt (x+y) m + 2 * carry x y (m+1)`；
* `support_hits_interval`：每个 `k ∈ S(n)` 都使 `S(x) ∪ S(y)` 在 `{k-1, k}` 中有元素；
* `support_localized`：每个 `t ∈ S(x) ∪ S(y)` 都满足 `k - t ≤ |S(x) ∪ S(y)|`，
  其中 `k = min { k' ∈ S(n) : t ≤ k' }`，故 `S(x) ∪ S(y) ⊆ ⋃_{k∈S(n)} [k-B, k]`
  （`B = |S(x) ∪ S(y)|`）。

零 sorry、零自定义 axiom。
-/

namespace ErdosTuran

/-- 第 `i` 个二进制位（取值 0 或 1）。 -/
def bitAt (n i : ℕ) : ℕ := n / 2 ^ i % 2

/-- 二进制支撑与 `bitAt` 的桥梁。 -/
lemma mem_binSupport_iff (n i : ℕ) :
    i ∈ Finset.equivBitIndices n ↔ bitAt n i = 1 := by
  simp [bitAt, Finset.equivBitIndices_apply, Nat.mem_bitIndices, Nat.testBit,
    Nat.shiftRight_eq_div_pow]

lemma bitAt_lt_two (n i : ℕ) : bitAt n i < 2 := Nat.mod_lt _ (by omega)

lemma bitAt_le_one (n i : ℕ) : bitAt n i ≤ 1 := by
  have := bitAt_lt_two n i
  omega

/-- `n / 2^i = bitAt n i + 2 * (n / 2^(i+1))`。 -/
lemma div_two_pow_succ (n i : ℕ) :
    n / 2 ^ i = bitAt n i + 2 * (n / 2 ^ (i + 1)) := by
  have hp : 2 ^ (i + 1) = 2 ^ i * 2 := by rw [pow_succ]
  rw [hp, ← Nat.div_div_eq_div_mul]
  have hmod : (n / 2 ^ i) % 2 = bitAt n i := rfl
  have h := Nat.div_add_mod (n / 2 ^ i) 2
  omega

/-- 二进制加法进位：`carry x y 0 = 0`，`carry x y (m+1) = (bx_m + by_m + carry x y m) / 2`。 -/
def carry (x y : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => (bitAt x m + bitAt y m + carry x y m) / 2

lemma carry_le_one (x y : ℕ) : ∀ m, carry x y m ≤ 1
  | 0 => by simp [carry]
  | m + 1 => by
      have hx := bitAt_le_one x m
      have hy := bitAt_le_one y m
      have hc := carry_le_one x y m
      have hdiv : (bitAt x m + bitAt y m + carry x y m) / 2 ≤ 3 / 2 :=
        Nat.div_le_div_right (by omega)
      simpa [carry] using hdiv

/-- 关键截断恒等式：`x/2^m + y/2^m + carry x y m = (x+y)/2^m`。 -/
lemma div_add_div_add_carry (x y : ℕ) : ∀ m,
    x / 2 ^ m + y / 2 ^ m + carry x y m = (x + y) / 2 ^ m
  | 0 => by simp [carry]
  | m + 1 => by
      have hIH := div_add_div_add_carry x y m
      have hx := div_two_pow_succ x m
      have hy := div_two_pow_succ y m
      have hxy := div_two_pow_succ (x + y) m
      have hc1 := carry_le_one x y m
      have hx1 := bitAt_le_one x m
      have hy1 := bitAt_le_one y m
      have hbm : bitAt x m + bitAt y m + carry x y m ≤ 3 := by omega
      have hcarry : carry x y (m + 1) = (bitAt x m + bitAt y m + carry x y m) / 2 := rfl
      have hmod := Nat.div_add_mod (bitAt x m + bitAt y m + carry x y m) 2
      -- 由 (bit_x + bit_y + carry_m) 的偶奇分解推出截断恒等式
      have hD : x / 2 ^ m + y / 2 ^ m + carry x y m =
          bitAt x m + bitAt y m + carry x y m + 2 * (x / 2 ^ (m + 1) + y / 2 ^ (m + 1)) := by
        omega
      have hE : (x + y) / 2 ^ m =
          bitAt (x + y) m + 2 * ((x + y) / 2 ^ (m + 1)) := hxy
      -- carry_{m+1} 与 bitAt(x+y) m 由模 2 相同给出
      have hpar : (bitAt x m + bitAt y m + carry x y m) % 2 = bitAt (x + y) m := by
        have h2 : (x + y) / 2 ^ m % 2 = bitAt (x + y) m := rfl
        omega
      simp only [carry]
      omega

/-- 逐位加法恒等式（含进位）。 -/
lemma carry_add_eq (x y m : ℕ) :
    bitAt x m + bitAt y m + carry x y m =
      bitAt (x + y) m + 2 * carry x y (m + 1) := by
  have h0 := div_add_div_add_carry x y m
  have h1 := div_add_div_add_carry x y (m + 1)
  have hx := div_two_pow_succ x m
  have hy := div_two_pow_succ y m
  have hxy := div_two_pow_succ (x + y) m
  omega

/-- 几何求和：`∑_{i<t} 2^i = 2^t - 1`。 -/
lemma sum_range_two_pow (t : ℕ) : (Finset.range t).sum (fun i => 2 ^ i) = 2 ^ t - 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have hp : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by omega)
      omega

/-- 逐位进位的 0/1 判定（抽象变量形式，便于 omega 处理）。 -/
lemma carry_bit_sum_iff {a b c d : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1)
    (heq : a + b + c = 2 * d) : d = 1 ↔ 1 ≤ a + b := by omega

/-- 前一位进位为 1 且当前位和为 0 时，当前位进位仍为 1 且两数该位恰一为 1。 -/
lemma carry_bit_sum_of_prev {a b c d : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (hc : c = 1) (hd : d ≤ 1)
    (heq : a + b + c = 2 * d) : d = 1 ∧ a + b = 1 := by omega

/-! #### 支撑局部化 -/

/-- 若 `k ∈ S(x+y)`，则 `S(x) ∪ S(y)` 在 `{k-1, k}` 中命中。 -/
lemma support_hits_interval {x y k : ℕ}
    (hk : k ∈ Finset.equivBitIndices (x + y)) :
    ∃ t ∈ (Finset.equivBitIndices x ∪ Finset.equivBitIndices y), t = k ∨ k > 0 ∧ t = k - 1 := by
  have hbn : bitAt (x + y) k = 1 := (mem_binSupport_iff (x + y) k).mp hk
  have heq := carry_add_eq x y k
  have hbx1 := bitAt_le_one x k
  have hby1 := bitAt_le_one y k
  have hck1 := carry_le_one x y k
  by_cases htop : bitAt x k = 0 ∧ bitAt y k = 0
  · rcases htop with ⟨hx0, hy0⟩
    by_cases hk0 : k = 0
    · subst k
      simp [carry] at heq
      omega
    · have hck : carry x y k = 1 := by
        have hc0 : carry x y 0 = 0 := rfl
        omega
      have hprev : 1 ≤ bitAt x (k - 1) + bitAt y (k - 1) := by
        have hcdef : carry x y k = (bitAt x (k - 1) + bitAt y (k - 1) + carry x y (k - 1)) / 2 := by
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero hk0
          rfl
        have hcprev := carry_le_one x y (k - 1)
        have hxb' := bitAt_lt_two x (k - 1)
        have hyb' := bitAt_lt_two y (k - 1)
        omega
      by_cases hxprev : bitAt x (k - 1) = 0
      · refine ⟨k - 1, ?_, Or.inr ⟨by omega, rfl⟩⟩
        simp only [Finset.mem_union]
        right
        have hyb' := bitAt_lt_two y (k - 1)
        exact (mem_binSupport_iff y (k - 1)).mpr (by omega)
      · refine ⟨k - 1, ?_, Or.inr ⟨by omega, rfl⟩⟩
        simp only [Finset.mem_union]
        left
        have hxb' := bitAt_lt_two x (k - 1)
        exact (mem_binSupport_iff x (k - 1)).mpr (by omega)
  · by_cases hx1 : bitAt x k = 1
    · refine ⟨k, ?_, Or.inl rfl⟩
      simp only [Finset.mem_union]
      left
      exact (mem_binSupport_iff x k).mpr hx1
    · refine ⟨k, ?_, Or.inl rfl⟩
      simp only [Finset.mem_union]
      right
      exact (mem_binSupport_iff y k).mpr (by
        have := bitAt_lt_two y k
        omega)

/-- 若 `t ∈ S(x) ∪ S(y)`，则存在 `k ∈ S(x+y)` 使 `t ≤ k` 且 `k - t ≤ |S(x) ∪ S(y)|`。 -/
lemma support_localized {x y t : ℕ}
    (ht : t ∈ Finset.equivBitIndices x ∪ Finset.equivBitIndices y) :
    ∃ k ∈ Finset.equivBitIndices (x + y), t ≤ k ∧
      k - t ≤ (Finset.equivBitIndices x ∪ Finset.equivBitIndices y).card := by
  let T := Finset.equivBitIndices x ∪ Finset.equivBitIndices y
  let K := Finset.equivBitIndices (x + y)
  have hxy_sum : (Finset.equivBitIndices (x + y)).sum (fun i => 2 ^ i) = x + y :=
    by simp
  have hx_sum : (Finset.equivBitIndices x).sum (fun i => 2 ^ i) = x :=
    by simp
  have hy_sum : (Finset.equivBitIndices y).sum (fun i => 2 ^ i) = y :=
    by simp
  have ht_le_xy : 2 ^ t ≤ x + y := by
    have ht' : t ∈ Finset.equivBitIndices x ∨ t ∈ Finset.equivBitIndices y :=
      Finset.mem_union.mp ht
    rcases ht' with htx | hty
    · have hle : 2 ^ t ≤ x := by
        rw [← hx_sum]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) htx
      omega
    · have hle : 2 ^ t ≤ y := by
        rw [← hy_sum]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hty
      omega
  have hex : ∃ k ∈ K, t ≤ k := by
    by_contra hno
    push Not at hno
    have hlt : x + y < 2 ^ t := by
      rw [← hxy_sum]
      calc
        K.sum (fun i => 2 ^ i) ≤ (Finset.range t).sum (fun i => 2 ^ i) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro i hiK
            simp only [Finset.mem_range]
            exact hno i hiK
          · intro i _ _
            exact Nat.zero_le _
        _ = 2 ^ t - 1 := sum_range_two_pow t
        _ < 2 ^ t := by
          have hp : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by omega)
          omega
    omega
  let Kt : Finset ℕ := K.filter (fun k => t ≤ k)
  have hKtne : Kt.Nonempty := by
    obtain ⟨k, hkK, htk⟩ := hex
    exact ⟨k, Finset.mem_filter.mpr ⟨hkK, htk⟩⟩
  let k := Kt.min' hKtne
  have hkK : k ∈ K := (Finset.mem_filter.mp (Finset.min'_mem Kt hKtne)).1
  have htk : t ≤ k := (Finset.mem_filter.mp (Finset.min'_mem Kt hKtne)).2
  have hnobit : ∀ s, t ≤ s → s < k → bitAt (x + y) s = 0 := by
    intro s hts hsk
    have hsnot : s ∉ K := by
      intro hsK
      have hsKt : s ∈ Kt := Finset.mem_filter.mpr ⟨hsK, hts⟩
      have hle : k ≤ s := Finset.min'_le Kt s hsKt
      omega
    exact (by
      by_contra h1
      have : bitAt (x + y) s = 1 := by
        have hlt2 := bitAt_lt_two (x + y) s
        omega
      exact hsnot ((mem_binSupport_iff (x + y) s).mpr this))
  have hcarry_one : ∀ d, t + d < k → carry x y (t + d + 1) = 1 := by
    intro d
    induction d with
    | zero =>
        intro hsk
        have heq := carry_add_eq x y t
        rw [hnobit t (by omega) hsk] at heq
        have hbx := bitAt_le_one x t
        have hby := bitAt_le_one y t
        have hct := carry_le_one x y t
        have hbt : 1 ≤ bitAt x t + bitAt y t := by
          have ht' : t ∈ Finset.equivBitIndices x ∨ t ∈ Finset.equivBitIndices y :=
            Finset.mem_union.mp ht
          rcases ht' with htx | hty
          · have := (mem_binSupport_iff x t).mp htx
            omega
          · have := (mem_binSupport_iff y t).mp hty
            omega
        exact (carry_bit_sum_iff hbx hby hct (carry_le_one x y (t + 1)) (by simpa using heq)).mpr hbt
    | succ d ih =>
        intro hsk
        have ih' := ih (by omega)
        have heq := carry_add_eq x y (t + d + 1)
        rw [hnobit (t + d + 1) (by omega) hsk] at heq
        have hbx := bitAt_le_one x (t + d + 1)
        have hby := bitAt_le_one y (t + d + 1)
        have hct := carry_le_one x y (t + d + 1)
        exact (carry_bit_sum_of_prev hbx hby ih' (carry_le_one x y (t + d + 1 + 1))
          (by simpa using heq)).1
  have hsub : (Finset.Ico t k) ⊆ T := by
    intro s hs
    have hts : t ≤ s := (Finset.mem_Ico.mp hs).1
    have hsk : s < k := (Finset.mem_Ico.mp hs).2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hts
    have heq := carry_add_eq x y (t + d)
    rw [hnobit (t + d) (by omega) hsk] at heq
    have hc := hcarry_one d hsk
    have hsum : 1 ≤ bitAt x (t + d) + bitAt y (t + d) :=
      (carry_bit_sum_iff (bitAt_le_one x (t + d)) (bitAt_le_one y (t + d))
        (carry_le_one x y (t + d)) (carry_le_one x y (t + d + 1)) (by simpa using heq)).mp hc
    have hbx := bitAt_le_one x (t + d)
    have hby := bitAt_le_one y (t + d)
    have hct := carry_le_one x y (t + d)
    by_cases hx1 : bitAt x (t + d) = 1
    · exact Finset.mem_union.mpr (Or.inl ((mem_binSupport_iff x (t + d)).mpr hx1))
    · exact Finset.mem_union.mpr (Or.inr ((mem_binSupport_iff y (t + d)).mpr (by omega)))
  refine ⟨k, hkK, htk, ?_⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hcard
  omega

end ErdosTuran
