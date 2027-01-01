import ErdosTuran.SparseBlockD

set_option maxHeartbeats 1000000

/-!
# `d`-进稀疏块的精确密度（NS 2008 Corollary 4.3 计数部分的 `d`-进版，候选 D‑H）

NS 2008 综述 §4 在 Corollary 4.3 证明结尾原文：

> By choosing `l > ⌈1/ε⌉` we have `X(n) ≥ 2^{x−x/l} > 2^{x(1−ε)} = n^{1−ε}`
> where `x = log₂ n`；
> The proof of Theorem 4.1 easily extends to `d`-adic expansions with `d ≥ 2`.

本文件把第三十六轮二进制密度引擎 `sparseBlock_density`
（`|X_l ∩ [0,2^k)| = 2^{k−⌊(k−1)/l⌋}`）**逐字平移**到任意底数 `d ≥ 2`：

* **`d`-进精确密度**：`|X_{d,l} ∩ [0,d^k)| = d^{k−⌊(k−1)/l⌋}`——
  禁止位 `l·1, l·2, …` 在 `[0,k)` 中恰有 `⌊(k−1)/l⌋` 个，其余 `k−⌊(k−1)/l⌋`
  个位置（每个可取系数 `0..d−1` 共 `d` 种）完全自由。

* **证明结构（递归乘积双射，比二进制版的双集合单射更省力）**：
  * 强制零位步（`k−1 = l·m`）：`[d^{k−1}, d^k) ∩ X_{d,l} = ∅`（位 `k−1`
    系数非零），故计数不变——集合相等，无需平移引理；
  * 自由位步（`k−1` 非 `l·m` 型）：`X_{d,l} ∩ [0,d·d^{k−1})` 恰是
    `{(c, u) ↦ c·d^{k−1} + u : c < d, u ∈ X_{d,l} ∩ [0,d^{k−1})}` 的像——
    平移引理 `dDigit_add_d_pow_of_ne`（加 `c·d^j` 不改变第 `i ≠ j` 位系数）
    给出双向，除法引理给出单射，`Finset.card_product` 给出
    `card(k) = d·card(k−1)`；
  * 指数递归 `d^{k−⌊(k−1)/l⌋}`：强制位步 `⌊(k−1)/l⌋` 与 `⌊(k−2)/l⌋` 差 1
    （`k−1 = l·m` 时 `⌊(k−1)/l⌋ = m`、`⌊(k−2)/l⌋ = m−1`），自由位步相等。

* **与二进制版的结构差异**：二进制版用「支撑求和恒等式
  `Σ_{i∈S(x)} 2^i = x` + 支撑提取 `binSupport(Σ_{i∈S} 2^i) = S`」构造双射；
  `d`-进系数取值 `0..d−1` 非二元，支撑求和不还原原数——本轮改用**递归计数**，
  只需平移引理（`dDigit_add_d_pow_of_ne`）与除法引理，完全避开系数唯一性。

零 sorry、零自定义 axiom。
-/

namespace ErdosTuran

/-! #### 基础除法引理 -/

/-- 除法引理：`a·e / e = a`（`e > 0`）。

    用 `Nat.le_div_iff_mul_le` 与 `Nat.mul_div_le` 双向夹逼闭合
    （core 无 `Nat.mul_div_cancel_left` 的可直接应用形式）。 -/
lemma div_mul_cancel {a e : ℕ} (he : 0 < e) : a * e / e = a := by
  have h1 : a ≤ a * e / e := (Nat.le_div_iff_mul_le he).mpr (Nat.le_refl _)
  have h2 : a * e / e ≤ a := by
    refine Nat.le_of_mul_le_mul_right ?_ he
    have h3 := Nat.mul_div_le (a * e) e
    have heq : e * (a * e / e) = a * e / e * e := Nat.mul_comm e (a * e / e)
    omega
  omega

/-- 除法引理：`(a·e + u) / e = a`（`u < e`）。 -/
lemma div_mul_add_lt {a u e : ℕ} (he : 0 < e) (hu : u < e) :
    (a * e + u) / e = a := by
  have h1 : a ≤ (a * e + u) / e := by
    refine (Nat.le_div_iff_mul_le he).mpr ?_
    have heq : e * a = a * e := Nat.mul_comm e a
    omega
  have h2 : (a * e + u) / e < a + 1 := by
    refine (Nat.div_lt_iff_lt_mul he).mpr ?_
    have hexp : (a + 1) * e = a * e + e := by rw [Nat.add_mul, Nat.one_mul]
    omega
  omega

/-! #### 平移引理：加 `c·d^j` 不改变其余位的系数 -/

/-- **平移引理**：`c < d`、`u < d^j`、`i ≠ j` 时，
    加上 `c·d^j` 不改变第 `i` 位的 `d`-进系数。

    `i < j`：`c·d^j = d^i·(c·d^{j−i})` 是 `d^{i+1}` 的倍数，
    除以 `d^i` 后余 `d` 的倍数被 `% d` 吸收；
    `i > j`：两侧截断系数皆为 0。 -/
lemma dDigit_add_d_pow_of_ne {d : ℕ} (hd : 1 < d) {c u j i : ℕ} (hc : c < d)
    (hu : u < d ^ j) (hij : i ≠ j) :
    dDigit d (c * d ^ j + u) i = dDigit d u i := by
  rcases Nat.lt_or_ge i j with hlt | hge
  · -- i < j：c·d^j 是 d^(i+1) 的倍数
    have hdp : 0 < d ^ j := by
      have := Nat.one_le_pow j d (by omega)
      omega
    have hji : i + (j - i) = j := by omega
    have hpow : d ^ j = d ^ i * d ^ (j - i) := by
      rw [← Nat.pow_add d i (j - i), hji]
    have hmul : c * d ^ j = d ^ i * (c * d ^ (j - i)) := by
      rw [hpow, ← Nat.mul_assoc c (d ^ i) (d ^ (j - i)), Nat.mul_comm c (d ^ i),
        Nat.mul_assoc]
    have hdpi : 0 < d ^ i := by
      have := Nat.one_le_pow i d (by omega)
      omega
    have hdiv : (c * d ^ j + u) / d ^ i = c * d ^ (j - i) + u / d ^ i := by
      rw [hmul, Nat.mul_add_div hdpi]
    have hji1 : 1 ≤ j - i := by omega
    have hp1 : d ^ (j - i) = d ^ (j - i - 1) * d := by
      have hps : d ^ ((j - i - 1) + 1) = d ^ (j - i - 1) * d :=
        Nat.pow_succ d (j - i - 1)
      conv_lhs =>
        rw [show j - i = (j - i - 1) + 1 from by omega]
      rw [hps]
    have hmul2 : c * d ^ (j - i) = c * d ^ (j - i - 1) * d := by
      rw [hp1, ← Nat.mul_assoc]
    simp only [dDigit]
    rw [hdiv, hmul2, Nat.add_comm (c * d ^ (j - i - 1) * d) (u / d ^ i),
      Nat.add_mul_mod_self_right]
  · -- i > j：两侧截断系数皆为 0
    have hj1 : j + 1 ≤ i := by omega
    have hdp2 : 0 < d := by omega
    have h1 : c * d ^ j + d ^ j ≤ d * d ^ j := by
      have hle : (c + 1) * d ^ j ≤ d * d ^ j :=
        Nat.mul_le_mul (by omega) (Nat.le_refl _)
      rw [Nat.succ_mul c (d ^ j)] at hle
      exact hle
    have h2 : d * d ^ j = d ^ (j + 1) := by
      have hps : d ^ (j + 1) = d ^ j * d := Nat.pow_succ d j
      rw [hps, Nat.mul_comm (d ^ j) d]
    have h3 : d ^ (j + 1) ≤ d ^ i := Nat.pow_le_pow_right hdp2 hj1
    have h4 : c * d ^ j + u < d ^ i := by omega
    simp only [dDigit]
    rw [Nat.div_eq_of_lt h4]
    have h5 : d ^ j ≤ d ^ i := Nat.pow_le_pow_right hdp2 (by omega)
    have h6 : u < d ^ i := by omega
    have hR' : u / d ^ i % d = 0 := by
      have hR := dDigit_zero_of_lt hd h6
      simpa [dDigit] using hR
    rw [hR', Nat.zero_mod]

/-- 小于 `d^l` 的数都是 `d`-进稀疏块成员（`[l, ∞)` 位系数全零）。 -/
lemma sparseBlockD_of_lt {d l x : ℕ} (hd : 2 ≤ d) (_hl : 0 < l) (hx : x < d ^ l) :
    SparseBlockD d l x := by
  intro m hm1
  simp only [dDigit]
  have h1 : 1 * l ≤ m * l := Nat.mul_le_mul (by omega) (Nat.le_refl l)
  have h2 : 1 * l = l := Nat.one_mul l
  have h3 : m * l = l * m := Nat.mul_comm m l
  have h4 : l ≤ l * m := by omega
  have h5 : d ^ l ≤ d ^ (l * m) := Nat.pow_le_pow_right (by omega) h4
  have h6 : x < d ^ (l * m) := by omega
  rw [Nat.div_eq_of_lt h6]
  simp

/-! #### `d`-进密度等式 -/

/-- 除法与倍数位置的联系：`j = l·m`（`m ≥ 1`）时 `j / l = m`。 -/
lemma div_eq_of_eq_mul {l j m : ℕ} (hl : 0 < l) (_hm1 : 1 ≤ m) (hmj : j = l * m) :
    j / l = m := by
  have hA : m ≤ j / l := by
    refine (Nat.le_div_iff_mul_le hl).mpr ?_
    have hc : m * l = l * m := Nat.mul_comm m l
    omega
  have hB : j / l ≤ m := by
    have h1 : j ≤ l * m := by omega
    have h2 : j / l ≤ l * m / l := Nat.div_le_div_right h1
    rw [Nat.mul_comm l m] at h2
    rw [div_mul_cancel hl] at h2
    exact h2
  omega

open Classical in
/-- **NS 2008 Corollary 4.3 密度引擎（`d`-进精确版，候选 D‑H）**：
    `|X_{d,l} ∩ [0,d^k)| = d^{k−⌊(k−1)/l⌋}`。

    证明按最高位递归：`k = 0` 平凡；`k = j+1` 时按位 `j` 是否为强制零位
    （`j = l·m`，`m ≥ 1`）分两支——强制位步计数不变，自由位步计数乘 `d`，
    分别与指数 `d^{k−⌊(k−1)/l⌋}` 的递归一致。 -/
theorem sparseBlockD_density {d l : ℕ} (hd : 2 ≤ d) (hl : 0 < l) (k : ℕ) :
    ((Finset.range (d ^ k)).filter (fun x => SparseBlockD d l x)).card
      = d ^ (k - (k - 1) / l) := by
  induction k with
  | zero =>
    have hcard : ((Finset.range (d ^ 0)).filter (fun x => SparseBlockD d l x)).card
        = 1 := by
      have hset : (Finset.range (d ^ 0)).filter (fun x => SparseBlockD d l x) = {0} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton,
          Nat.pow_zero, Nat.lt_one_iff]
        constructor
        · rintro ⟨hx, _⟩
          exact hx
        · rintro rfl
          exact ⟨rfl, fun m _ => by simp [dDigit]⟩
      rw [hset, Finset.card_singleton]
    have hz : (0:ℕ) - (0 - 1) / l = 0 := by
      have h1 : (0:ℕ) - 1 = 0 := by omega
      rw [h1, Nat.zero_div]
    rw [hcard, hz, Nat.pow_zero]
  | succ j ih =>
    by_cases hm : ∃ m, 1 ≤ m ∧ j = l * m
    · ---------------- Case A：位 j 是强制零位（j = l·m） ----------------
      obtain ⟨m, hm1, hmj⟩ := hm
      have hjm : j / l = m := div_eq_of_eq_mul hl hm1 hmj
      have hjpm : (j - 1) / l = m - 1 := by
        have hlm : l * (m - 1) + l = l * m := by
          have hms : l * ((m - 1) + 1) = l * (m - 1) + l := Nat.mul_succ l (m - 1)
          rw [← hms, Nat.sub_add_cancel hm1]
        have hA : m - 1 ≤ (j - 1) / l := by
          refine (Nat.le_div_iff_mul_le hl).mpr ?_
          have hc : (m - 1) * l = l * (m - 1) := Nat.mul_comm (m - 1) l
          omega
        have hB : (j - 1) / l ≤ m - 1 := by
          have hlt : (j - 1) / l < m := (Nat.div_lt_iff_lt_mul hl).mpr (by
            have hcm : m * l = l * m := Nat.mul_comm m l
            omega)
          omega
        omega
      have hpowsucc : d ^ (j + 1) = d * d ^ j := by
        have hps : d ^ (j + 1) = d ^ j * d := Nat.pow_succ d j
        rw [hps, Nat.mul_comm (d ^ j) d]
      have hdp : 0 < d ^ j := by
        have := Nat.one_le_pow j d (by omega)
        omega
      -- 集合相等：[d^j, d^(j+1)) 中无稀疏块元素
      have hEq : ((Finset.range (d ^ (j + 1))).filter (fun x => SparseBlockD d l x))
          = ((Finset.range (d ^ j)).filter (fun x => SparseBlockD d l x)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hxlt, hxP⟩
          refine ⟨?_, hxP⟩
          by_contra hcon
          have hcon' : d ^ j ≤ x := by omega
          have hge : 1 ≤ x / d ^ j := (Nat.one_le_div_iff hdp).mpr hcon'
          have hlt2 : x / d ^ j < d := by
            refine (Nat.div_lt_iff_lt_mul (by omega)).mpr ?_
            rw [← hpowsucc]
            exact hxlt
          have hdig : dDigit d x j ≠ 0 := by
            have h1 : dDigit d x j = x / d ^ j := by
              simp only [dDigit]
              rw [Nat.mod_eq_of_lt hlt2]
            omega
          have hzero : dDigit d x j = 0 := by
            rw [hmj]
            exact hxP m hm1
          omega
        · rintro ⟨hxlt, hxP⟩
          refine ⟨?_, hxP⟩
          have hle : d ^ j ≤ d ^ (j + 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          omega
      rw [hEq, ih]
      have hexp1 : (j + 1 - 1) / l = j / l := by
        have h2 : j + 1 - 1 = j := by omega
        rw [h2]
      rw [hexp1]
      have hexp : (j + 1) - j / l = j - (j - 1) / l := by
        have hml : 1 * m ≤ l * m := Nat.mul_le_mul (by omega) (Nat.le_refl m)
        have h1m : 1 * m = m := Nat.one_mul m
        omega
      rw [hexp]
    · ---------------- Case B：位 j 是自由位 ----------------
      have hpowsucc : d ^ (j + 1) = d * d ^ j := by
        have hps : d ^ (j + 1) = d ^ j * d := Nat.pow_succ d j
        rw [hps, Nat.mul_comm (d ^ j) d]
      have hdp : 0 < d ^ j := by
        have := Nat.one_le_pow j d (by omega)
        omega
      -- j/l = (j−1)/l（j 非 l 的正倍数）
      have hjq : j / l = (j - 1) / l := by
        rcases Nat.eq_zero_or_pos j with hj0 | hj0
        · subst hj0
          simp [Nat.zero_div]
        · have hmod : j % l ≠ 0 := by
            intro hzp
            have h1 : l * (j / l) = j := by
              have h2 := Nat.div_add_mod j l
              omega
            refine hm ⟨j / l, ?_, ?_⟩
            · rcases Nat.lt_or_ge (j / l) 1 with hlt | hge
              · have hz : j / l = 0 := by
                  have hnn : 0 ≤ j / l := Nat.zero_le _
                  omega
                rw [hz] at h1
                omega
              · exact hge
            · exact h1.symm
          have h1 : l * (j / l) + j % l = j := Nat.div_add_mod j l
          have hpos1 : 0 < j % l := Nat.pos_of_ne_zero hmod
          have hA : j / l ≤ (j - 1) / l := by
            refine (Nat.le_div_iff_mul_le hl).mpr ?_
            have hcm : j / l * l = l * (j / l) := Nat.mul_comm (j / l) l
            omega
          have hB : (j - 1) / l ≤ j / l :=
            Nat.div_le_div_right (by omega)
          omega
      -- 减法截断防护：j/l ≤ j、(j−1)/l ≤ j−1
      have hqle : j / l ≤ j := by
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · subst h0
          simp [Nat.zero_div]
        · have h1 : j / l < j + 1 := by
            refine (Nat.div_lt_iff_lt_mul hl).mpr ?_
            have hjl : j * 1 ≤ j * l :=
              Nat.mul_le_mul (Nat.le_refl j) (by omega)
            have hj1 : j * 1 = j := Nat.mul_one j
            have h2 : (j + 1) * l = j * l + l := by rw [Nat.add_mul, Nat.one_mul]
            omega
          omega
      have hqle1 : (j - 1) / l ≤ j - 1 := by
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · subst h0
          simp [Nat.zero_div]
        · have h1 : (j - 1) / l < j := by
            refine (Nat.div_lt_iff_lt_mul hl).mpr ?_
            have hjl : j * 1 ≤ j * l :=
              Nat.mul_le_mul (Nat.le_refl j) (by omega)
            have hj1 : j * 1 = j := Nat.mul_one j
            omega
          omega
      -- 平移引理：加 c·d^j 不改变成员性
      have hshift : ∀ c : ℕ, c < d → ∀ u : ℕ, u < d ^ j →
          (SparseBlockD d l (c * d ^ j + u) ↔ SparseBlockD d l u) := by
        intro c hc u hu
        constructor
        · intro hP m hm1
          have hne : l * m ≠ j := by
            rintro rfl
            exact hm ⟨m, hm1, rfl⟩
          rw [← dDigit_add_d_pow_of_ne hd hc hu hne]
          exact hP m hm1
        · intro hP m hm1
          have hne : l * m ≠ j := by
            rintro rfl
            exact hm ⟨m, hm1, rfl⟩
          rw [dDigit_add_d_pow_of_ne hd hc hu hne]
          exact hP m hm1
      -- 乘积双射
      have himg : ((Finset.range (d ^ (j + 1))).filter (fun x => SparseBlockD d l x))
          = (Finset.range d ×ˢ
              ((Finset.range (d ^ j)).filter (fun x => SparseBlockD d l x))).image
              (fun p : ℕ × ℕ => p.1 * d ^ j + p.2) := by
        rw [hpowsucc]
        ext x
        constructor
        · intro hx
          obtain ⟨hxlt, hxP⟩ := Finset.mem_filter.mp hx
          have hxlt' : x < d * d ^ j := Finset.mem_range.mp hxlt
          have hsplit : (x / d ^ j) * d ^ j + x % d ^ j = x := by
            have h0 := Nat.div_add_mod x (d ^ j)
            rw [Nat.mul_comm (d ^ j) (x / d ^ j)] at h0
            exact h0
          have hc : x / d ^ j < d :=
            (Nat.div_lt_iff_lt_mul (by omega)).mpr hxlt'
          have hu : x % d ^ j < d ^ j := Nat.mod_lt x hdp
          have hxP' : SparseBlockD d l (x % d ^ j) := by
            have h2 := hshift (x / d ^ j) hc (x % d ^ j) hu
            refine h2.mp ?_
            rw [← hsplit] at hxP
            exact hxP
          refine Finset.mem_image.mpr
            ⟨((x / d ^ j), x % d ^ j), Finset.mem_product.mpr
              ⟨Finset.mem_range.mpr hc,
                Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, hxP'⟩⟩, ?_⟩
          exact hsplit
        · intro hx
          obtain ⟨p, hp, hpx⟩ := Finset.mem_image.mp hx
          have hpx' : p.1 * d ^ j + p.2 = x := hpx
          obtain ⟨hplt, hp2⟩ := Finset.mem_product.mp hp
          obtain ⟨hult, huP⟩ := Finset.mem_filter.mp hp2
          have hplt' : p.1 < d := Finset.mem_range.mp hplt
          have hult' : p.2 < d ^ j := Finset.mem_range.mp hult
          rw [← hpx']
          refine Finset.mem_filter.mpr ⟨?_, ?_⟩
          · refine Finset.mem_range.mpr ?_
            have h1 : p.1 * d ^ j + d ^ j ≤ d * d ^ j := by
              have hle : (p.1 + 1) * d ^ j ≤ d * d ^ j :=
                Nat.mul_le_mul (by omega) (Nat.le_refl _)
              rw [Nat.succ_mul p.1 (d ^ j)] at hle
              exact hle
            omega
          · exact (hshift p.1 hplt' p.2 hult').mpr huP
      have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * d ^ j + p.2)
          ↑(Finset.range d ×ˢ
              ((Finset.range (d ^ j)).filter (fun x => SparseBlockD d l x))) := by
        rintro ⟨c, u⟩ hp ⟨c', u'⟩ hp' hEq
        have hEq' : c * d ^ j + u = c' * d ^ j + u' := hEq
        obtain ⟨hc, hu⟩ := Finset.mem_product.mp hp
        obtain ⟨hc', hu'⟩ := Finset.mem_product.mp hp'
        obtain ⟨hult, _⟩ := Finset.mem_filter.mp hu
        obtain ⟨hult', _⟩ := Finset.mem_filter.mp hu'
        have hult2 : u < d ^ j := Finset.mem_range.mp hult
        have hult2' : u' < d ^ j := Finset.mem_range.mp hult'
        have key1 : c = (c * d ^ j + u) / d ^ j := (div_mul_add_lt hdp hult2).symm
        have key2 : c' = (c' * d ^ j + u') / d ^ j := (div_mul_add_lt hdp hult2').symm
        have hEq2 : (c * d ^ j + u) / d ^ j = (c' * d ^ j + u') / d ^ j := by
          rw [hEq']
        have hcc : c = c' := by
          calc c = (c * d ^ j + u) / d ^ j := key1
            _ = (c' * d ^ j + u') / d ^ j := hEq2
            _ = c' := key2.symm
        rw [hcc] at hEq'
        have huu : u = u' := by omega
        rw [hcc, huu]
      have hcard : ((Finset.range (d ^ (j + 1))).filter (fun x => SparseBlockD d l x)).card
          = d * ((Finset.range (d ^ j)).filter (fun x => SparseBlockD d l x)).card := by
        rw [himg, Finset.card_image_of_injOn hinj, Finset.card_product,
          Finset.card_range d]
      rw [hcard, ih]
      have hexp1 : (j + 1 - 1) / l = j / l := by
        have h2 : j + 1 - 1 = j := by omega
        rw [h2]
      rw [hexp1]
      have hexp : (j + 1) - j / l = (j - (j - 1) / l) + 1 := by omega
      have hps : d ^ ((j - (j - 1) / l) + 1) = d ^ (j - (j - 1) / l) * d :=
        Nat.pow_succ d (j - (j - 1) / l)
      rw [hexp, hps, Nat.mul_comm (d ^ (j - (j - 1) / l)) d]

end ErdosTuran
