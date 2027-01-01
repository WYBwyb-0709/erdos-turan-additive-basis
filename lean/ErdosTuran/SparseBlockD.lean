import ErdosTuran.SparseBlock

set_option maxHeartbeats 1000000

/-!
# `d`-进稀疏块（NS 2008 Corollary 4.3 的 `d`-进推广，候选 D‑E）

NS 2008 综述 §4 在 Corollary 4.3 证明结尾注明：

> The proof of Theorem 4.1 easily extends to `d`-adic expansions with `d ≥ 2`.

本文件把第三十六轮的二进制机制**逐字平移**到任意底数 `d ≥ 2`：

* `dDigit d x i = x / d^i % d`：`x` 的 `d`-进展开第 `i` 位系数；
* `carryD`：`d`-进加法进位（`d ≥ 2` 时仍为 0/1）；
* `div_add_div_add_carryD` / `carryD_add_eq`：截断恒等式与逐位加法恒等式，
  与二进制版 `div_add_div_add_carry` / `carry_add_eq` 完全同构；
* `SparseBlockD d l x`：位置 `l·m`（`m ≥ 1`）的 `d`-进系数全为 0；
* `dSupp d x`：`d`-进支撑（系数非零位）；
* `carry_one_gives_bit_d` / `support_block_gives_bit_d`（块传递）：
  `(S_d(x) ∪ S_d(y)) ∩ I_m ≠ ∅ ⇒ S_d(x+y) ∩ I_m ≠ ∅`——进位链最大元论证逐字平移；
* `support_block_le_d`：`|S_d(x) ∪ S_d(y)| ≤ l·|S_d(x+y)|`（精确界）；
* `IsBoundedByD` / `sparseBlockD_isBoundedBy`：`X_{d,l}` 的每个加法基都是
  `d`-进 2-bounded（界函数 `f(k) = l·k`）。

**诚实边界**：`IsBoundedByD`（`d`-进支撑表述）与 `IsBoundedBy`（二进制支撑表述）
是不同谓词；把 `d`-进 2-bounded 连接到 Erdős–Turán 结论需要将 `TwoBounded*`
模块链的支撑概念参数化，为后续工作。二进制情形的完整连接已由
`SparseBlockET.lean`（第 36 轮）机器核验。

块分解 `blockI` 与计数框架 `card_filter_one_le_of_block` 进制无关，直接复用
`SparseBlock.lean`。零 sorry、零自定义 axiom。
-/

namespace ErdosTuran

/-! #### `d`-进位系数的基础引理 -/

/-- `x` 的 `d`-进展开中第 `i` 位系数（`0 ≤ c < d`）。 -/
def dDigit (d n i : ℕ) : ℕ := n / d ^ i % d

lemma dDigit_lt {d : ℕ} (hd : 1 < d) (n i : ℕ) : dDigit d n i < d :=
  Nat.mod_lt _ (by omega)

/-- `i < 2^i`（core 无 `Nat.lt_two_pow`，自证）。 -/
lemma self_lt_two_pow (i : ℕ) : i < 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.pow_succ]
    omega

/-- 底数不缩：`2^i ≤ d^i`（`d ≥ 2`）。 -/
lemma two_pow_le_d_pow {d : ℕ} (hd : 1 < d) (i : ℕ) : 2 ^ i ≤ d ^ i :=
  Nat.pow_le_pow_left (by omega) i

/-- `x < d^i` 时第 `i` 位系数为零。 -/
lemma dDigit_zero_of_lt {d : ℕ} (_hd : 1 < d) {x i : ℕ} (h : x < d ^ i) :
    dDigit d x i = 0 := by
  have h1 : x / d ^ i = 0 := Nat.div_eq_of_lt h
  simp [dDigit, h1]

/-- `d`-进截断分解：`n / d^i = (第 i 位) + d·(n / d^(i+1))`。

    与二进制 `div_two_pow_succ` 同构。 -/
lemma div_d_pow_succ {d : ℕ} (_hd : 1 < d) (n i : ℕ) :
    n / d ^ i = dDigit d n i + d * (n / d ^ (i + 1)) := by
  have hp : d ^ (i + 1) = d ^ i * d := Nat.pow_succ d i
  have hdd : n / d ^ (i + 1) = (n / d ^ i) / d := by
    rw [hp, Nat.div_div_eq_div_mul]
  have h := Nat.div_add_mod (n / d ^ i) d
  -- h : d * ((n / d ^ i) / d) + (n / d ^ i) % d = n / d ^ i
  rw [← hdd] at h
  -- h : d * (n / d ^ (i + 1)) + (n / d ^ i) % d = n / d ^ i
  have hmod : (n / d ^ i) % d = dDigit d n i := rfl
  rw [hmod] at h
  omega

/-- `d`-进位移：`(x / d)` 的第 `i` 位 = `x` 的第 `(i+1)` 位。 -/
lemma dDigit_shift {d : ℕ} (_hd : 1 < d) (x i : ℕ) :
    dDigit d (x / d) i = dDigit d x (i + 1) := by
  simp only [dDigit]
  rw [Nat.pow_succ d i, Nat.div_div_eq_div_mul, Nat.mul_comm d (d ^ i)]

/-- 逐位同余引理：`(X%d + Y%d + c) % d = (X + Y + c) % d`（`c < d`）。 -/
lemma mod_add_mod2 (X Y c d : ℕ) (hc : c < d) :
    (X % d + Y % d + c) % d = (X + Y + c) % d := by
  rw [Nat.add_mod (X % d + Y % d) c d, Nat.mod_eq_of_lt hc,
    ← Nat.add_mod X Y d, Nat.mod_add_mod (X + Y) d c]

/-- 全零 `d`-进系数 ⟹ 数为零（强归纳）。 -/
lemma dDigit_all_zero {d : ℕ} (hd : 1 < d) :
    ∀ x : ℕ, (∀ i : ℕ, dDigit d x i = 0) → x = 0 := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hall
    by_cases hx : x = 0
    · exact hx
    · have h0 : x % d = 0 := by
        have h00 := hall 0
        simp [dDigit] at h00
        exact h00
      have hdiv : x / d < x := Nat.div_lt_self (by omega) hd
      have h1 : x = d * (x / d) := by
        have := Nat.div_add_mod x d
        omega
      have hsub : ∀ i : ℕ, dDigit d (x / d) i = 0 := by
        intro i
        rw [dDigit_shift hd x i]
        exact hall (i + 1)
      have hz : x / d = 0 := ih (x / d) hdiv hsub
      rw [hz] at h1
      omega

/-! #### `d`-进支撑 -/

/-- `x` 的 `d`-进支撑：系数非零的位（限定在 `[0, x]` 内，使 Finset 良定义）。 -/
def dSupp (d x : ℕ) : Finset ℕ :=
  (Finset.range (x + 1)).filter (fun i => dDigit d x i ≠ 0)

lemma mem_dSupp_iff {d : ℕ} (hd : 1 < d) {x i : ℕ} :
    i ∈ dSupp d x ↔ dDigit d x i ≠ 0 := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, h⟩
    -- dDigit ≠ 0 ⟹ d^i ≤ x ⟹ i ≤ x
    have h1 : 1 ≤ x / d ^ i := by
      rcases Nat.lt_or_ge (x / d ^ i) 1 with hlt | hge
      · have hnn : 0 ≤ x / d ^ i := Nat.zero_le _
        have hz : x / d ^ i = 0 := by omega
        have h0 : dDigit d x i = 0 := by simp [dDigit, hz]
        exact absurd h0 h
      · exact hge
    have hpos : 0 < d ^ i := by
      have := Nat.one_le_pow i d (by omega)
      omega
    have h2 : d ^ i ≤ x := (Nat.one_le_div_iff hpos).mp h1
    have h3 : i < d ^ i := by
      have h4 : i < 2 ^ i := self_lt_two_pow i
      have := two_pow_le_d_pow hd i
      omega
    omega

lemma dSupp_nonempty {d : ℕ} (hd : 1 < d) {x : ℕ} (hx : x ≠ 0) :
    (dSupp d x).Nonempty := by
  by_contra hcon
  -- hcon : ¬(dSupp d x).Nonempty，即 ¬∃ a, a ∈ dSupp d x
  have hall : ∀ i : ℕ, dDigit d x i = 0 := by
    intro i
    by_cases hne : dDigit d x i = 0
    · exact hne
    · exact False.elim (hcon ⟨i, (mem_dSupp_iff hd).mpr hne⟩)
  exact hx (dDigit_all_zero hd x hall)

/-! #### `d`-进进位 -/

/-- `d`-进加法进位：`carryD 0 = 0`，`carryD (m+1) = (两位和 + 进位) / d`。 -/
def carryD (d x y : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => (dDigit d x m + dDigit d y m + carryD d x y m) / d

/-- `d ≥ 2` 时进位仍是 0/1。 -/
lemma carryD_le_one {d x y : ℕ} (hd : 1 < d) : ∀ m, carryD d x y m ≤ 1 := by
  intro m
  induction m with
  | zero => simp [carryD]
  | succ m ih =>
    have hx := dDigit_lt hd x m
    have hy := dDigit_lt hd y m
    have hlt : dDigit d x m + dDigit d y m + carryD d x y m < 2 * d := by omega
    have h2 : carryD d x y (m + 1) < 2 := by
      rw [carryD]
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
    omega

/-- **截断恒等式（d-进）**：`x/d^m + y/d^m + carryD m = (x+y)/d^m`。

    与二进制 `div_add_div_add_carry` 同构。归纳步的非线性项
    `d·(n/d^(m+1))` 经 `Nat.mul_add` 分解与 omega 原子化闭合。 -/
lemma div_add_div_add_carryD (d x y : ℕ) (hd : 1 < d) : ∀ m,
    x / d ^ m + y / d ^ m + carryD d x y m = (x + y) / d ^ m := by
  intro m
  induction m with
  | zero => simp [carryD]
  | succ m ih =>
    -- mod 引理（用原始 ih）
    have hc : carryD d x y m ≤ 1 := carryD_le_one hd m
    have hmod : (dDigit d x m + dDigit d y m + carryD d x y m) % d
        = dDigit d (x + y) m := by
      have h1 := mod_add_mod2 (x / d ^ m) (y / d ^ m) (carryD d x y m) d (by omega)
      rw [ih] at h1
      exact h1
    -- 除法关系：d·carryD(m+1) + 第 (x+y) 位 = S
    have hSdef : carryD d x y (m + 1)
        = (dDigit d x m + dDigit d y m + carryD d x y m) / d := rfl
    have hdm : d * carryD d x y (m + 1) + dDigit d (x + y) m
        = dDigit d x m + dDigit d y m + carryD d x y m := by
      have h2 := Nat.div_add_mod (dDigit d x m + dDigit d y m + carryD d x y m) d
      rw [← hSdef, hmod] at h2
      exact h2
    -- 展开 ih 为乘积原子形式（目标保持除法形式，稍后统一泛化）
    have hx := div_d_pow_succ hd x m
    have hy := div_d_pow_succ hd y m
    have hxy := div_d_pow_succ hd (x + y) m
    rw [hx, hy, hxy] at ih
    clear hx hy hxy
    -- 全部原子泛化为纯 fvar：omega 只见线性原子，无 def 可深挖
    generalize hA : x / d ^ (m + 1) = A at ih hdm ⊢
    generalize hB : y / d ^ (m + 1) = B at ih hdm ⊢
    generalize hZ : (x + y) / d ^ (m + 1) = Z at ih hdm ⊢
    generalize hC : carryD d x y (m + 1) = C at ih hdm ⊢
    generalize hDX : dDigit d x m = DX at ih hdm
    generalize hDY : dDigit d y m = DY at ih hdm
    generalize hDBXY : dDigit d (x + y) m = BXY at ih hdm
    generalize hDCM : carryD d x y m = CM at ih hdm
    clear hc hmod hSdef hA hB hZ hC hDX hDY hDBXY hDCM
    -- d·(A+B+C) = d·Z：由 ih 与 hdm 的原子线性组合（实验 A 已验证 omega 胜任）
    have hpos : 0 < d := by omega
    have key : d * A + d * B + d * C = d * Z := by omega
    refine Nat.eq_of_mul_eq_mul_left hpos ?_
    rw [Nat.mul_add, Nat.mul_add]
    exact key

/-- **逐位加法恒等式（含进位，d-进）**：`dx + dy + c = dDigit(x+y) + d·carryD(m+1)`。

    与二进制 `carry_add_eq` 同构。 -/
lemma carryD_add_eq {d x y : ℕ} (hd : 1 < d) (m : ℕ) :
    dDigit d x m + dDigit d y m + carryD d x y m
      = dDigit d (x + y) m + d * carryD d x y (m + 1) := by
  have h1 := div_add_div_add_carryD d x y hd m
  have h2 := div_add_div_add_carryD d x y hd (m + 1)
  have hx := div_d_pow_succ hd x m
  have hy := div_d_pow_succ hd y m
  have hxy := div_d_pow_succ hd (x + y) m
  rw [hx, hy, hxy] at h1
  -- h1 : dDigit x m + d·P + (dDigit y m + d·Q) + carryD m = dDigit (x+y) m + d·Z
  -- 乘法分配桥（泛化前预证）
  have hZd : d * ((x + y) / d ^ (m + 1))
      = d * (x / d ^ (m + 1)) + d * (y / d ^ (m + 1)) + d * carryD d x y (m + 1) := by
    rw [← h2, Nat.mul_add, Nat.mul_add]
  clear hx hy hxy h2 hd
  generalize hDX : dDigit d x m = dx at h1 ⊢
  generalize hDY : dDigit d y m = dy at h1 ⊢
  generalize hDCM : carryD d x y m = cm at h1 ⊢
  generalize hDBXY : dDigit d (x + y) m = bxy at h1 ⊢
  generalize hDP : x / d ^ (m + 1) = P at h1 hZd ⊢
  generalize hDQ : y / d ^ (m + 1) = Q at h1 hZd ⊢
  generalize hDZ : (x + y) / d ^ (m + 1) = Z at h1 hZd ⊢
  generalize hDD : carryD d x y (m + 1) = Dm1 at hZd ⊢
  -- h1 : dx + d·P + (dy + d·Q) + cm = bxy + d·Z
  -- hZd : d·Z = d·P + d·Q + d·Dm1
  -- 目标 : dx + dy + cm = bxy + d·Dm1
  have iH : dx + d * P + (dy + d * Q) + cm = bxy + d * Z := h1
  have hZd2 : d * Z = d * P + d * Q + d * Dm1 := hZd
  clear h1 hZd hDX hDY hDCM hDBXY hDP hDQ hDZ hDD
  omega

/-! #### 进位代数（变量乘积的显式桥接）

二进制版中「位和与进位的整除推理」由 omega 内建（`2` 是 numeral，可除）；
`d` 是变量时 omega 把 `d·c` 当不透明原子，无法除法消去，须分支显式处理。 -/

/-- 末端情形：`r + d·c' = 1` 且 `d ≥ 2`、`c' ≤ 1` ⟹ `r = 1`、`c' = 0`。 -/
lemma dcarry_terminal {d r c' : ℕ} (hd : 2 ≤ d) (hc' : c' ≤ 1)
    (h : r + d * c' = 1) : r = 1 ∧ c' = 0 := by
  rcases Nat.eq_zero_or_pos c' with h0 | h0
  · rw [h0, Nat.mul_zero] at h
    omega
  · have hc1 : c' = 1 := by omega
    rw [hc1, Nat.mul_one] at h
    omega

/-- 无位情形：`dx + dy + c = d·c'` 且 `dx + dy + c ≥ 1`、`c' ≤ 1`
    ⟹ `c' = 1` 且 `dx + dy + c = d`。 -/
lemma dcarry_no_bit {d dx dy c c' : ℕ} (hc' : c' ≤ 1)
    (h : dx + dy + c = d * c') (hpos : 1 ≤ dx + dy + c) :
    c' = 1 ∧ dx + dy + c = d := by
  rcases Nat.eq_zero_or_pos c' with h0 | h0
  · rw [h0, Nat.mul_zero] at h
    omega
  · have hc1 : c' = 1 := by omega
    rw [hc1, Nat.mul_one] at h
    omega

/-! #### `d`-进稀疏块定义 -/

/-- `SparseBlockD d l x`：`x` 的 `d`-进展开中，位置 `l·m`（`m ≥ 1`）系数全为 0。

    这正是 NS 2008 Corollary 4.3 中集合 `X` 的 `d`-进版本。 -/
def SparseBlockD (d l : ℕ) (x : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → dDigit d x (l * m) = 0

/-- `d`-进稀疏块集合中，强制零位 `l·m` 的系数为 0。 -/
lemma sparseBlockD_dDigit_zero {d l x : ℕ} (h : SparseBlockD d l x) {m : ℕ} (hm : 1 ≤ m) :
    dDigit d x (l * m) = 0 := h m hm

/-! #### 块内进位传播 -/

/-- 进位链引理（`d`-进版）：`carryD d x y t = 1`、`t ≤ l·(m+1)`、
    块末端 `l·(m+1)` 处两数系数皆 0，则 `dSupp d (x+y)` 在 `[t, l·(m+1)]` 中必有元素。

    与二进制 `carry_one_gives_bit` 同构：取块内「进位为 1」位置的最大者 `s₁`，
    末端两位皆零迫使结果系数为 1；非末端若结果系数为 0 则进位传到 `s₁+1`，
    与最大性矛盾。 -/
lemma carry_one_gives_bit_d {d l x y : ℕ} (hd : 2 ≤ d)
    (hx : SparseBlockD d l x) (hy : SparseBlockD d l y)
    {m t : ℕ} (_ht : l * m + 1 ≤ t) (ht2 : t ≤ l * (m + 1))
    (hc : carryD d x y t = 1) :
    ∃ s, t ≤ s ∧ s ≤ l * (m + 1) ∧ dDigit d (x + y) s ≠ 0 := by
  classical
  have hmc : 1 ≤ m + 1 := by omega
  have hb1 : dDigit d x (l * (m + 1)) = 0 := hx (m + 1) hmc
  have hb2 : dDigit d y (l * (m + 1)) = 0 := hy (m + 1) hmc
  set I : Finset ℕ := Finset.Icc t (l * (m + 1)) with hIdef
  have htI : t ∈ I := by simp [hIdef, ht2]
  have hmemI : ∀ s, t ≤ s → s ≤ l * (m + 1) → s ∈ I := by
    intro s hs1 hs2
    simp only [hIdef, Finset.mem_Icc]
    exact ⟨hs1, hs2⟩
  set S : Finset ℕ := I.filter (fun s => carryD d x y s = 1) with hSdef
  have hSne : S.Nonempty := ⟨t, by simp only [hSdef, Finset.mem_filter]; exact ⟨htI, hc⟩⟩
  set s₁ : ℕ := S.max' hSne with hs₁def
  have hs₁S : s₁ ∈ S := by
    rw [hs₁def]
    exact Finset.max'_mem S hSne
  have hs₁c : carryD d x y s₁ = 1 := (Finset.mem_filter.mp hs₁S).2
  have hs₁pair : t ≤ s₁ ∧ s₁ ≤ l * (m + 1) := by
    simpa only [hIdef, Finset.mem_Icc] using (Finset.mem_filter.mp hs₁S).1
  by_cases heq : s₁ = l * (m + 1)
  · -- 末端：两位系数皆 0，进位 1 迫使结果系数为 1
    have hb1' : dDigit d x s₁ = 0 := by rw [heq]; exact hb1
    have hb2' : dDigit d y s₁ = 0 := by rw [heq]; exact hb2
    have heq2 : dDigit d x s₁ + dDigit d y s₁ + carryD d x y s₁
        = dDigit d (x + y) s₁ + d * carryD d x y (s₁ + 1) := carryD_add_eq hd s₁
    rw [hb1', hb2', hs₁c] at heq2
    have hterm : dDigit d (x + y) s₁ + d * carryD d x y (s₁ + 1) = 1 := by omega
    have hr := (dcarry_terminal hd (carryD_le_one hd (s₁ + 1)) hterm).1
    exact ⟨s₁, hs₁pair.1, hs₁pair.2, by omega⟩
  · -- 非末端：若 s₁ 处结果系数为 0，进位传到 s₁+1，与最大性矛盾
    have hlt : s₁ < l * (m + 1) := by omega
    by_cases hz : dDigit d (x + y) s₁ = 0
    · have heq2 : dDigit d x s₁ + dDigit d y s₁ + carryD d x y s₁
        = dDigit d (x + y) s₁ + d * carryD d x y (s₁ + 1) := carryD_add_eq hd s₁
      rw [hs₁c, hz] at heq2
      have hnb : dDigit d x s₁ + dDigit d y s₁ + 1 = d * carryD d x y (s₁ + 1) := by omega
      have hc1 := (dcarry_no_bit (carryD_le_one hd (s₁ + 1)) hnb (by omega)).1
      have hs₁₁mem : s₁ + 1 ∈ S := by
        simp only [hSdef, Finset.mem_filter]
        exact ⟨hmemI (s := s₁ + 1) (by omega) (by omega), hc1⟩
      have hs₁₁le : s₁ + 1 ≤ s₁ := by
        have := Finset.le_max' S (s₁ + 1) hs₁₁mem
        simpa only [hs₁def] using this
      omega
    · exact ⟨s₁, hs₁pair.1, hs₁pair.2, hz⟩

/-- **块内支撑传递（`d`-进版）**：`S_d(x) ∪ S_d(y)` 在块 `I_m` 中非空
    ⇒ `S_d(x+y)` 在同一块非空。 -/
lemma support_block_gives_bit_d {d l x y : ℕ} (hd : 2 ≤ d)
    (hx : SparseBlockD d l x) (hy : SparseBlockD d l y)
    {m t : ℕ} (ht : l * m + 1 ≤ t) (ht2 : t ≤ l * (m + 1))
    (htS : t ∈ dSupp d x ∪ dSupp d y) :
    ∃ s, l * m + 1 ≤ s ∧ s ≤ l * (m + 1) ∧ dDigit d (x + y) s ≠ 0 := by
  classical
  have hmem : t ∈ dSupp d x ∨ t ∈ dSupp d y := Finset.mem_union.mp htS
  have hab : 1 ≤ dDigit d x t + dDigit d y t := by
    rcases hmem with h | h
    · have hne := (mem_dSupp_iff hd).mp h
      omega
    · have hne := (mem_dSupp_iff hd).mp h
      omega
  by_cases hc : carryD d x y t = 1
  · obtain ⟨s, h1, h2, h3⟩ := carry_one_gives_bit_d hd hx hy ht ht2 hc
    exact ⟨s, by omega, h2, h3⟩
  · have hc0 : carryD d x y t = 0 := by
      have hle : carryD d x y t ≤ 1 := carryD_le_one hd t
      omega
    have heq2 : dDigit d x t + dDigit d y t + carryD d x y t
        = dDigit d (x + y) t + d * carryD d x y (t + 1) := carryD_add_eq hd t
    rw [hc0] at heq2
    by_cases hd0 : dDigit d (x + y) t = 0
    · rw [hd0] at heq2
      have hnb : dDigit d x t + dDigit d y t + 0 = d * carryD d x y (t + 1) := by omega
      have hc1 := (dcarry_no_bit (carryD_le_one hd (t + 1)) hnb (by omega)).1
      -- t = 末端时两位皆 0，与 `hab` 矛盾，故 `t <` 末端
      have hlt : t < l * (m + 1) := by
        by_contra hcon
        have hteq : t = l * (m + 1) := by omega
        have hx0 : dDigit d x (l * (m + 1)) = 0 := hx (m + 1) (by omega)
        have hy0 : dDigit d y (l * (m + 1)) = 0 := hy (m + 1) (by omega)
        rw [hteq] at hab
        rw [hx0, hy0] at hab
        omega
      have hht : l * m + 1 ≤ t + 1 := by omega
      have hht2 : t + 1 ≤ l * (m + 1) := by omega
      obtain ⟨s, h1, h2, h3⟩ := carry_one_gives_bit_d hd hx hy hht hht2 hc1
      exact ⟨s, by omega, h2, h3⟩
    · exact ⟨t, ht, ht2, hd0⟩

/-! #### 支撑计数：`|S_d(x) ∪ S_d(y)| ≤ l·|S_d(x+y)|` -/

/-- **支撑计数界（NS 2008 Corollary 4.3 的 `d`-进推广）**：若 `x, y` 的
    `d`-进位置 `l·m`（`m ≥ 1`）系数全为 0，则
    `|S_d(x) ∪ S_d(y)| ≤ l·|S_d(x+y)|`。

    块分解 `blockI` 与计数框架 `card_filter_one_le_of_block` 进制无关，直接复用；
    块传递由 `support_block_gives_bit_d` 给出；`S_d(x+y)` 非空由 `dSupp_nonempty`
    直接给出（无需支撑求和恒等式）。 -/
theorem support_block_le_d {d l x y : ℕ} (hd : 2 ≤ d)
    (hx : SparseBlockD d l x) (hy : SparseBlockD d l y) (hl : 0 < l) :
    (dSupp d x ∪ dSupp d y).card ≤ l * (dSupp d (x + y)).card := by
  classical
  by_cases hxy : x + y = 0
  · -- 情形 1：x + y = 0 ⟹ x = y = 0 ⟹ 两侧支撑皆空
    have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    subst hx0
    subst hy0
    have hE0 : dSupp d 0 = ∅ := by
      ext i
      simp [dSupp, dDigit]
    rw [hE0]
    simp
  · -- 情形 2：x + y > 0
    have hKpos : 0 < (dSupp d (x + y)).card := (dSupp_nonempty hd (by omega)).card_pos
    -- 头部：位置 0 的贡献至多 1
    have hT0 : ((dSupp d x ∪ dSupp d y).filter (fun t => t = 0)).card ≤ 1 := by
      have hsub : (dSupp d x ∪ dSupp d y).filter (fun t => t = 0) ⊆ {0} := by
        intro t ht
        simp only [Finset.mem_filter] at ht
        simp only [Finset.mem_singleton]
        exact ht.2
      calc ((dSupp d x ∪ dSupp d y).filter (fun t => t = 0)).card
            ≤ ({0} : Finset ℕ).card := Finset.card_le_card hsub
        _ = 1 := rfl
    -- 每块的界：块末端是强制零位
    have hnotM : ∀ m : ℕ, l * (m + 1) ∉ dSupp d x ∪ dSupp d y := by
      intro m hmem
      have h1 : dDigit d x (l * (m + 1)) = 0 := hx (m + 1) (by omega)
      have h2 : dDigit d y (l * (m + 1)) = 0 := hy (m + 1) (by omega)
      rcases Finset.mem_union.mp hmem with h | h
      · have hne := (mem_dSupp_iff hd).mp h
        rw [h1] at hne
        omega
      · have hne := (mem_dSupp_iff hd).mp h
        rw [h2] at hne
        omega
    have hble : ∀ m : ℕ,
        ((dSupp d x ∪ dSupp d y) ∩ blockI l m).card ≤ l - 1 :=
      fun m => blockI_part_card_le hl (hnotM m)
    -- 块传递
    have hblock : ∀ m : ℕ,
        ((dSupp d x ∪ dSupp d y) ∩ blockI l m).Nonempty →
        ((dSupp d (x + y)) ∩ blockI l m).Nonempty := by
      intro m hne
      obtain ⟨t, ht⟩ := hne
      have hti : t ∈ dSupp d x ∪ dSupp d y ∧ t ∈ blockI l m := Finset.mem_inter.mp ht
      have hspec := mem_blockI.mp hti.2
      obtain ⟨s, hs1, hs2, hs3⟩ :=
        support_block_gives_bit_d hd hx hy hspec.1 hspec.2 hti.1
      exact ⟨s, Finset.mem_inter.mpr ⟨(mem_dSupp_iff hd).mpr hs3,
        mem_blockI.mpr ⟨hs1, hs2⟩⟩⟩
    -- 计数：主体 ≤ (l−1)·|S_d(x+y)|
    have hT1 : ((dSupp d x ∪ dSupp d y).filter (fun t => 1 ≤ t)).card
        ≤ (l - 1) * (dSupp d (x + y)).card :=
      card_filter_one_le_of_block hl hblock hble
    -- 头部与主体的分裂
    have hsplit : (dSupp d x ∪ dSupp d y).card
        = ((dSupp d x ∪ dSupp d y).filter (fun t => t = 0)).card
          + ((dSupp d x ∪ dSupp d y).filter (fun t => 1 ≤ t)).card := by
      have hdisj2 : Disjoint
          ((dSupp d x ∪ dSupp d y).filter (fun t => t = 0))
          ((dSupp d x ∪ dSupp d y).filter (fun t => 1 ≤ t)) := by
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        simp only [Finset.mem_filter] at ha1 ha2
        omega
      have hunion : (dSupp d x ∪ dSupp d y).filter (fun t => t = 0)
          ∪ (dSupp d x ∪ dSupp d y).filter (fun t => 1 ≤ t)
          = dSupp d x ∪ dSupp d y := by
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
      calc (dSupp d x ∪ dSupp d y).card
          = ((dSupp d x ∪ dSupp d y).filter (fun t => t = 0)
            ∪ (dSupp d x ∪ dSupp d y).filter (fun t => 1 ≤ t)).card := by
            rw [hunion]
        _ = ((dSupp d x ∪ dSupp d y).filter (fun t => t = 0)).card
            + ((dSupp d x ∪ dSupp d y).filter (fun t => 1 ≤ t)).card :=
            Finset.card_union_of_disjoint hdisj2
    calc (dSupp d x ∪ dSupp d y).card
        = ((dSupp d x ∪ dSupp d y).filter (fun t => t = 0)).card
          + ((dSupp d x ∪ dSupp d y).filter (fun t => 1 ≤ t)).card := hsplit
      _ ≤ 1 + (l - 1) * (dSupp d (x + y)).card := by omega
      _ ≤ l * (dSupp d (x + y)).card :=
        aux_split (dSupp d (x + y)).card l (by omega) hKpos

/-! #### 2-bounded 与 ET 性质 -/

/-- NS 2008 Corollary 4.3 的 `d`-进集合 `X_{d,l}`。 -/
def SparseBlockDSet (d l : ℕ) : Set ℕ := {x | SparseBlockD d l x}

lemma sparseBlockD_mem_iff {d l x : ℕ} : x ∈ SparseBlockDSet d l ↔ SparseBlockD d l x := by
  simp [SparseBlockDSet]

/-- `0` 属于每个 `d`-进稀疏块集合。 -/
lemma zero_mem_SparseBlockDSet (d l : ℕ) : 0 ∈ SparseBlockDSet d l := by
  simp only [SparseBlockDSet, Set.mem_ofPred_eq]
  intro m _
  simp [dDigit]

/-! #### `d`-进 2-bounded 与诚实边界 -/

/-- **`d`-进 2-bounded**：以 `d`-进支撑表述的 2-bounded 概念。

    注意：这与 `IsBoundedBy`（二进制支撑 `binSupport` 表述）是**不同的谓词**。
    同一集合可以在一种进制下 2-bounded 而在另一种进制下没有相应的已证界；
    NS 2008 原文的 `d`-进推广即按 `d`-进支撑解释 2-bounded。
    把 `IsBoundedByD` 连接到 Erdős–Turán 结论需要将 `TwoBounded*` 模块链
    （`twoBounded_pairs_exists` → `twoBounded_hilbertCube` →
    `twoBounded_hilbertCube_unbounded`）的支撑概念参数化，为后续工作；
    二进制情形的完整连接已由第 36 轮 `SparseBlockET.lean` 机器核验。 -/
def IsBoundedByD (d : ℕ) (A : Set ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∃ x ∈ A, ∃ y ∈ A,
    n = x + y ∧ (dSupp d x ∪ dSupp d y).card ≤ f (dSupp d n).card

/-- **NS 2008 Corollary 4.3（机制部分，`d`-进）**：`X_{d,l}` 的每个加法基都是
    `d`-进 2-bounded，界函数为 `f(k) = l·k`。 -/
theorem sparseBlockD_isBoundedBy {d l : ℕ} (hd : 2 ≤ d) (hl : 0 < l) {A : Set ℕ}
    (hA : ∀ a ∈ A, SparseBlockD d l a)
    (hBasis : ∀ n : ℕ, ∃ x ∈ A, ∃ y ∈ A, n = x + y) :
    IsBoundedByD d A (fun k => l * k) := by
  intro n
  obtain ⟨x, hx, y, hy, hn⟩ := hBasis n
  refine ⟨x, hx, y, hy, hn, ?_⟩
  have hle := support_block_le_d hd (hA x hx) (hA y hy) hl
  rw [← hn] at hle
  exact hle

end ErdosTuran
