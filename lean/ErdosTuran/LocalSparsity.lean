import ErdosTuran.Sparsity
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ENat.Basic

noncomputable section
open Classical

/-!
# 局部稀疏性：有界表示集在任意窗口内均为 O(√L)

第 17 轮 `Sparsity.lean` 证明**全局**界：若 ∀n, r_A(n) ≤ M，则
  |A ∩ [0,N]|² ≤ 2·M·(2N+1).
本轮把它加强为**任意区间窗口**版本（窗口位置 lo 任意）：
  |A ∩ [lo, lo+L]|² ≤ 2·M·(2L+1),
即窗口内元素数只依赖窗口长度 L，与窗口起点无关，仍为 O(√L)。

## 证明结构（纯有限组合，零外部输入）

1. 窗口求和恒等式：若 F 的每个元素落在 [lo, lo+L]，则
   ∑_{n ∈ Icc(2lo, 2lo+2L)} repPairs F n = |F|²
   （card_eq_sum_card_fiberwise，纤维 p ↦ p.1+p.2 落在窗口内）。
2. 每项 repPairs F n ≤ R_A(n) ≤ 2·r_A(n) ≤ 2M（单调性 + R≤2r 桥接）。
3. 窗口 Icc(2lo,2lo+2L) 恰有 2L+1 个元素，求和得 |F|² ≤ 2M(2L+1)。

## 新推论

- `bounded_sparsity_of_local`：取 lo=0 精确恢复第 17 轮全局界（一致性检查）。
- `bounded_sparsity_modClass`：模 q 的每个算术类 r+qk（k≤L），A 命中数 ≤ O(√(qL))；
  由 k ↦ r+qk（q≥1）的单射把算术类嵌入窗口 [r, r+qL]。

## 逻辑地位

这是第 17 轮 Erdős–Turán 经典初等稀疏观察的**局部化加强**，独立形式化，
非新数学，**不证明/证伪 Erdős–Turán 猜想**。窗口版本严格强于全局版本
（全局是 lo=0 特例），但仍与覆盖下界 Ω(√L) 相容，不触及 sup r = ∞。
-/

namespace ErdosTuran

/-- 窗口求和恒等式：若 F 的每个元素落在 [lo, lo+L]，则
    ∑_{n ∈ Icc(2lo, 2lo+2L)} repPairs F n = F.card²。
    证明与 `sum_repPairs_eq_card_sq` 相同，仅把纤维目标集 [0,2N] 换成窗口。 -/
lemma sum_repPairs_eq_card_sq_window {F : Finset ℕ} {lo L : ℕ}
    (hF : ∀ a ∈ F, lo ≤ a ∧ a ≤ lo + L) :
    (∑ n ∈ Finset.Icc (2 * lo) (2 * lo + 2 * L), repPairs F n) = F.card ^ 2 := by
  let T := Finset.Icc (2 * lo) (2 * lo + 2 * L)
  have hsum : (F.product F).card = ∑ n ∈ T, repPairs F n := by
    rw [Finset.card_eq_sum_card_fiberwise
      (s := F.product F) (t := T)
      (f := fun p : ℕ × ℕ => p.1 + p.2)]
    · apply Finset.sum_congr rfl
      intro n hn
      simp [repPairs, repPairsSet]
    · intro p hp
      have hp' : p.1 ∈ F ∧ p.2 ∈ F := by simpa using hp
      have h1 := hF p.1 hp'.1
      have h2 := hF p.2 hp'.2
      change p.1 + p.2 ∈ T
      simp [T]
      omega
  rw [← hsum]
  simp [pow_two]

/-- **核心局部稀疏性定理**：若 ∀n, repCount A n ≤ M，则对任意 lo, L，
    |A ∩ [lo, lo+L]|² ≤ 2·M·(2L+1)。常数与 lo 无关。 -/
theorem local_bounded_sparsity (A : Set ℕ) (M : ℕ) (hM : ∀ n, repCount A n ≤ M)
    (lo L : ℕ) :
    ((Finset.Icc lo (lo + L)).filter (fun a => a ∈ A)).card ^ 2 ≤ 2 * M * (2 * L + 1) := by
  let F : Finset ℕ := (Finset.Icc lo (lo + L)).filter (fun a => a ∈ A)
  have hF : ∀ a ∈ F, lo ≤ a ∧ a ≤ lo + L := by
    intro a ha
    simp [F] at ha
    exact ha.1
  have hsub : (↑F : Set ℕ) ⊆ A := by
    intro a ha
    simp [F] at ha
    exact ha.2
  have hterm : ∀ n ∈ Finset.Icc (2 * lo) (2 * lo + 2 * L), repPairs F n ≤ 2 * M := by
    intro n hn
    calc
      repPairs F n = repCountOrdered (↑F : Set ℕ) n := (repCountOrdered_eq_repPairs F n).symm
      _ ≤ repCountOrdered A n := repCountOrdered_mono_subset hsub n
      _ ≤ 2 * repCount A n := repCountOrdered_le_two_mul_repCount A n
      _ ≤ 2 * M := Nat.mul_le_mul_left 2 (hM n)
  have hcardIcc : (Finset.Icc (2 * lo) (2 * lo + 2 * L)).card = 2 * L + 1 := by
    rw [Nat.card_Icc]
    omega
  calc
    F.card ^ 2 = ∑ n ∈ Finset.Icc (2 * lo) (2 * lo + 2 * L), repPairs F n :=
      (sum_repPairs_eq_card_sq_window hF).symm
    _ ≤ ∑ n ∈ Finset.Icc (2 * lo) (2 * lo + 2 * L), 2 * M := Finset.sum_le_sum hterm
    _ = (2 * L + 1) * (2 * M) := by
      rw [Finset.sum_const]
      simp [hcardIcc]
    _ = 2 * M * (2 * L + 1) := by ring

/-- 一致性检查：lo=0 时窗口版精确恢复第 17 轮全局界。
    Icc 0 (0+N) = range (N+1)。 -/
lemma bounded_sparsity_of_local (A : Set ℕ) (M : ℕ) (hM : ∀ n, repCount A n ≤ M) (N : ℕ) :
    ((Finset.range (N + 1)).filter (fun a => a ∈ A)).card ^ 2 ≤ 2 * M * (2 * N + 1) := by
  have h := local_bounded_sparsity A M hM 0 N
  have hfilter : (Finset.Icc 0 N).filter (fun a => a ∈ A)
      = (Finset.range (N + 1)).filter (fun a => a ∈ A) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hle⟩, hA⟩
      exact ⟨by omega, hA⟩
    · rintro ⟨hlt, hA⟩
      exact ⟨⟨by omega, by omega⟩, hA⟩
  change ((Finset.Icc 0 (0 + N)).filter (fun a => a ∈ A)).card ^ 2 ≤ _ at h
  rw [show 0 + N = N by omega] at h
  rw [hfilter] at h
  exact h

/-! #### 推论：模算术类的稀疏性 -/

/-- q ≥ 1 时映射 k ↦ r + q·k 严格单调，从而单射。 -/
lemma strictMono_mul_add (q r : ℕ) (hq : 0 < q) :
    StrictMono (fun k : ℕ => r + q * k) := by
  intro a b hab
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hab hq) r

/-- 模 q 算术类的局部稀疏性：对 q ≥ 1，任意 r, L，
    #{k ≤ L : r + q·k ∈ A}² ≤ 2·M·(2qL+1)。
    由单射 k↦r+qk 把算术类嵌入窗口 [r, r+qL]，再用核心定理。 -/
lemma bounded_sparsity_modClass (A : Set ℕ) (M : ℕ) (hM : ∀ n, repCount A n ≤ M)
    (q r L : ℕ) (hq : 0 < q) :
    ((Finset.range (L + 1)).filter (fun k => r + q * k ∈ A)).card ^ 2
      ≤ 2 * M * (2 * q * L + 1) := by
  let e : ℕ ↪ ℕ := ⟨fun k => r + q * k, (strictMono_mul_add q r hq).injective⟩
  let g : Finset ℕ := (Finset.range (L + 1)).filter (fun k => r + q * k ∈ A)
  let F : Finset ℕ := g.map e
  have hcardF : F.card = g.card := by simp [F]
  have hFsub : F ⊆ (Finset.Icc r (r + q * L)).filter (fun a => a ∈ A) := by
    intro a ha
    simp only [F, Finset.mem_map] at ha
    rcases ha with ⟨k, hkg, hk⟩
    have hkL : k ≤ L := by
      have : k ∈ Finset.range (L + 1) := (Finset.mem_filter.mp hkg).1
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp this)
    have hA : r + q * k ∈ A := (Finset.mem_filter.mp hkg).2
    have hk_eq : a = r + q * k := by simpa [e] using hk.symm
    subst a
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · constructor
      · omega
      · exact Nat.add_le_add_left (Nat.mul_le_mul_left q hkL) r
    · exact hA
  have hcard_le : F.card ≤ ((Finset.Icc r (r + q * L)).filter (fun a => a ∈ A)).card :=
    Finset.card_le_card hFsub
  have hloc := local_bounded_sparsity A M hM r (q * L)
  have hsquare : F.card ^ 2 ≤ ((Finset.Icc r (r + q * L)).filter (fun a => a ∈ A)).card ^ 2 := by
    exact pow_le_pow_left₀ (by positivity) hcard_le 2
  calc
    g.card ^ 2 = F.card ^ 2 := by rw [hcardF]
    _ ≤ ((Finset.Icc r (r + q * L)).filter (fun a => a ∈ A)).card ^ 2 := hsquare
    _ ≤ 2 * M * (2 * (q * L) + 1) := hloc
    _ = 2 * M * (2 * q * L + 1) := by ring

end ErdosTuran