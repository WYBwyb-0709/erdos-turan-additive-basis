import Mathlib
import ErdosTuran.Koenig

noncomputable section
open Classical
set_option linter.style.haveILetI false

/-!
# ρ 函数的形式化：与 Grekos–Haddad–Helou–Pihko (2003) 的精确对接

文献 `literature.md` §3.6 定义了 ρ(x) = 基 P of [0,x] 的有序表示数最大值的下确界，
并证明 (ET) ⟺ lim ρ(x) = ∞。本文件在 Lean 中形式化这一函数，并证明它与我们
D1 归约（`Koenig.lean`）的等价关系，把猜想重述为"ρ 无界"。

## 逻辑地位
- ρ 函数与等价性均为**已知结果**（Grekos et al. 2003），本文件是独立形式化，非新数学。
- 有序计数用 `repCountOrdered`（R），无序用 `repCount`（r）；桥接由既有引理
  `repCount_le_ordered`、`repCountOrdered_le_two_mul_repCount` 完成。
- 不证明、不证伪主猜想。
-/

namespace ErdosTuran

/-- 有序表示数的一致性：若两集合在 [0,n] 上成员资格一致，则 repCountOrdered 相同。
    因为表示 n 的 a 满足 a ≤ n 且 n-a ≤ n，只用到 [0,n] 内的信息。 -/
lemma repCountOrdered_congr_on {A B : Set ℕ} {n : ℕ}
    (h : ∀ a ≤ n, (a ∈ A) = (a ∈ B)) : repCountOrdered A n = repCountOrdered B n := by
  unfold repCountOrdered
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨har, haA, hnaA⟩
    have ha_le_n : a ≤ n := Nat.lt_succ_iff.mp har
    have hna_le_n : n - a ≤ n := Nat.sub_le _ _
    refine ⟨har, ?_, ?_⟩
    · rw [← h a ha_le_n]
      exact haA
    · rw [← h (n - a) hna_le_n]
      exact hnaA
  · rintro ⟨har, haB, hnaB⟩
    have ha_le_n : a ≤ n := Nat.lt_succ_iff.mp har
    have hna_le_n : n - a ≤ n := Nat.sub_le _ _
    refine ⟨har, ?_, ?_⟩
    · rw [h a ha_le_n]
      exact haB
    · rw [h (n - a) hna_le_n]
      exact hnaB

/-- 有序版 GoodFinset（对应 ρ 的定义）：A⊆[0,N] 覆盖 [0,N] 且有序表示数 ≤ K。 -/
def GoodFinsetOrd (K : ℕ) (N : ℕ) (A : Finset ℕ) : Prop :=
  (∀ a ∈ A, a ≤ N) ∧
  (∀ n ≤ N, 1 ≤ repCountOrdered (↑A : Set ℕ) n ∧ repCountOrdered (↑A : Set ℕ) n ≤ K)

/-- 存在性：对任意 N，取 A=[0,N] 与 K=N+1 即得 GoodFinsetOrd。
    证明用 0+n 覆盖，且 filter 的 card ≤ range(n+1).card = n+1 ≤ N+1。 -/
lemma exists_goodFinsetOrd (N : ℕ) : ∃ K : ℕ, ∃ A : Finset ℕ, GoodFinsetOrd K N A := by
  refine ⟨N + 1, Finset.range (N + 1), ?_⟩
  constructor
  · intro a ha
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  · intro n hn
    constructor
    · unfold repCountOrdered
      apply Finset.card_pos.mpr
      refine ⟨0, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by simp, by simpa using hn⟩
    · unfold repCountOrdered
      apply le_trans (Finset.card_le_card (by
        intro a ha
        simp only [Finset.mem_filter] at ha
        exact ha.1))
      rw [Finset.card_range]
      exact Nat.succ_le_succ hn

/-- ρ(N)：使 GoodFinsetOrd K N 成立的最小 K（对应文献的下确界）。 -/
noncomputable def rhoVal (N : ℕ) : ℕ :=
  Nat.find (exists_goodFinsetOrd N)

/-- ρ 的见证：GoodFinsetOrd (rhoVal N) N 成立。 -/
lemma rhoVal_spec (N : ℕ) : ∃ A : Finset ℕ, GoodFinsetOrd (rhoVal N) N A := by
  simpa [rhoVal] using (Nat.find_spec (exists_goodFinsetOrd N))

/-- ρ 的最小性：若 GoodFinsetOrd K N A 成立，则 rhoVal N ≤ K。 -/
lemma rhoVal_le {N K : ℕ} {A : Finset ℕ} (h : GoodFinsetOrd K N A) : rhoVal N ≤ K := by
  simpa [rhoVal] using (Nat.find_min' (exists_goodFinsetOrd N) (m := K) ⟨A, h⟩)

/-- 截断封闭性：若 A 覆盖 [0,N₂] 且表示数 ≤ K，则 A∩[0,N₁] 覆盖 [0,N₁] 且表示数 ≤ K
    （对 N₁ ≤ N₂）。原因：表示 n ≤ N₁ 的两个加数都 ≤ n ≤ N₁，故截断不影响。 -/
lemma goodFinsetOrd_restrict {K N₁ N₂ : ℕ} {A : Finset ℕ} (hN : N₁ ≤ N₂)
    (hA : GoodFinsetOrd K N₂ A) :
    GoodFinsetOrd K N₁ (A.filter (fun a => a ≤ N₁)) := by
  constructor
  · intro a ha
    exact (Finset.mem_filter.mp ha).2
  · intro n hn
    have hcongr : ∀ a ≤ n, (a ∈ (↑(A.filter (fun a => a ≤ N₁)) : Set ℕ)) = (a ∈ (↑A : Set ℕ)) := by
      intro a ha_le_n
      apply propext
      constructor
      · intro ha
        exact (Finset.mem_filter.mp ha).1
      · intro ha
        exact Finset.mem_filter.mpr ⟨ha, le_trans ha_le_n hn⟩
    have hrep := repCountOrdered_congr_on hcongr (n := n)
    constructor
    · rw [hrep]
      exact (hA.2 n (le_trans hn hN)).1
    · rw [hrep]
      exact (hA.2 n (le_trans hn hN)).2

/-- ρ 单调性（Grekos et al. 2003 Lemma 1.2）：N₁ ≤ N₂ ⇒ rhoVal N₁ ≤ rhoVal N₂。 -/
lemma rhoVal_mono {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) : rhoVal N₁ ≤ rhoVal N₂ := by
  rcases rhoVal_spec N₂ with ⟨A, hA⟩
  exact rhoVal_le (goodFinsetOrd_restrict hN hA)

/-- 桥接（无序→有序）：GoodFinset M N A ⇒ GoodFinsetOrd (2*M) N A。 -/
lemma goodFinset_to_ord {M N : ℕ} {A : Finset ℕ} (h : GoodFinset M N A) :
    GoodFinsetOrd (2 * M) N A := by
  constructor
  · exact h.1
  · intro n hn
    constructor
    · exact (h.2 n hn).1.trans (repCount_le_ordered (↑A : Set ℕ) n)
    · exact (repCountOrdered_le_two_mul_repCount (↑A : Set ℕ) n).trans
        (Nat.mul_le_mul_left 2 (h.2 n hn).2)

/-- 桥接（有序→无序）：GoodFinsetOrd K N A ⇒ GoodFinset K N A。 -/
lemma goodFinsetOrd_to_unord {K N : ℕ} {A : Finset ℕ} (h : GoodFinsetOrd K N A) :
    GoodFinset K N A := by
  constructor
  · exact h.1
  · intro n hn
    constructor
    · have hR : 1 ≤ repCountOrdered (↑A : Set ℕ) n := (h.2 n hn).1
      have hRle : repCountOrdered (↑A : Set ℕ) n ≤ 2 * repCount (↑A : Set ℕ) n :=
        repCountOrdered_le_two_mul_repCount (↑A : Set ℕ) n
      omega
    · exact (repCount_le_ordered (↑A : Set ℕ) n).trans (h.2 n hn).2

/-- ρ(N) ≤ 2M 当 GoodFinset M N A 成立（由上界引理）。 -/
lemma rhoVal_le_two_mul_of_good {M N : ℕ} {A : Finset ℕ} (h : GoodFinset M N A) :
    rhoVal N ≤ 2 * M :=
  rhoVal_le (goodFinset_to_ord h)

/-- GoodFinset M N A 当 rhoVal N ≤ M（由 ρ 见证 + 有序→无序）。 -/
lemma good_of_rhoVal_le {M N : ℕ} (h : rhoVal N ≤ M) : ∃ A : Finset ℕ, GoodFinset M N A := by
  rcases rhoVal_spec N with ⟨A, hA⟩
  refine ⟨A, ?_⟩
  apply goodFinsetOrd_to_unord
  constructor
  · exact hA.1
  · intro n hn
    constructor
    · exact hA.2 n hn |>.1
    · exact (hA.2 n hn).2.trans h

/-- ρ 的无界性 ⟺ 猜想的有限阈值命题。
    这是把 `conjecture_iff_finite_threshold` 用 ρ 重新表述，与文献 (ETρ) 精确对接。 -/
theorem conjecture_iff_rho_unbounded :
    (∀ A : Set ℕ, IsAsymptoticBasis A → ¬ IsBounded A) ↔
    ¬ (∃ K : ℕ, ∀ N : ℕ, rhoVal N ≤ K) := by
  rw [conjecture_iff_finite_threshold]
  constructor
  · intro hfin hK
    rcases hK with ⟨K, hK⟩
    obtain ⟨N, hN⟩ := hfin K
    obtain ⟨A, hA⟩ := good_of_rhoVal_le (hK N)
    exact hN A hA
  · intro hrho M
    by_contra hno
    apply hrho
    refine ⟨2 * M, ?_⟩
    intro N
    by_contra hNM
    apply hno
    refine ⟨N, ?_⟩
    intro A hA
    exact hNM (rhoVal_le_two_mul_of_good hA)

end ErdosTuran
