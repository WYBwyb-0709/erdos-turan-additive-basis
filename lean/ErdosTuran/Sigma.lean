import ErdosTuran.CardLowerBound
import ErdosTuran.Theorem69
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Push
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Cases
import Mathlib.Tactic.CongrExclamation

noncomputable section
open Classical
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

/-!
# Grekos et al. 2003, §3.12–3.18: σ 函数与 Lemma 3.16 / Corollary 3.17

论文 §3.12 定义：有限基（finite basis）是有限非空 P⊆ℕ 且是 N[max P] 的基；
B(#n) 是恰有 n 个元素的有限基之集；σ(n)=min{s(P):P∈B(#n)}（n≥1）。
Lemma 3.13：σ 递增；Remark 3.14：1≤σ(n)≤n；
Lemma 3.16：τ(n−1)≤σ(n)≤τ(n(n+1)/2−1)；
Corollary 3.17：lim σ(n)=lim τ(n)=Λ，故 (ETσ) lim σ(n)=∞。

本文件形式化 Lemma 3.16 与 Cor 3.17 的有限框架核心（σ 有界⟺τ 有界）。
关键构造：
- 下界 τ(n−1)≤σ(n)：n 元素有限基 P 的 max P≥n−1，截断 P∩[0,n−1] 是 [0,n−1] 基，s 不增。
- 上界 σ(n)≤τ(n(n+1)/2−1)：取 τ(x) 最优基 Q（x=n(n+1)/2−1），由 Lemma 3.15（card_lower_sq）
  得 |Q|≥n；取 Q 的 n 个最小元素 P，则 P 覆盖 [0,max P]（因 m≤max P 的表示只用 ≤m 的元素），
  故 P 是有限基，s(P)≤s(Q)。

**逻辑地位**：论文已知结果的独立形式化，非新数学，不证明/证伪 Erdős–Turán 猜想。
-/

namespace ErdosTuran

/-! ### 有限基与 σ 函数 -/

/-- 有限基（论文 §3.12）：有限非空 P 且是 N[max P] 的基。
    用 P.sup id 作 max（空集为 0），故附加非空条件排除退化。 -/
def IsFiniteBasis (P : Finset ℕ) : Prop :=
  P.Nonempty ∧ (∀ n ≤ P.sup id, 1 ≤ repPairs P n)

/-- B(#n)：恰有 n 个元素的有限基。 -/
def IsBasisCard (n : ℕ) (P : Finset ℕ) : Prop :=
  IsFiniteBasis P ∧ P.card = n

/-- range n 的 sup id ≤ n−1。 -/
lemma sup_range_id_le (n : ℕ) : (Finset.range n).sup id ≤ n - 1 := by
  apply Finset.sup_le
  intro a ha
  change a ≤ n - 1
  exact Nat.le_pred_of_lt (Finset.mem_range.mp ha)

/-- P=[0,n−1] 是 n 元素有限基（n≥1）。覆盖：m≤n−1 时 0+m 是表示。 -/
lemma range_isBasisCard (n : ℕ) (hn : 0 < n) : IsBasisCard n (Finset.range n) := by
  constructor
  · constructor
    · exact ⟨0, by simp [hn]⟩
    · intro m hm
      have hsup := sup_range_id_le n
      have hm_lt : m < n := by omega
      unfold repPairs
      apply Finset.card_pos.mpr
      refine ⟨(0, m), ?_⟩
      rw [mem_repPairsSet]
      constructor
      · simp [Finset.mem_range, hn]
      · constructor
        · simp [Finset.mem_range, hm_lt]
        · simp
  · simp

/-- 存在性：对每个 n≥1，存在 n 元素有限基。 -/
lemma exists_isBasisCard (n : ℕ) (hn : 0 < n) :
    ∃ P : Finset ℕ, IsBasisCard n P := ⟨Finset.range n, range_isBasisCard n hn⟩

/-- repPairs (range n) m ≤ n（投影第一分量到 range n 是单射）。 -/
lemma repPairs_range_le (n m : ℕ) : repPairs (Finset.range n) m ≤ n := by
  have hle : repPairs (Finset.range n) m ≤ (Finset.range n).card := by
    unfold repPairs
    apply Finset.card_le_card_of_injOn (f := fun p => p.1)
    · intro p hp
      change p ∈ repPairsSet (Finset.range n) m at hp
      rw [mem_repPairsSet] at hp
      exact Finset.mem_range.mpr (by simpa using hp.1)
    · intro p hp q hq heq
      change p ∈ repPairsSet (Finset.range n) m at hp
      change q ∈ repPairsSet (Finset.range n) m at hq
      rw [mem_repPairsSet] at hp hq
      have heq' : p.1 = q.1 := by simpa using heq
      have hp_sum : p.1 + p.2 = m := hp.2.2
      have hq_sum : q.1 + q.2 = m := hq.2.2
      have hp2eq : p.2 = q.2 := by omega
      exact Prod.ext heq' hp2eq
  simpa using hle

/-- σ 的存在性（K 界）：sOf (range n) ≤ n，故取 K=n。 -/
lemma exists_sigmaB (n : ℕ) (hn : 0 < n) : ∃ K : ℕ, ∃ P : Finset ℕ,
    IsBasisCard n P ∧ sOf P ≤ K := by
  refine ⟨n, Finset.range n, range_isBasisCard n hn, ?_⟩
  unfold sOf
  apply Finset.sup_le
  intro m hm
  exact repPairs_range_le n m

/-- **σ(n)**（n≥1）：n 元素有限基的 s(P) 最小值；n=0 约定为 0。 -/
noncomputable def sigmaVal (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else Nat.find (exists_sigmaB n (Nat.pos_of_ne_zero h))

/-- σ 见证（n≥1）：存在 n 元素有限基 P 使 sOf P ≤ sigmaVal n。 -/
lemma sigmaVal_spec_basis (n : ℕ) (hn : 0 < n) :
    ∃ P : Finset ℕ, IsBasisCard n P ∧ sOf P ≤ sigmaVal n := by
  unfold sigmaVal
  split_ifs with h
  · omega
  · exact Nat.find_spec (exists_sigmaB n (Nat.pos_of_ne_zero h))

/-- σ 最小性（n≥1）：任意 n 元素有限基 P，sigmaVal n ≤ sOf P。 -/
lemma sigmaVal_le_sOf {n : ℕ} {P : Finset ℕ} (hn : 0 < n) (hP : IsBasisCard n P) :
    sigmaVal n ≤ sOf P := by
  unfold sigmaVal
  split_ifs with h
  · omega
  · apply Nat.find_min' (exists_sigmaB n (Nat.pos_of_ne_zero h))
    exact ⟨P, hP, le_rfl⟩


/-! ### σ 的基本性质（Lemma 3.13 / Remark 3.14） -/

/-- Remark 3.14（下）：1 ≤ σ(n)（n≥1）。σ 见证 P 覆盖 0，故 s(P)≥1。 -/
lemma one_le_sigmaVal (n : ℕ) (hn : 0 < n) : 1 ≤ sigmaVal n := by
  obtain ⟨P, hPcard, hPs⟩ := sigmaVal_spec_basis n hn
  have hcov : 1 ≤ repPairs P 0 := hPcard.1.2 0 (by
    have hnonempty : 0 ≤ P.sup id := Nat.zero_le _
    exact hnonempty)
  have hle : repPairs P 0 ≤ sOf P := repPairs_le_sOf P 0
  omega

/-- Remark 3.14（上）：σ(n) ≤ n（n≥1），由 σ 最小性 + range n 见证 sOf≤n。 -/
lemma sigmaVal_le_self (n : ℕ) (hn : 0 < n) : sigmaVal n ≤ n := by
  calc
    sigmaVal n ≤ sOf (Finset.range n) := sigmaVal_le_sOf hn (range_isBasisCard n hn)
    _ ≤ n := by
      unfold sOf
      apply Finset.sup_le
      intro m hm
      exact repPairs_range_le n m

/-! ### firstMin：取 Finset 的 m 个最小元素（用于上界与 σ 单调） -/

/-- 按值排序的同构 Fin Q.card ≃o Q。 -/
private def iso (Q : Finset ℕ) : Fin Q.card ≃o Q := Q.orderIsoOfFin rfl

/-- Q 的 m 个最小元素（m ≤ Q.card）。 -/
private def firstMin (Q : Finset ℕ) (m : ℕ) (hm : m ≤ Q.card) : Finset ℕ :=
  (Finset.univ : Finset (Fin m)).image (fun i => (↑((iso Q) ⟨i.1, by omega⟩) : ℕ))

private lemma firstMin_card (Q : Finset ℕ) (m : ℕ) (hm : m ≤ Q.card) :
    (firstMin Q m hm).card = m := by
  unfold firstMin
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b hab
    apply Fin.ext
    have hsub : (iso Q) ⟨a.1, by omega⟩ = (iso Q) ⟨b.1, by omega⟩ := Subtype.ext hab
    have hfin := (iso Q).injective hsub
    simpa using congrArg Fin.val hfin

private lemma firstMin_subset (Q : Finset ℕ) (m : ℕ) (hm : m ≤ Q.card) :
    firstMin Q m hm ⊆ Q := by
  intro a ha
  unfold firstMin at ha
  rw [Finset.mem_image] at ha
  rcases ha with ⟨i, hi, rfl⟩
  exact ((iso Q) ⟨i.1, by omega⟩).2

/-- a∈Q 且 a ≤ 第 (m−1) 小元素 ⇒ a ∈ firstMin（m≥1）。 -/
private lemma mem_firstMin_of_le {Q : Finset ℕ} {m : ℕ} (hm : m ≤ Q.card) (hmpos : 0 < m)
    {a : ℕ} (haQ : a ∈ Q) (ha_le : a ≤ (↑((iso Q) ⟨m - 1, by omega⟩) : ℕ)) :
    a ∈ firstMin Q m hm := by
  unfold firstMin
  rw [Finset.mem_image]
  let j : Fin Q.card := (iso Q).symm ⟨a, haQ⟩
  have hjval : j.1 < m := by
    have hle_iso : (iso Q) j ≤ (iso Q) ⟨m - 1, by omega⟩ := by
      change (↑((iso Q) j) : ℕ) ≤ (↑((iso Q) ⟨m - 1, by omega⟩) : ℕ)
      simpa [j] using ha_le
    have hfin_le : j ≤ ⟨m - 1, by omega⟩ := (iso Q).le_iff_le.mp hle_iso
    have hval_le : j.1 ≤ m - 1 := hfin_le
    omega
  refine ⟨⟨j.1, hjval⟩, Finset.mem_univ _, ?_⟩
  change (↑((iso Q) ⟨j.1, by omega⟩) : ℕ) = a
  have hfin_eq : (⟨j.1, by omega⟩ : Fin Q.card) = j := by
    apply Fin.ext
    simp [j]
  rw [hfin_eq]
  simp [j]

/-- firstMin 的 sup id = 第 (m−1) 小元素（m≥1）。 -/
private lemma firstMin_sup (Q : Finset ℕ) (m : ℕ) (hm : m ≤ Q.card) (hmpos : 0 < m) :
    (firstMin Q m hm).sup id = (↑((iso Q) ⟨m - 1, by omega⟩) : ℕ) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro a ha
    unfold firstMin at ha
    rw [Finset.mem_image] at ha
    rcases ha with ⟨i, hi, rfl⟩
    have hi_le : i.1 ≤ m - 1 := by omega
    have hfin_le : (⟨i.1, by omega⟩ : Fin Q.card) ≤ ⟨m - 1, by omega⟩ := by
      exact hi_le
    have := (iso Q).monotone hfin_le
    change (↑((iso Q) ⟨i.1, by omega⟩) : ℕ) ≤ (↑((iso Q) ⟨m - 1, by omega⟩) : ℕ)
    simpa using this
  · exact Finset.le_sup (f := id) (by
      unfold firstMin
      rw [Finset.mem_image]
      exact ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, by simp⟩)


/-! ### Lemma 3.16 下界：τ(n−1) ≤ σ(n) -/

/-- n 元素有限基的 sup id ≥ n−1（n 个不同自然数 ≤ sup id，故 n ≤ sup id + 1）。 -/
private lemma finiteBasis_sup_ge {P : Finset ℕ} {n : ℕ} (hP : IsBasisCard n P) :
    n - 1 ≤ P.sup id := by
  have hcard : P.card = n := hP.2
  have hsub : P ⊆ Finset.range (P.sup id + 1) := by
    intro a ha
    apply Finset.mem_range.mpr
    have : a ≤ P.sup id := Finset.le_sup (f := id) ha
    omega
  have hle_card : P.card ≤ (Finset.range (P.sup id + 1)).card := Finset.card_le_card hsub
  rw [hcard, Finset.card_range] at hle_card
  omega

/-- P∩[0,N] 保留 [0,N] 覆盖（若 P 覆盖 [0,max P] 且 N≤max P）。 -/
private lemma finiteBasis_restrict_cover {P : Finset ℕ} (hP : IsFiniteBasis P)
    {N : ℕ} (hN : N ≤ P.sup id) : IsBasisFinset (P.filter (fun a => a ≤ N)) N := by
  constructor
  · intro a ha
    exact (Finset.mem_filter.mp ha).2
  · intro n hn
    have hc : ∀ a ≤ n, (a ∈ (↑(P.filter (fun a => a ≤ N)) : Set ℕ)) = (a ∈ (↑P : Set ℕ)) := by
      intro a ha_le
      apply propext
      constructor
      · intro ha
        exact (Finset.mem_filter.mp ha).1
      · intro ha
        exact Finset.mem_filter.mpr ⟨ha, le_trans ha_le hn⟩
    have hrep := repCountOrdered_congr_on hc (n := n)
    rw [repCountOrdered_eq_repPairs, repCountOrdered_eq_repPairs] at hrep
    rw [hrep]
    exact hP.2 n (le_trans hn hN)

/-- **Lemma 3.16（下界）**：n≥1 ⇒ tauVal (n−1) ≤ sigmaVal n。 -/
lemma tau_pred_le_sigmaVal (n : ℕ) (hn : 0 < n) : tauVal (n - 1) ≤ sigmaVal n := by
  obtain ⟨P, hPcard, hPs⟩ := sigmaVal_spec_basis n hn
  let P' := P.filter (fun a => a ≤ n - 1)
  have hsup_ge : n - 1 ≤ P.sup id := finiteBasis_sup_ge hPcard
  have hP'basis : IsBasisFinset P' (n - 1) := finiteBasis_restrict_cover hPcard.1 hsup_ge
  have htau_s : tauVal (n - 1) ≤ sOf P' := tauVal_le_sOf hP'basis
  have hs_mono : sOf P' ≤ sOf P := sOf_mono (by
    intro a ha
    exact (Finset.mem_filter.mp ha).1)
  omega


/-! ### Lemma 3.16 上界：σ(n) ≤ τ(n(n+1)/2−1) -/

/-- IsBasisFinset P x ⇒ ∀ m≤x, ∃ a∈P, ∃ b∈P, a+b=m（repPairs≥1 ⇒ 表示对存在）。 -/
private lemma basis_cover_pairs {P : Finset ℕ} {x : ℕ} (hP : IsBasisFinset P x) :
    ∀ m ≤ x, ∃ a ∈ P, ∃ b ∈ P, a + b = m := by
  intro m hm
  have hcard : 1 ≤ repPairs P m := hP.2 m hm
  unfold repPairs at hcard
  have hne : (repPairsSet P m).Nonempty := Finset.card_pos.mp hcard
  rcases hne with ⟨p, hp⟩
  rw [mem_repPairsSet] at hp
  exact ⟨p.1, hp.1, p.2, hp.2.1, hp.2.2⟩

/-- 三角数半值表达式的算术恒等式（n≥1）。 -/
private lemma eight_tri_minus (n : ℕ) (hn : 0 < n) :
    8 * (n * (n + 1) / 2 - 1) + 9 = (2 * n + 1) ^ 2 := by
  have heven : 2 ∣ n * (n + 1) := by
    rw [← even_iff_two_dvd]
    exact Nat.even_mul_succ_self n
  have hdiv : n * (n + 1) / 2 * 2 = n * (n + 1) := Nat.div_mul_cancel heven
  have hprod : 2 ≤ n * (n + 1) := by nlinarith
  have htpos : 0 < n * (n + 1) / 2 := Nat.div_pos hprod (by norm_num)
  calc
    8 * (n * (n + 1) / 2 - 1) + 9 = 8 * (n * (n + 1) / 2) + 1 := by omega
    _ = 4 * (n * (n + 1) / 2 * 2) + 1 := by omega
    _ = 4 * (n * (n + 1)) + 1 := by rw [hdiv]
    _ = (2 * n + 1) ^ 2 := by ring

/-- τ(x) 最优基（x=n(n+1)/2−1）的 card ≥ n（n≥1），由 Lemma 3.15。 -/
private lemma tau_basis_card_ge (n : ℕ) (hn : 0 < n) :
    ∀ {Q : Finset ℕ}, IsBasisFinset Q (n * (n + 1) / 2 - 1) → n ≤ Q.card := by
  intro Q hQ
  have hcover := basis_cover_pairs hQ
  have hlower := card_lower_sq hcover
  rw [eight_tri_minus n hn] at hlower
  nlinarith

/-- IsBasisFinset Q x ⇒ IsFiniteBasis Q（[0,x] 基是有限基）。 -/
private lemma basisFinset_to_finiteBasis {Q : Finset ℕ} {x : ℕ} (hQ : IsBasisFinset Q x) :
    IsFiniteBasis Q := by
  constructor
  · have hcard : 1 ≤ repPairs Q 0 := hQ.2 0 (Nat.zero_le x)
    unfold repPairs at hcard
    have hne : (repPairsSet Q 0).Nonempty := Finset.card_pos.mp hcard
    rcases hne with ⟨p, hp⟩
    rw [mem_repPairsSet] at hp
    exact ⟨p.1, hp.1⟩
  · intro m hm
    have hsup_le : Q.sup id ≤ x := by
      apply Finset.sup_le
      intro a ha
      exact hQ.1 a ha
    exact hQ.2 m (le_trans hm hsup_le)

/-- 若 Q 是有限基、m≤|Q|、m≥1，则 Q 的 m 个最小元素 firstMin 是有限基。 -/
private lemma firstMin_isFiniteBasis {Q : Finset ℕ} {m : ℕ} (hQ : IsFiniteBasis Q)
    (hm : m ≤ Q.card) (hmpos : 0 < m) : IsFiniteBasis (firstMin Q m hm) := by
  constructor
  · unfold firstMin
    apply Finset.card_pos.mp
    rw [Finset.card_image_of_injective]
    · simpa using hmpos
    · intro a b hab
      apply Fin.ext
      have hsub : (iso Q) ⟨a.1, by omega⟩ = (iso Q) ⟨b.1, by omega⟩ := Subtype.ext hab
      have hfin := (iso Q).injective hsub
      simpa using congrArg Fin.val hfin
  · intro m' hm'
    have hsup : (firstMin Q m hm).sup id = (↑((iso Q) ⟨m - 1, by omega⟩) : ℕ) :=
      firstMin_sup Q m hm hmpos
    have hm'_le_max : m' ≤ (↑((iso Q) ⟨m - 1, by omega⟩) : ℕ) := by omega
    have hmax_mem : (↑((iso Q) ⟨m - 1, by omega⟩) : ℕ) ∈ Q := ((iso Q) ⟨m - 1, by omega⟩).2
    have hmax_le_sup : (↑((iso Q) ⟨m - 1, by omega⟩) : ℕ) ≤ Q.sup id :=
      Finset.le_sup (f := id) hmax_mem
    have hm'_le_sup : m' ≤ Q.sup id := le_trans hm'_le_max hmax_le_sup
    have hcard : 1 ≤ repPairs Q m' := hQ.2 m' hm'_le_sup
    rcases Finset.card_pos.mp hcard with ⟨p, hp⟩
    change p ∈ repPairsSet Q m' at hp
    rw [mem_repPairsSet] at hp
    have ha_le_max : p.1 ≤ (↑((iso Q) ⟨m - 1, by omega⟩) : ℕ) := by omega
    have hb_le_max : p.2 ≤ (↑((iso Q) ⟨m - 1, by omega⟩) : ℕ) := by omega
    have ha_first : p.1 ∈ firstMin Q m hm := mem_firstMin_of_le hm hmpos hp.1 ha_le_max
    have hb_first : p.2 ∈ firstMin Q m hm := mem_firstMin_of_le hm hmpos hp.2.1 hb_le_max
    unfold repPairs
    apply Finset.card_pos.mpr
    refine ⟨p, ?_⟩
    change p ∈ repPairsSet (firstMin Q m hm) m'
    rw [mem_repPairsSet]
    exact ⟨ha_first, hb_first, hp.2.2⟩

/-- **Lemma 3.16（上界）**：n≥1 ⇒ sigmaVal n ≤ tauVal (n*(n+1)/2−1)。 -/
lemma sigmaVal_le_tau_tri (n : ℕ) (hn : 0 < n) :
    sigmaVal n ≤ tauVal (n * (n + 1) / 2 - 1) := by
  let x := n * (n + 1) / 2 - 1
  obtain ⟨Q, hQbasis, hQs⟩ := tauVal_spec_basis x
  have hcard_ge : n ≤ Q.card := tau_basis_card_ge n hn hQbasis
  let P := firstMin Q n hcard_ge
  have hQfb : IsFiniteBasis Q := basisFinset_to_finiteBasis hQbasis
  have hPfb : IsFiniteBasis P := firstMin_isFiniteBasis hQfb hcard_ge hn
  have hPcard : P.card = n := firstMin_card Q n hcard_ge
  have hPsub : P ⊆ Q := firstMin_subset Q n hcard_ge
  have hs_mono : sOf P ≤ sOf Q := sOf_mono hPsub
  calc
    sigmaVal n ≤ sOf P := sigmaVal_le_sOf hn ⟨hPfb, hPcard⟩
    _ ≤ sOf Q := hs_mono
    _ ≤ tauVal x := hQs


/-! ### Lemma 3.13（σ 单调）与 Corollary 3.17 -/

/-- **Lemma 3.13**：σ 递增：0 < m ≤ n ⇒ sigmaVal m ≤ sigmaVal n。 -/
lemma sigmaVal_mono {m n : ℕ} (hmpos : 0 < m) (hmn : m ≤ n) :
    sigmaVal m ≤ sigmaVal n := by
  obtain ⟨P, hPcard, hPs⟩ := sigmaVal_spec_basis n (by omega)
  have hm_le_card : m ≤ P.card := by rw [hPcard.2]; exact hmn
  let Pm := firstMin P m hm_le_card
  have hPmfb : IsFiniteBasis Pm := firstMin_isFiniteBasis hPcard.1 hm_le_card hmpos
  have hPmcard : Pm.card = m := firstMin_card P m hm_le_card
  have hPmsub : Pm ⊆ P := firstMin_subset P m hm_le_card
  have hs_mono : sOf Pm ≤ sOf P := sOf_mono hPmsub
  calc
    sigmaVal m ≤ sOf Pm := sigmaVal_le_sOf hmpos ⟨hPmfb, hPmcard⟩
    _ ≤ sOf P := hs_mono
    _ ≤ sigmaVal n := hPs

/-- **Corollary 3.17（有限框架核心）**：σ 有界 ⟺ τ 有界。 -/
theorem sigma_bounded_iff_tau_bounded :
    (∃ K : ℕ, ∀ n : ℕ, 0 < n → sigmaVal n ≤ K) ↔
    (∃ K : ℕ, ∀ x : ℕ, tauVal x ≤ K) := by
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨K, ?_⟩
    intro x
    -- τ(x) = τ((x+1)−1) ≤ σ(x+1) ≤ K
    have hxpos : 0 < x + 1 := Nat.succ_pos x
    have hts := tau_pred_le_sigmaVal (x + 1) hxpos
    have hxsub : (x + 1) - 1 = x := by omega
    rw [hxsub] at hts
    exact hts.trans (hK (x + 1) hxpos)
  · rintro ⟨K, hK⟩
    refine ⟨K, ?_⟩
    intro n hn
    exact (sigmaVal_le_tau_tri n hn).trans (hK (n * (n + 1) / 2 - 1))

/-- **(ETσ)**：猜想 ⟺ σ 无界。由 `conjecture_iff_tau_unbounded` 与上界等价直接得。 -/
theorem conjecture_iff_sigma_unbounded :
    (∀ A : Set ℕ, IsAsymptoticBasis A → ¬ IsBounded A) ↔
    ¬ (∃ K : ℕ, ∀ n : ℕ, 0 < n → sigmaVal n ≤ K) := by
  rw [conjecture_iff_tau_unbounded, sigma_bounded_iff_tau_bounded]

end ErdosTuran