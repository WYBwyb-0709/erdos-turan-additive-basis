import Mathlib
import ErdosTuran.AlphaBounds

noncomputable section
open Classical
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

/-!
# Grekos et al. 2003, §3: Lemma 3.3 / Corollary 3.4 的有限框架形式化

论文 §3 定义 ρ(x)=min_{P∈B(x)} max_{n≤x} r(P,n)，τ(x)=min_{P∈B(x)} s(P)，
其中 s(P)=sup_n r(P,n)。本文件在已有有限集框架（rhoVal/tauVal/sOf）中真证：

- **Lemma 3.3**：ρ(x) ≤ τ(x) ≤ ρ(2x)。
- **Lemma 3.2**：τ 单调递增。
- **Corollary 3.4（有限框架）**：ρ 有界 ⟺ τ 有界，
  因而 `conjecture_iff_rho_unbounded` 可用 τ 重述（(ETτ)：τ 无界）。

由截断论证，论文的 τ（允许无限基 P）极小总可由有限集达到（见 `Tau.lean` 头部），
故本文件的 tauVal 等于论文 τ，Lemma 3.3/3.2/Cor 3.4 与论文逐字对应。

**逻辑地位**：论文已知结果的独立形式化，非新数学，不证明/证伪 Erdős–Turán 猜想。
-/

namespace ErdosTuran

/-- s(P) 在截断下不增：若 Q⊆P，则 sOf Q ≤ sOf P。
    因 repPairs Q n ≤ repPairs P n 逐点（表示对数随集合单调），取上确界即得。 -/
lemma repPairs_mono_set {Q P : Finset ℕ} (hsub : Q ⊆ P) (n : ℕ) :
    repPairs Q n ≤ repPairs P n := by
  unfold repPairs
  apply Finset.card_le_card
  intro p hp
  rw [mem_repPairsSet] at hp ⊢
  exact ⟨hsub hp.1, hsub hp.2.1, hp.2.2⟩

/-- rhoOf 对集合单调：Q⊆P ⇒ rhoOf(Q,x) ≤ rhoOf(P,x)。 -/
lemma rhoOf_mono_set {Q P : Finset ℕ} (hsub : Q ⊆ P) (x : ℕ) :
    rhoOf Q x ≤ rhoOf P x := by
  unfold rhoOf
  apply Finset.sup_le
  intro n hn
  exact (repPairs_mono_set hsub n).trans
    (Finset.le_sup (f := fun n => repPairs P n) hn)

/-- s(P) 在截断下不增：Q⊆P ⇒ sOf Q ≤ sOf P（逐点 repPairs 单调 + 上确界）。 -/
lemma sOf_mono {Q P : Finset ℕ} (hsub : Q ⊆ P) : sOf Q ≤ sOf P := by
  unfold sOf
  apply Finset.sup_le
  intro n hn
  exact (repPairs_mono_set hsub n).trans (repPairs_le_sOf P n)

/-- **Lemma 3.3（左）**：ρ(x) ≤ τ(x)。
    取达 τ 极小的基 P：ρ(x)≤rhoOf(P,x)≤sOf(P)≤tauVal(x)。 -/
lemma rhoVal_le_tauVal (x : ℕ) : rhoVal x ≤ tauVal x := by
  obtain ⟨P, hP, hPs⟩ := tauVal_spec_basis x
  have hrho_rhoOf : rhoVal x ≤ rhoOf P x := rhoVal_le_rhoOf hP
  have hrhoOf_s : rhoOf P x ≤ sOf P := rhoOf_le_sOf hP.1
  exact hrho_rhoOf.trans (hrhoOf_s.trans hPs)

/-- 截断保持 [0,x] 基：P∈B(x) ⇒ P∩[0,N]∈B(N)（N≤x）。 -/
lemma isBasisFinset_restrict {P : Finset ℕ} {x N : ℕ} (hN : N ≤ x)
    (hP : IsBasisFinset P x) : IsBasisFinset (P.filter (fun a => a ≤ N)) N := by
  constructor
  · intro a ha
    exact (Finset.mem_filter.mp ha).2
  · intro n hn
    have hc : ∀ a ≤ n,
        (a ∈ (↑(P.filter (fun a => a ≤ N)) : Set ℕ)) = (a ∈ (↑P : Set ℕ)) := by
      intro a hale
      apply propext
      constructor
      · intro ha
        exact (Finset.mem_filter.mp ha).1
      · intro ha
        exact Finset.mem_filter.mpr ⟨ha, le_trans hale hn⟩
    have hrep := repCountOrdered_congr_on hc (n := n)
    rw [repCountOrdered_eq_repPairs, repCountOrdered_eq_repPairs] at hrep
    rw [hrep]
    exact hP.2 n (le_trans hn hN)

/-- **Lemma 3.3（右）**：τ(x) ≤ ρ(2x)。
    取达 ρ(2x) 极小的基 P，截断到 [0,x] 得 P'∈B(x)，
    τ(x)≤sOf(P')≤sOf(P)≤rhoOf(P,2x)≤rhoVal(2x)。 -/
lemma tauVal_le_rhoVal_two_mul (x : ℕ) : tauVal x ≤ rhoVal (2 * x) := by
  obtain ⟨P, hP, hPrho⟩ := rhoVal_spec_basis (2 * x)
  let P' := P.filter (fun a => a ≤ x)
  have hP' : IsBasisFinset P' x := isBasisFinset_restrict (by omega) hP
  have htau_s : tauVal x ≤ sOf P' := tauVal_le_sOf hP'
  have hP'_bound : ∀ a ∈ P', a ≤ x := hP'.1
  have hsP'_eq : sOf P' = rhoOf P' (2 * x) := sOf_eq_rhoOf_two_mul hP'_bound
  have hrho_mono : rhoOf P' (2 * x) ≤ rhoOf P (2 * x) := rhoOf_mono_set (by
    intro a ha
    exact (Finset.mem_filter.mp ha).1) (2 * x)
  -- hPrho : rhoOf P (2*x) ≤ rhoVal (2*x)（来自 rhoVal_spec_basis）
  exact htau_s.trans (le_of_eq hsP'_eq) |>.trans (hrho_mono.trans hPrho)

/-- **Lemma 3.2**：τ 单调递增：x≤y ⇒ tauVal x ≤ tauVal y。 -/
lemma tauVal_mono {x y : ℕ} (hxy : x ≤ y) : tauVal x ≤ tauVal y := by
  obtain ⟨P, hP, hPs⟩ := tauVal_spec_basis y
  let P' := P.filter (fun a => a ≤ x)
  have hP' : IsBasisFinset P' x := isBasisFinset_restrict hxy hP
  have htau_s : tauVal x ≤ sOf P' := tauVal_le_sOf hP'
  have hs_mono : sOf P' ≤ sOf P := sOf_mono (by
    intro a ha
    exact (Finset.mem_filter.mp ha).1)
  exact htau_s.trans (hs_mono.trans hPs)

/-- **Corollary 3.4（有限框架）**：ρ 有界 ⟺ τ 有界。
    方向 1：τ≤K ⇒ ρ≤K（由 Lemma 3.3 左 ρ≤τ）。
    方向 2：ρ≤K ⇒ τ≤K（由 Lemma 3.3 右 τ(x)≤ρ(2x)≤K）。 -/
theorem rho_bounded_iff_tau_bounded :
    (∃ K : ℕ, ∀ N : ℕ, rhoVal N ≤ K) ↔
    (∃ K : ℕ, ∀ N : ℕ, tauVal N ≤ K) := by
  constructor
  · rintro ⟨K, hK⟩  -- ρ 有界 ⇒ τ 有界：τ(N)≤ρ(2N)≤K
    refine ⟨K, ?_⟩
    intro N
    exact (tauVal_le_rhoVal_two_mul N).trans (hK (2 * N))
  · rintro ⟨K, hK⟩  -- τ 有界 ⇒ ρ 有界：ρ(N)≤τ(N)≤K
    refine ⟨K, ?_⟩
    intro N
    exact (rhoVal_le_tauVal N).trans (hK N)

/-- **(ETτ)**：猜想 ⟺ τ 无界。由 `conjecture_iff_rho_unbounded` 与上界等价直接得。 -/
theorem conjecture_iff_tau_unbounded :
    (∀ A : Set ℕ, IsAsymptoticBasis A → ¬ IsBounded A) ↔
    ¬ (∃ K : ℕ, ∀ N : ℕ, tauVal N ≤ K) := by
  rw [conjecture_iff_rho_unbounded, rho_bounded_iff_tau_bounded]

end ErdosTuran
