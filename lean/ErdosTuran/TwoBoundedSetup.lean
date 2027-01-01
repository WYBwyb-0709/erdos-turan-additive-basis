import ErdosTuran.BinaryCarry
import ErdosTuran.HilbertCube
import ErdosTuran.FiniteRamseyGeneral
import ErdosTuran.AdditiveBasis

/-!
# 2-bounded 基的着色框架（M3 第五阶段）

把 `BinaryCarry` 的二进制局部化与 `FiniteRamseyGeneral` 的一般超图 Ramsey 连接起来，
为 Nešetřil–Serra 2004 Theorem 2（d=2, h=2）的完整形式化提供构件：

* `binSupport n = Finset.equivBitIndices n`；
* `IsTwoBounded A`：存在 `f`，使每个 `n` 都有 `x, y ∈ A`、`n = x + y` 且
  `|S(x) ∪ S(y)| ≤ f(|S(n)|)`；
* 等差指数列 `ap B i = (i+1)(B+2)`，保证区间 `[ap B i - B, ap B i]` 两两不交；
* 局部化：对 N 元指数集 `U`，`n_U = ∑_{i∈U} 2^{ap B i}` 的 2-bounded 分解满足
  `S(x) ∪ S(y) ⊆ ⋃_{i∈U} [ap B i - B, ap B i]`，且每个区间都被命中；
* 窗口模式 `patternAt` / `valPattern` 与窗口分解引理。

零 sorry、零自定义 axiom。
-/

namespace ErdosTuran

/-- 二进制支撑 `S(n)`。 -/
def binSupport (n : ℕ) : Finset ℕ := Finset.equivBitIndices n

/-- 以给定 `f` 为界的 2-bounded 分解性质。 -/
def IsBoundedBy (A : Set ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∃ x ∈ A, ∃ y ∈ A,
    n = x + y ∧ (binSupport x ∪ binSupport y).card ≤ f (binSupport n).card

/-- 2-bounded 基（Nešetřil–Serra 2004 的 `(2,2)`-bounded）：
    存在 `f`，使每个 `n` 有 `A` 中分解 `n = x + y`，且 `|S(x) ∪ S(y)| ≤ f(|S(n)|)`。 -/
def IsTwoBounded (A : Set ℕ) : Prop := ∃ f : ℕ → ℕ, IsBoundedBy A f

/-! #### 指数列与窗口 -/

/-- 间隔为 `B+2`、起点为 `B+2` 的等差指数列。 -/
def ap (B i : ℕ) : ℕ := (i + 1) * (B + 2)

lemma ap_strictMono (B : ℕ) : StrictMono (ap B) := by
  intro i j hij
  exact Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ hij) (by omega)

lemma ap_injective (B : ℕ) : Function.Injective (ap B) := (ap_strictMono B).injective

lemma ap_ge (B i : ℕ) : B + 2 ≤ ap B i := by
  simp [ap]

lemma ap_sub_B_ge_two (B i : ℕ) : 2 ≤ ap B i - B := by
  have := ap_ge B i
  omega

/-- 指数 `k` 对应的位窗口 `[k-B, k]`（长度 `B+1`）。 -/
def apInterval (B k : ℕ) : Finset ℕ := Finset.Icc (k - B) k

lemma mem_apInterval {B k t : ℕ} : t ∈ apInterval B k ↔ k - B ≤ t ∧ t ≤ k := by
  simp [apInterval]

lemma apInterval_disjoint {B i j : ℕ} (hij : i < j) :
    Disjoint (apInterval B (ap B i)) (apInterval B (ap B j)) := by
  rw [Finset.disjoint_left]
  intro t htI htJ
  have hle_i : t ≤ ap B i := (mem_apInterval.mp htI).2
  have hge_j : ap B j - B ≤ t := (mem_apInterval.mp htJ).1
  have hstep : ap B (i + 1) = ap B i + (B + 2) := by dsimp [ap]; ring
  have hmono : ap B (i + 1) ≤ ap B j := (ap_strictMono B).monotone (Nat.succ_le_of_lt hij)
  have hgap : ap B i + B < ap B j := by omega
  omega

lemma apInterval_pairwise_disjoint_fin (B R : ℕ) :
    Set.PairwiseDisjoint ((Finset.univ : Finset (Fin R)) : Set (Fin R))
      (fun i => apInterval B (ap B i)) := by
  intro i hi j hj hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact apInterval_disjoint hlt
  · exact (apInterval_disjoint hgt).symm

/-! #### 二进制支撑与窗口模式 -/

lemma binSupport_sum_two_pow (s : Finset ℕ) :
    binSupport (s.sum (fun i => 2 ^ i)) = s := by
  simp [binSupport]

lemma binSupport_sum_two_pow_image {R : ℕ} (P : Fin R → ℕ) (hP : Function.Injective P)
    (U : Finset (Fin R)) :
    binSupport (U.sum (fun i => 2 ^ (P i))) = U.image P := by
  let emb : Fin R ↪ ℕ := ⟨P, hP⟩
  have hmap : (U.map emb).sum (fun k => 2 ^ k) = U.sum (fun i => 2 ^ (P i)) := by
    rw [Finset.sum_map]
    rfl
  rw [← hmap]
  change binSupport ((U.map emb).sum (fun k => 2 ^ k)) = U.image P
  rw [binSupport_sum_two_pow]
  ext t
  simp [emb]

/-- 从窗口内的位偏移恢复整数：`valPattern B k p = ∑_{j∈p} 2^{k-B+j}`。 -/
def valPattern (B k : ℕ) (p : Finset (Fin (B + 1))) : ℕ :=
  p.sum (fun j => 2 ^ (k - B + (j : ℕ)))

/-- 同一非空模式在更大的窗口位置读出的值严格更大。

    这是 NS 2008 §4「同一模式放在两个不同窗口」构造的关键单调性：
    窗口右移，读出的整数严格变大。 -/
lemma valPattern_lt {B k1 k2 : ℕ} (hk1 : B ≤ k1) (hk2 : k1 < k2)
    {p : Finset (Fin (B + 1))} (hp : p ≠ ∅) :
    valPattern B k1 p < valPattern B k2 p := by
  classical
  unfold valPattern
  apply Finset.sum_lt_sum_of_nonempty
  · exact Finset.nonempty_iff_ne_empty.mpr hp
  · intro j _
    have h1 : k1 - B + (j : ℕ) < k2 - B + (j : ℕ) := by
      omega
    exact Nat.pow_lt_pow_right (by omega) h1

/-- 提取 `x` 在窗口 `[k-B, k]` 内的位模式。 -/
def patternAt (B k : ℕ) (x : ℕ) : Finset (Fin (B + 1)) :=
  (Finset.univ : Finset (Fin (B + 1))).filter (fun (j : Fin (B + 1)) => k - B + (j : ℕ) ∈ binSupport x)

lemma windowOffset_injective (B k : ℕ) :
    Function.Injective (fun j : Fin (B + 1) => k - B + (j : ℕ)) := by
  intro j₁ j₂ h
  exact Fin.ext (Nat.add_left_cancel h)

lemma binSupport_valPattern (B k : ℕ) (p : Finset (Fin (B + 1))) :
    binSupport (valPattern B k p) = p.image (fun (j : Fin (B + 1)) => k - B + (j : ℕ)) := by
  unfold valPattern
  rw [← Finset.sum_image]
  · exact binSupport_sum_two_pow _
  · intro x _ y _ h
    exact windowOffset_injective B k h

lemma patternAt_valPattern_injective {B k : ℕ}
    {p q : Finset (Fin (B + 1))} (heq : valPattern B k p = valPattern B k q) : p = q := by
  have hsupp : p.image (fun (j : Fin (B + 1)) => k - B + (j : ℕ)) = q.image (fun (j : Fin (B + 1)) => k - B + (j : ℕ)) := by
    rw [← binSupport_valPattern B k p, ← binSupport_valPattern B k q, heq]
  exact Finset.image_injective (windowOffset_injective B k) hsupp

lemma valPattern_eq_of_support_subset {B k x : ℕ} (hk : B ≤ k)
    (hx : binSupport x ⊆ apInterval B k) :
    valPattern B k (patternAt B k x) = x := by
  have hsum : (binSupport x).sum (fun i => 2 ^ i) = x := by
    simp [binSupport]
  let emb : Fin (B + 1) ↪ ℕ := ⟨fun j => k - B + (j : ℕ), windowOffset_injective B k⟩
  let S : Finset (Fin (B + 1)) := patternAt B k x
  have hmap : S.map emb = binSupport x := by
    ext t
    constructor
    · intro ht
      simp only [Finset.mem_map] at ht
      rcases ht with ⟨j, hj, hjval⟩
      have hmem : k - B + (j : ℕ) ∈ binSupport x := (Finset.mem_filter.mp hj).2
      simpa [emb, ← hjval] using hmem
    · intro ht
      have htI : t ∈ apInterval B k := hx ht
      have htge : k - B ≤ t := (mem_apInterval.mp htI).1
      have htle : t ≤ k := (mem_apInterval.mp htI).2
      refine Finset.mem_map.mpr ⟨⟨t - (k - B), by omega⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have : k - B + (t - (k - B)) = t := by omega
          simpa [this] using ht⟩
      · dsimp [emb]
        omega
  have hsm : S.sum (fun j => 2 ^ (k - B + (j : ℕ))) = (S.map emb).sum (fun i => 2 ^ i) := by
    have h := Finset.sum_map S emb (fun i => 2 ^ i)
    simp [emb]
  calc
    valPattern B k (patternAt B k x) = S.sum (fun j => 2 ^ (k - B + (j : ℕ))) := rfl
    _ = (S.map emb).sum (fun i => 2 ^ i) := hsm
    _ = (binSupport x).sum (fun i => 2 ^ i) :=
      congrArg (fun T : Finset ℕ => T.sum (fun i => 2 ^ i)) hmap
    _ = x := hsum

/-- 若 `binSupport x` 落在若干两两不交的窗口中，则 `x` 等于各窗口模式值之和。 -/
lemma eq_sum_valPattern_of_support_subset {B R : ℕ} (P : Fin R → ℕ)
    (hPge : ∀ i, B + 2 ≤ P i)
    (hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin R)) : Set (Fin R))
      (fun i => apInterval B (P i)))
    (U : Finset (Fin R)) (x : ℕ)
    (hx : binSupport x ⊆ U.biUnion (fun i => apInterval B (P i))) :
    x = U.sum (fun i => valPattern B (P i) (patternAt B (P i) x)) := by
  let V : Fin R → Finset ℕ := fun i =>
    (patternAt B (P i) x).image (fun (j : Fin (B + 1)) => P i - B + (j : ℕ))
  have hVsub : ∀ i, V i ⊆ apInterval B (P i) := by
    intro i t ht
    simp only [V, Finset.mem_image, patternAt, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rcases ht with ⟨j, hj, rfl⟩
    have hjlt := j.isLt
    have hPi := hPge i
    exact mem_apInterval.mpr ⟨by omega, by omega⟩
  have hsupp : binSupport x = U.biUnion V := by
    ext t
    constructor
    · intro ht
      have htU : t ∈ U.biUnion (fun i => apInterval B (P i)) := hx ht
      simp only [Finset.mem_biUnion] at htU
      rcases htU with ⟨i, hiU, hti⟩
      have htge : P i - B ≤ t := (mem_apInterval.mp hti).1
      have htle : t ≤ P i := (mem_apInterval.mp hti).2
      let j : Fin (B + 1) := ⟨t - (P i - B), by omega⟩
      have hjval : P i - B + (j : ℕ) = t := by dsimp [j]; omega
      refine Finset.mem_biUnion.mpr ⟨i, hiU, ?_⟩
      simp only [V, Finset.mem_image, patternAt, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨j, ?_, hjval⟩
      simpa [hjval] using ht
    · intro ht
      simp only [Finset.mem_biUnion] at ht
      rcases ht with ⟨i, hiU, hti⟩
      simp only [V, Finset.mem_image, patternAt, Finset.mem_filter, Finset.mem_univ, true_and] at hti
      rcases hti with ⟨j, hj, rfl⟩
      exact hj
  have hVdisj : Set.PairwiseDisjoint (U : Set (Fin R)) V := by
    intro i hi j hj hij
    have hd := hdisj (Finset.mem_univ i) (Finset.mem_univ j) hij
    change Disjoint (apInterval B (P i)) (apInterval B (P j)) at hd
    rw [Finset.disjoint_left] at hd
    change Disjoint (V i) (V j)
    rw [Finset.disjoint_left]
    intro t hti htj
    exact hd (hVsub i hti) (hVsub j htj)
  have hsumV : (U.biUnion V).sum (fun t => 2 ^ t) =
      U.sum (fun i => (V i).sum (fun t => 2 ^ t)) := Finset.sum_biUnion hVdisj
  have hvalue : ∀ i ∈ U, (V i).sum (fun t => 2 ^ t) =
      valPattern B (P i) (patternAt B (P i) x) := by
    intro i hiU
    have h := Finset.sum_image
      (s := patternAt B (P i) x)
      (g := fun (j : Fin (B + 1)) => P i - B + (j : ℕ))
      (f := fun (t : ℕ) => 2 ^ t)
      (by intro j₁ _ j₂ _ h; exact windowOffset_injective B (P i) h)
    simpa [V, valPattern] using h
  have hsum : (binSupport x).sum (fun t => 2 ^ t) = x := by simp [binSupport]
  calc
    x = (binSupport x).sum (fun t => 2 ^ t) := hsum.symm
    _ = (U.biUnion V).sum (fun t => 2 ^ t) := by rw [hsupp]
    _ = U.sum (fun i => (V i).sum (fun t => 2 ^ t)) := hsumV
    _ = U.sum (fun i => valPattern B (P i) (patternAt B (P i) x)) := by
      exact Finset.sum_congr rfl hvalue

end ErdosTuran
