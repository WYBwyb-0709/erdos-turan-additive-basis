import ErdosTuran.AdditiveBasis
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.Combinatorics.Pigeonhole

/-!
# 有限 k-子集超图 Ramsey 定理（M3 第二阶段）

按 `DIRECTION.md` 的补充路线，采用 Erdős–Rado 的初等归纳路线建立有限超图 Ramsey
（无需经由 Hales–Jewett），为 Nešetřil–Serra Theorem 4.1 提供组合输入。

本文件给出：
1. `kSubsets N k`、`IsHomogeneous`、`FiniteRamsey` 的精确有限形式化；
2. k=1 情形 `finiteRamsey_one` 的完整真证（鸽巢原理）；
3. k=2 情形 `finiteRamsey_two` 的完整真证（聚焦序列归纳 + 鸽巢），
   其中 `focused_exists` 是 Erdős–Rado 归纳模板的核心引理。

与 `HilbertCube.lean` 的 `hilbertCube_unbounded` 对接后，即可得到
2-bounded 基的 ET 性质（Theorem 4.1 + Corollary 4.2）的形式化链条。
零 sorry、零自定义 axiom。
-/

namespace ErdosTuran

/-- `Fin N` 的所有 k 元子集。 -/
def kSubsets (N k : ℕ) : Finset (Finset (Fin N)) :=
  (Finset.univ.powerset : Finset (Finset (Fin N))).filter (fun U => U.card = k)

lemma mem_kSubsets {N k : ℕ} {U : Finset (Fin N)} :
    U ∈ kSubsets N k ↔ U.card = k := by
  simp [kSubsets]

/-- `Z` 对 k-子集着色 `C` 齐次：Z 的所有 k 元子集同色。 -/
def IsHomogeneous (N k c : ℕ) (C : Finset (Fin N) → Fin c) (Z : Finset (Fin N)) : Prop :=
  ∀ U ∈ kSubsets N k, U ⊆ Z → ∀ V ∈ kSubsets N k, V ⊆ Z → C U = C V

/-- 有限 k-子集超图 Ramsey 性质：存在 N，使任意 c-着色有 card=n 的齐次集。 -/
def FiniteRamsey (k c n : ℕ) : Prop :=
  ∃ N : ℕ, ∀ C : Finset (Fin N) → Fin c,
    ∃ Z : Finset (Fin N), Z.card = n ∧ IsHomogeneous N k c C Z

/-! #### k = 1：鸽巢原理 -/

lemma finiteRamsey_one (c n : ℕ) : FiniteRamsey 1 c n := by
  refine ⟨c * n + 1, ?_⟩
  intro C
  let f : Fin (c * n + 1) → Fin c := fun i => C ({i} : Finset (Fin (c * n + 1)))
  have hmul : Fintype.card (Fin c) * n < Fintype.card (Fin (c * n + 1)) := by
    simp
  obtain ⟨col, hcol⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f hmul
  let fiber : Finset (Fin (c * n + 1)) := Finset.univ.filter (fun i => f i = col)
  have hfiber : n ≤ fiber.card := by
    dsimp [fiber]
    simpa [f] using (Nat.le_of_lt hcol)
  obtain ⟨Z, hZsub, hZcard⟩ := Finset.exists_subset_card_eq hfiber
  refine ⟨Z, hZcard, ?_⟩
  intro U hU hUZ V hV hVZ
  have hU1 : U.card = 1 := (mem_kSubsets.mp hU)
  have hV1 : V.card = 1 := (mem_kSubsets.mp hV)
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hU1
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hV1
  have hi : i ∈ fiber := hZsub (hUZ (by simp))
  have hj : j ∈ fiber := hZsub (hVZ (by simp))
  dsimp [fiber, f] at hi hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  rw [hi, hj]

/-! #### 平凡情形 -/

lemma finiteRamsey_zero (k c : ℕ) : FiniteRamsey k c 0 := by
  refine ⟨0, ?_⟩
  intro C
  refine ⟨∅, by simp, ?_⟩
  intro U hU hUZ V hV hVZ
  have hUE : U = ∅ := by
    by_contra hne
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    simpa using hUZ hx
  have hVE : V = ∅ := by
    by_contra hne
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    simpa using hVZ hx
  rw [hUE, hVE]

lemma finiteRamsey_k_zero (c n : ℕ) : FiniteRamsey 0 c n := by
  refine ⟨n, ?_⟩
  intro C
  refine ⟨Finset.univ, by simp, ?_⟩
  intro U hU hUZ V hV hVZ
  have hU0 : U.card = 0 := mem_kSubsets.mp hU
  have hV0 : V.card = 0 := mem_kSubsets.mp hV
  have hUE : U = ∅ := Finset.card_eq_zero.mp hU0
  have hVE : V = ∅ := Finset.card_eq_zero.mp hV0
  rw [hUE, hVE]

/-! #### k = 2：图 Ramsey 的聚焦序列归纳 -/

/-- 聚焦序列：`a` 严格递增，且从 `a i` 出发到所有后续 `a j` 的边色恒为 `φ i`。 -/
def IsFocused (N c m : ℕ) (C : Finset (Fin N) → Fin c)
    (a : Fin m → Fin N) (φ : Fin m → Fin c) : Prop :=
  StrictMono a ∧
  ∀ i j : Fin m, (i : ℕ) < (j : ℕ) → C ({a i, a j} : Finset (Fin N)) = φ i

/-- 对任意 c, m 存在 N，使任意 c-着色含长度为 m 的聚焦序列。 -/
lemma focused_exists (c m : ℕ) :
    ∃ N : ℕ, ∀ C : Finset (Fin N) → Fin c,
      ∃ a : Fin m → Fin N, ∃ φ : Fin m → Fin c, IsFocused N c m C a φ := by
  induction m with
  | zero =>
      refine ⟨1, ?_⟩
      intro C
      refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_, ?_⟩
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
  | succ m ih =>
      obtain ⟨Nm, hNm⟩ := ih
      let N := c * Nm + 1
      refine ⟨N, ?_⟩
      intro C
      let v0 : Fin N := ⟨0, by dsimp [N]; omega⟩
      let others : Finset (Fin N) := Finset.univ.erase v0
      have hothers : others.card = c * Nm := by
        dsimp [others, N]
        simp
      by_cases hc : c = 0
      · subst c
        exact (C ∅).elim0
      · let edgeColor : Fin N → Fin c := fun w => C ({v0, w} : Finset (Fin N))
        have hfmap : ∀ a ∈ others, edgeColor a ∈ (Finset.univ : Finset (Fin c)) := by
          simp
        have htne : (Finset.univ : Finset (Fin c)).Nonempty := ⟨⟨0, by omega⟩, by simp⟩
        have hn : (Finset.univ : Finset (Fin c)).card * Nm ≤ others.card := by
          simp [hothers]
        obtain ⟨col, _, hcol⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
          (s := others) (t := (Finset.univ : Finset (Fin c))) (f := edgeColor) hfmap htne hn
        let W0 : Finset (Fin N) := others.filter (fun w => edgeColor w = col)
        have hW0 : Nm ≤ W0.card := by simpa [W0] using hcol
        obtain ⟨W, hWsub, hWcard⟩ := Finset.exists_subset_card_eq hW0
        let emb : Fin Nm ↪o Fin N := W.orderEmbOfFin hWcard
        let C' : Finset (Fin Nm) → Fin c := fun U => C (U.map emb.toEmbedding)
        obtain ⟨a', φ', ha'mono, ha'col⟩ := hNm C'
        let a : Fin (m + 1) → Fin N := fun i => Fin.cases v0 (fun i' => emb (a' i')) i
        let φ : Fin (m + 1) → Fin c := fun i => Fin.cases col (fun i' => φ' i') i
        refine ⟨a, φ, ?_, ?_⟩
        · intro i
          refine Fin.cases ?_ (fun i' => ?_) i
          · intro j hij
            cases j using Fin.cases with
            | zero => simp at hij
            | succ j' =>
                dsimp [a]
                have hmem : emb (a' j') ∈ W := Finset.orderEmbOfFin_mem W hWcard (a' j')
                have hW0mem : emb (a' j') ∈ W0 := hWsub hmem
                have hne : emb (a' j') ≠ v0 := by
                  intro heq
                  have hv0W0 : v0 ∈ W0 := by simpa [heq] using hW0mem
                  have hv0others : v0 ∈ others := (Finset.mem_filter.mp hv0W0).1
                  simp [others] at hv0others
                exact Nat.pos_of_ne_zero (by
                  intro hz
                  apply hne
                  apply Fin.ext
                  simpa [v0] using hz)
          · intro j hij
            cases j using Fin.cases with
            | zero => simp at hij
            | succ j' =>
                dsimp [a]
                have hij' : (i' : ℕ) < (j' : ℕ) := Nat.succ_lt_succ_iff.mp hij
                exact emb.strictMono (ha'mono hij')
        · intro i
          refine Fin.cases ?_ (fun i' => ?_) i
          · intro j hij
            cases j using Fin.cases with
            | zero => simp at hij
            | succ j' =>
                dsimp [a, φ]
                have hmem : emb (a' j') ∈ W := Finset.orderEmbOfFin_mem W hWcard (a' j')
                have hW0mem : emb (a' j') ∈ W0 := hWsub hmem
                have hcolj : edgeColor (emb (a' j')) = col := (Finset.mem_filter.mp hW0mem).2
                simpa [edgeColor] using hcolj
          · intro j hij
            cases j using Fin.cases with
            | zero => simp at hij
            | succ j' =>
                dsimp [a, φ]
                have hij' : (i' : ℕ) < (j' : ℕ) := Nat.succ_lt_succ_iff.mp hij
                have h := ha'col i' j' hij'
                dsimp [C'] at h
                have hmap : ({emb (a' i'), emb (a' j')} : Finset (Fin N)) =
                    ({a' i', a' j'} : Finset (Fin Nm)).map emb.toEmbedding := by
                  simp
                rw [hmap]
                exact h

/-- 聚焦序列 + 同色索引集 ⇒ Z = a '' I 的所有 2-子集同色。 -/
lemma pair_color_eq_col {N c m : ℕ} (C : Finset (Fin N) → Fin c)
    (a : Fin m → Fin N) (φ : Fin m → Fin c)
    (hφ : ∀ i j : Fin m, (i : ℕ) < (j : ℕ) → C ({a i, a j} : Finset (Fin N)) = φ i)
    (I : Finset (Fin m)) (col : Fin c) (hI : ∀ i ∈ I, φ i = col)
    {U : Finset (Fin N)} (hUcard : U.card = 2) (hUZ : U ⊆ I.image a) :
    C U = col := by
  obtain ⟨x, y, hxy, hUeq⟩ := Finset.card_eq_two.mp hUcard
  subst U
  have hximg : x ∈ I.image a := hUZ (by simp)
  have hyimg : y ∈ I.image a := hUZ (by simp)
  simp only [Finset.mem_image] at hximg hyimg
  obtain ⟨i, hiI, hix⟩ := hximg
  obtain ⟨j, hjI, hjy⟩ := hyimg
  subst x
  subst y
  have hij : i ≠ j := by
    intro h
    apply hxy
    simp [h]
  rcases lt_or_gt_of_ne hij with hijlt | hjilt
  · rw [hφ i j (by exact_mod_cast hijlt), hI i hiI]
  · rw [Finset.pair_comm, hφ j i (by exact_mod_cast hjilt), hI j hjI]

/-- **图 Ramsey 定理（k=2 完整真证）**：任意 c-着色完全图的边，存在 n 个顶点的齐次集。 -/
lemma finiteRamsey_two (c n : ℕ) : FiniteRamsey 2 c n := by
  let m := c * (n - 1) + 1
  obtain ⟨N, hN⟩ := focused_exists c m
  refine ⟨N, ?_⟩
  intro C
  obtain ⟨a, φ, hamono, hφ⟩ := hN C
  by_cases hc : c = 0
  · subst c
    exact (φ ⟨0, by dsimp [m]; omega⟩).elim0
  · haveI : Nonempty (Fin c) := ⟨⟨0, by omega⟩⟩
    have hfmap : ∀ i ∈ (Finset.univ : Finset (Fin m)), φ i ∈ (Finset.univ : Finset (Fin c)) := by
      simp
    have hmul : (Finset.univ : Finset (Fin c)).card * (n - 1) <
        (Finset.univ : Finset (Fin m)).card := by
      dsimp [m]
      simp
    obtain ⟨col, _, hcol⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := (Finset.univ : Finset (Fin m))) (t := (Finset.univ : Finset (Fin c)))
      (f := φ) hfmap hmul
    let I : Finset (Fin m) := Finset.univ.filter (fun i => φ i = col)
    have hIcard : n ≤ I.card := by
      have hcol' : n - 1 < I.card := by simpa [I] using hcol
      omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hIcard
    refine ⟨S.image a, ?_, ?_⟩
    · rw [Finset.card_image_of_injective]
      · exact hScard
      · exact hamono.injective
    · intro U hU hUZ V hV hVZ
      have hI : ∀ i ∈ S, φ i = col := by
        intro i hi
        have hiI : i ∈ I := hSsub hi
        exact (Finset.mem_filter.mp hiI).2
      have hU' := pair_color_eq_col C a φ hφ S col hI (mem_kSubsets.mp hU) hUZ
      have hV' := pair_color_eq_col C a φ hφ S col hI (mem_kSubsets.mp hV) hVZ
      rw [hU', hV']

end ErdosTuran
