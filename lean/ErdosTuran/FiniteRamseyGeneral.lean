import ErdosTuran.FiniteRamsey
import Mathlib.Data.Finset.Sort

/-!
# 一般 k 的有限超图 Ramsey 定理（M3 第三阶段）

采用 Erdős–Rado 的初等归纳路线（无需经由 Hales–Jewett）：

1. 对固定下维数 `k`，在 `k`-维 Ramsey 假设下证明任意长度的
   **端点聚焦序列**（end-homogeneous / focused sequence）存在性 `endFocused_exists`；
2. 由长度为 `c*(n-1)+1` 的聚焦序列 + 鸽巢原理直接读出 `n` 元齐次集；
3. 对 `k` 归纳得到 `finiteRamsey_general : ∀ k c n, FiniteRamsey k c n`；
4. 顺带得到逐色目标形式 `multiRamsey_of_finiteRamsey`。

零 sorry、零自定义 axiom。
-/

namespace ErdosTuran

/-- 多元目标超图 Ramsey：对每个颜色 `col` 指定齐次集大小 `s col`。 -/
def MultiRamsey (k c : ℕ) (s : Fin c → ℕ) : Prop :=
  ∃ N : ℕ, ∀ C : Finset (Fin N) → Fin c,
    ∃ col : Fin c, ∃ Z : Finset (Fin N), Z.card = s col ∧
      ∀ U ∈ kSubsets N k, U ⊆ Z → C U = col

/-- 由 `MultiRamsey` 推出标准 `FiniteRamsey`（齐次集大小 n，颜色任意）。 -/
lemma finiteRamsey_of_multi (k c n : ℕ) (h : MultiRamsey k c (fun _ => n)) :
    FiniteRamsey k c n := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, ?_⟩
  intro C
  obtain ⟨col, Z, hZcard, hZmono⟩ := hN C
  refine ⟨Z, hZcard, ?_⟩
  intro U hU hUZ V hV hVZ
  rw [hZmono U hU hUZ, hZmono V hV hVZ]

/-! #### 基础工具 -/

lemma le_sup_of_fin {c : ℕ} (s : Fin c → ℕ) (col : Fin c) :
    s col ≤ (Finset.univ : Finset (Fin c)).sup s := by
  exact Finset.le_sup (s := (Finset.univ : Finset (Fin c))) (f := s) (Finset.mem_univ col)

lemma exists_subset_card_eq_of_le_sup {c N : ℕ} (s : Fin c → ℕ)
    (hN : (Finset.univ : Finset (Fin c)).sup s ≤ N) (col : Fin c) :
    ∃ Z : Finset (Fin N), Z.card = s col := by
  have hle : s col ≤ (Finset.univ : Finset (Fin N)).card := by
    simpa using (le_sup_of_fin s col).trans hN
  obtain ⟨Z, _, hZcard⟩ := Finset.exists_subset_card_eq hle
  exact ⟨Z, hZcard⟩

/-! #### 顺序嵌入的拉回工具 -/

/-- 对任意嵌入 `emb : Fin M ↪ Fin N` 与 `U ⊆ range emb`，存在 `U' : Finset (Fin M)`
    使 `U'.map emb = U` 且 `U'.card = U.card`。 -/
lemma pullback_embedding {M N : ℕ} (emb : Fin M ↪ Fin N) (U : Finset (Fin N))
    (hU : U ⊆ (Finset.univ : Finset (Fin M)).map emb) :
    ∃ U' : Finset (Fin M), U'.map emb = U ∧ U'.card = U.card := by
  let U' : Finset (Fin M) := Finset.univ.filter (fun i => emb i ∈ U)
  have hmap : U'.map emb = U := by
    ext x
    simp only [U', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hxU
      have hxR : x ∈ (Finset.univ : Finset (Fin M)).map emb := hU hxU
      simp only [Finset.mem_map, Finset.mem_univ, true_and] at hxR
      rcases hxR with ⟨i, rfl⟩
      exact ⟨i, hxU, rfl⟩
  refine ⟨U', hmap, ?_⟩
  have hcard := congrArg Finset.card hmap
  simpa using hcard

/-- 正整数顶点的 `Fin.succ` 嵌入的拉回。 -/
lemma pullback_succ {m : ℕ} (U : Finset (Fin (m + 1)))
    (hpos : ∀ x ∈ U, (0 : ℕ) < (x : ℕ)) :
    ∃ U' : Finset (Fin m), U'.map (⟨Fin.succ, Fin.succ_injective _⟩ : Fin m ↪ Fin (m + 1)) = U
      ∧ U'.card = U.card := by
  apply pullback_embedding (⟨Fin.succ, Fin.succ_injective _⟩ : Fin m ↪ Fin (m + 1)) U
  intro x hxU
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  refine ⟨⟨(x : ℕ) - 1, by have := hpos x hxU; omega⟩, ?_⟩
  ext
  simp
  have := hpos x hxU
  omega

/-! #### 端点聚焦序列（end-homogeneous sequence） -/

/-- 对 `(k+1)`-子集着色 `C`，序列 `a` 与颜色函数 `φ` 端点聚焦：
    `a` 严格递增，且对每个 `i` 与所有 `U ⊆ {j | i < j}` 的 `k`-元索引集 `U`，
    `C (insert (a i) (U.image a)) = φ i`（与 `U` 的具体选取无关）。 -/
def IsEndFocused (N k c m : ℕ) (C : Finset (Fin N) → Fin c)
    (a : Fin m → Fin N) (φ : Fin m → Fin c) : Prop :=
  StrictMono a ∧
  ∀ i : Fin m, ∀ U ∈ kSubsets m k, (∀ j ∈ U, (i : ℕ) < (j : ℕ)) →
    C (insert (a i) (U.image a)) = φ i

/-- 端点聚焦序列存在性：设已对下维数 `k` 成立 `∀ c n, FiniteRamsey k c n`，
    则任意 `(k+1)`-子集着色都存在任意给定长度的端点聚焦序列。 -/
lemma endFocused_exists {k : ℕ} (ihRamsey : ∀ c n, FiniteRamsey k c n)
    (c m : ℕ) :
    ∃ N : ℕ, ∀ C : Finset (Fin N) → Fin c,
      ∃ a : Fin m → Fin N, ∃ φ : Fin m → Fin c, IsEndFocused N k c m C a φ := by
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
      obtain ⟨M₀, hM₀⟩ := ih
      obtain ⟨N₁, hN₁⟩ := ihRamsey c M₀
      let N := N₁ + 1
      refine ⟨N, ?_⟩
      intro C
      by_cases hc : c = 0
      · subst c
        exact (C ∅).elim0
      · classical
        have : Nonempty (Fin c) := ⟨⟨0, by omega⟩⟩
        let v0 : Fin N := ⟨0, by dsimp [N]; omega⟩
        let succE : Fin N₁ ↪ Fin N := ⟨Fin.succ, Fin.succ_injective _⟩
        let starColor : Finset (Fin N₁) → Fin c := fun U => C (insert v0 (U.map succE))
        obtain ⟨W₁, hW₁card, hW₁hom⟩ := hN₁ starColor
        let emb₁ : Fin M₀ ↪o Fin N₁ := W₁.orderEmbOfFin hW₁card
        let W : Finset (Fin N) := W₁.map succE
        have hWcard : W.card = M₀ := by simpa [W] using hW₁card
        let emb : Fin M₀ ↪o Fin N := W.orderEmbOfFin hWcard
        let f : Fin M₀ → Fin N := fun t => succE (emb₁ t)
        have hfmem : ∀ t : Fin M₀, f t ∈ W := by
          intro t
          simp only [W, f, Finset.mem_map]
          exact ⟨emb₁ t, Finset.orderEmbOfFin_mem W₁ hW₁card t, rfl⟩
        have hfmono : StrictMono f := by
          intro i j hij
          dsimp [f, succE]
          simpa using emb₁.strictMono hij
        have hemb_eq : f = emb := Finset.orderEmbOfFin_unique hWcard hfmem hfmono
        let C' : Finset (Fin M₀) → Fin c := fun U => C (U.map emb.toEmbedding)
        obtain ⟨a', φ', ha'mono, ha'focus⟩ := hM₀ C'
        let col₀ : Fin c :=
          if h : ∃ V ∈ kSubsets N₁ k, V ⊆ W₁ then starColor (Classical.choose h) else starColor ∅
        have hstar_ref : ∀ V ∈ kSubsets N₁ k, V ⊆ W₁ → starColor V = col₀ := by
          intro V hV hVW
          by_cases h : ∃ V₀ ∈ kSubsets N₁ k, V₀ ⊆ W₁
          · have hspec := Classical.choose_spec h
            have hcol : col₀ = starColor (Classical.choose h) := by simp [col₀, h]
            rw [hcol]
            exact hW₁hom V hV hVW (Classical.choose h) hspec.1 hspec.2
          · exact False.elim (h ⟨V, hV, hVW⟩)
        let a : Fin (m + 1) → Fin N := fun i => Fin.cases v0 (fun i' => emb (a' i')) i
        let φ : Fin (m + 1) → Fin c := fun i => Fin.cases col₀ (fun i' => φ' i') i
        refine ⟨a, φ, ?_, ?_⟩
        · intro i
          refine Fin.cases ?_ (fun i' => ?_) i
          · intro j hij
            cases j using Fin.cases with
            | zero => simp at hij
            | succ j' =>
                dsimp [a, v0]
                have hval : (emb (a' j')).val = (emb₁ (a' j')).val + 1 := by
                  have := congrArg Fin.val (congrFun hemb_eq (a' j'))
                  simpa [f, succE] using this.symm
                show (0 : ℕ) < (emb (a' j')).val
                rw [hval]
                exact Nat.succ_pos _
          · intro j hij
            cases j using Fin.cases with
            | zero => simp at hij
            | succ j' =>
                dsimp [a]
                have hij' : (i' : ℕ) < (j' : ℕ) := Nat.succ_lt_succ_iff.mp hij
                exact emb.strictMono (ha'mono hij')
        · intro i
          refine Fin.cases ?_ (fun i' => ?_) i
          · intro U hUk hUgt
            dsimp [a, φ]
            have hpos : ∀ x ∈ U, (0 : ℕ) < (x : ℕ) := by
              intro x hxU
              have := hUgt x hxU
              omega
            obtain ⟨U', hU'map, hU'card⟩ := pullback_succ U hpos
            have hU'k : U'.card = k := by
              rw [hU'card, mem_kSubsets.mp hUk]
            let V₁ : Finset (Fin N₁) := U'.image (fun j => emb₁ (a' j))
            have hV₁k : V₁.card = k := by
              rw [Finset.card_image_of_injective]
              · exact hU'k
              · exact emb₁.strictMono.injective.comp ha'mono.injective
            have hV₁sub : V₁ ⊆ W₁ := by
              intro x hx
              simp only [V₁, Finset.mem_image] at hx
              rcases hx with ⟨j, hj, rfl⟩
              exact Finset.orderEmbOfFin_mem W₁ hW₁card (a' j)
            have hstar : starColor V₁ = col₀ :=
              hstar_ref V₁ (mem_kSubsets.mpr hV₁k) hV₁sub
            have hUimage : U.image a = U'.image (fun j => emb (a' j)) := by
              ext x
              simp only [Finset.mem_image]
              constructor
              · rintro ⟨j, hjU, rfl⟩
                let j' : Fin m := ⟨(j : ℕ) - 1, by have := hpos j hjU; omega⟩
                have hjsucc : Fin.succ j' = j := by
                  ext
                  dsimp [j']
                  have := hpos j hjU
                  omega
                have hsuccmem : Fin.succ j' ∈ U := by simpa [hjsucc] using hjU
                have hmem_map : Fin.succ j' ∈ U'.map
                    (⟨Fin.succ, Fin.succ_injective _⟩ : Fin m ↪ Fin (m + 1)) := by
                  rw [hU'map]
                  exact hsuccmem
                have hjU' : j' ∈ U' := by simpa using hmem_map
                refine ⟨j', hjU', ?_⟩
                change emb (a' j') = Fin.cases v0 (fun i' => emb (a' i')) j
                rw [← hjsucc]
                simp
              · rintro ⟨j', hjU', rfl⟩
                refine ⟨Fin.succ j', ?_, ?_⟩
                · rw [← hU'map]
                  simp [hjU']
                · simp [a]
            have himage : U'.image (fun j => emb (a' j)) = V₁.map succE := by
              ext x
              simp only [Finset.mem_image, V₁, Finset.mem_map]
              constructor
              · rintro ⟨j, hjU', rfl⟩
                refine ⟨emb₁ (a' j), ⟨j, hjU', rfl⟩, ?_⟩
                have := congrFun hemb_eq (a' j)
                simpa [f] using this
              · rintro ⟨y, ⟨j, hjU', rfl⟩, rfl⟩
                refine ⟨j, hjU', ?_⟩
                have := congrFun hemb_eq (a' j)
                simpa [f] using this.symm
            have hinsert : insert v0 (U.image a) = insert v0 (V₁.map succE) := by
              rw [hUimage, himage]
            rw [hinsert]
            simpa [starColor] using hstar
          · intro U hUk hUgt
            dsimp [a, φ]
            have hpos : ∀ x ∈ U, (0 : ℕ) < (x : ℕ) := by
              intro x hxU
              have := hUgt x hxU
              omega
            obtain ⟨U', hU'map, hU'card⟩ := pullback_succ U hpos
            have hU'k : U'.card = k := by
              rw [hU'card, mem_kSubsets.mp hUk]
            have hU'gt : ∀ j ∈ U', (i' : ℕ) < (j : ℕ) := by
              intro j hjU'
              have hsuccmem : Fin.succ j ∈ U := by
                rw [← hU'map]
                simp [hjU']
              have := hUgt (Fin.succ j) hsuccmem
              exact Nat.succ_lt_succ_iff.mp this
            have hC' := ha'focus i' U' (mem_kSubsets.mpr hU'k) hU'gt
            dsimp [C'] at hC'
            have hUimage : U.image a = (U'.image a').map emb.toEmbedding := by
              ext x
              simp only [Finset.mem_image, Finset.mem_map]
              constructor
              · rintro ⟨j, hjU, rfl⟩
                let j' : Fin m := ⟨(j : ℕ) - 1, by have := hpos j hjU; omega⟩
                have hjsucc : Fin.succ j' = j := by
                  ext
                  dsimp [j']
                  have := hpos j hjU
                  omega
                have hsuccmem : Fin.succ j' ∈ U := by simpa [hjsucc] using hjU
                have hmem_map : Fin.succ j' ∈ U'.map
                    (⟨Fin.succ, Fin.succ_injective _⟩ : Fin m ↪ Fin (m + 1)) := by
                  rw [hU'map]
                  exact hsuccmem
                have hjU' : j' ∈ U' := by simpa using hmem_map
                refine ⟨a' j', ⟨j', hjU', rfl⟩, ?_⟩
                change emb (a' j') = Fin.cases v0 (fun i' => emb (a' i')) j
                rw [← hjsucc]
                simp
              · rintro ⟨y, ⟨j', hjU', rfl⟩, rfl⟩
                refine ⟨Fin.succ j', ?_, ?_⟩
                · rw [← hU'map]
                  simp [hjU']
                · simp [a]
            have hmap_eq : (insert (a' i') (U'.image a')).map emb.toEmbedding =
                insert (emb (a' i')) (U.image a) := by
              rw [Finset.map_insert, hUimage]
              rfl
            rw [← hmap_eq]
            exact hC'

/-! #### 一般 k 的有限超图 Ramsey 定理 -/

/-- **有限 k-子集超图 Ramsey 定理（Erdős–Rado）**：对任意 `k c n`，
    存在 `N` 使任意 c-着色 `[N]^k` 都有 `n` 元齐次集。零 sorry。 -/
theorem finiteRamsey_general (k c n : ℕ) : FiniteRamsey k c n := by
  induction k generalizing c n with
  | zero => exact finiteRamsey_k_zero c n
  | succ k ih =>
      by_cases hc : c = 0
      · subst c
        refine ⟨1, ?_⟩
        intro C
        exact (C ∅).elim0
      · classical
        have : Nonempty (Fin c) := ⟨⟨0, by omega⟩⟩
        let m := c * (n - 1) + 1
        obtain ⟨N, hN⟩ := endFocused_exists (k := k) ih c m
        refine ⟨N, ?_⟩
        intro C
        obtain ⟨a, φ, hmono, hfocused⟩ := hN C
        have hfmap : ∀ i ∈ (Finset.univ : Finset (Fin m)), φ i ∈ (Finset.univ : Finset (Fin c)) := by
          simp
        have hmul : (Finset.univ : Finset (Fin c)).card * (n - 1) <
            (Finset.univ : Finset (Fin m)).card := by
          dsimp [m]
          simp
        obtain ⟨col, _, hcol⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
          (s := (Finset.univ : Finset (Fin m))) (t := (Finset.univ : Finset (Fin c)))
          (f := φ) hfmap hmul
        let I₀ : Finset (Fin m) := Finset.univ.filter (fun i => φ i = col)
        have hI₀ : n ≤ I₀.card := by
          have : n - 1 < I₀.card := by simpa [I₀] using hcol
          omega
        obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hI₀
        let emb : Fin n ↪o Fin m := I.orderEmbOfFin hIcard
        let g : Fin n → Fin N := fun t => a (emb t)
        have hgmono : StrictMono g := hmono.comp emb.strictMono
        let gEmb : Fin n ↪ Fin N := ⟨g, hgmono.injective⟩
        let Z : Finset (Fin N) := (Finset.univ : Finset (Fin n)).image g
        have hZcard : Z.card = n := by
          rw [Finset.card_image_of_injective]
          · simp
          · exact hgmono.injective
        refine ⟨Z, hZcard, ?_⟩
        intro U hU hUZ V hV hVZ
        have hUsub : U ⊆ (Finset.univ : Finset (Fin n)).map gEmb := by
          intro x hx
          simp only [Finset.mem_map, Finset.mem_univ, true_and, gEmb, g]
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (hUZ hx)
          exact ⟨t, rfl⟩
        have hVsub : V ⊆ (Finset.univ : Finset (Fin n)).map gEmb := by
          intro x hx
          simp only [Finset.mem_map, Finset.mem_univ, true_and, gEmb, g]
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (hVZ hx)
          exact ⟨t, rfl⟩
        obtain ⟨J, hJmap, hJcard⟩ := pullback_embedding gEmb U hUsub
        obtain ⟨J', hJ'map, hJ'card⟩ := pullback_embedding gEmb V hVsub
        have hJk : J.card = k + 1 := by
          rw [hJcard, mem_kSubsets.mp hU]
        have hJ'k : J'.card = k + 1 := by
          rw [hJ'card, mem_kSubsets.mp hV]
        have hJne : J.Nonempty := by
          rw [← Finset.card_pos, hJk]
          omega
        have hJ'ne : J'.Nonempty := by
          rw [← Finset.card_pos, hJ'k]
          omega
        have hsplit : ∀ (T : Finset (Fin n)) (hTcard : T.card = k + 1),
            C (T.image g) = col := by
          intro T hTcard
          let t₀ : Fin n := T.min' (by rw [← Finset.card_pos, hTcard]; omega)
          have ht₀T : t₀ ∈ T := Finset.min'_mem T _
          let W : Finset (Fin m) := (T.erase t₀).image emb
          have hWcard : W.card = k := by
            rw [Finset.card_image_of_injective]
            · rw [Finset.card_erase_of_mem ht₀T, hTcard]
              omega
            · exact emb.strictMono.injective
          have hWgt : ∀ j ∈ W, (emb t₀ : ℕ) < (j : ℕ) := by
            intro j hj
            simp only [W, Finset.mem_image] at hj
            rcases hj with ⟨t, ht, rfl⟩
            have htT : t ∈ T := (Finset.mem_erase.mp ht).2
            have hne : t₀ ≠ t := by
              intro heq
              subst t
              exact (Finset.mem_erase.mp ht).1 rfl
            have hle : (t₀ : ℕ) ≤ (t : ℕ) := Finset.min'_le T t htT
            exact emb.strictMono (lt_of_le_of_ne hle hne)
          have hTimage : T.image g = insert (a (emb t₀)) (W.image a) := by
            ext x
            simp only [W, Finset.mem_image, Finset.mem_insert]
            constructor
            · rintro ⟨t, htT, rfl⟩
              by_cases hteq : t = t₀
              · left
                subst t
                rfl
              · right
                refine ⟨emb t, ?_, rfl⟩
                refine ⟨t, ?_, rfl⟩
                exact Finset.mem_erase.mpr ⟨hteq, htT⟩
            · rintro (hx | hx)
              · rcases hx with rfl
                exact ⟨t₀, ht₀T, rfl⟩
              · rcases hx with ⟨j, hjW, rfl⟩
                rcases hjW with ⟨t, htErase, rfl⟩
                exact ⟨t, (Finset.mem_erase.mp htErase).2, rfl⟩
          have hcol_t₀ : φ (emb t₀) = col :=
            (Finset.mem_filter.mp (hIsub (Finset.orderEmbOfFin_mem I hIcard t₀))).2
          have hCfoc := hfocused (emb t₀) W (mem_kSubsets.mpr hWcard) hWgt
          rw [hTimage, hCfoc, hcol_t₀]
        have hCU := hsplit J hJk
        have hCV := hsplit J' hJ'k
        have hmap_image : ∀ T : Finset (Fin n), T.map gEmb = T.image g := by
          intro T
          ext x
          simp [gEmb, g]
        have hUeq : U = J.image g := by
          rw [← hmap_image J]
          exact hJmap.symm
        have hVeq : V = J'.image g := by
          rw [← hmap_image J']
          exact hJ'map.symm
        rw [hUeq, hCU, hVeq, hCV]

/-- 由一般 `FiniteRamsey` 推出逐色目标形式 `MultiRamsey`。 -/
lemma multiRamsey_of_finiteRamsey (k c : ℕ) (s : Fin c → ℕ) : MultiRamsey k c s := by
  let n := (Finset.univ : Finset (Fin c)).sup s
  obtain ⟨N, hN⟩ := finiteRamsey_general k c n
  by_cases hc : c = 0
  · subst c
    refine ⟨0, ?_⟩
    intro C
    exact (C ∅).elim0
  · classical
    have : Nonempty (Fin c) := ⟨⟨0, by omega⟩⟩
    refine ⟨N, ?_⟩
    intro C
    obtain ⟨Z, hZcard, hZhom⟩ := hN C
    let Uref : Finset (Fin N) :=
      if h : ∃ U ∈ kSubsets N k, U ⊆ Z then Classical.choose h else ∅
    let col : Fin c := C Uref
    have hZhomUref : ∀ U ∈ kSubsets N k, U ⊆ Z → C U = col := by
      intro U hU hUZ
      by_cases h : ∃ U₀ ∈ kSubsets N k, U₀ ⊆ Z
      · have hspec := Classical.choose_spec h
        have hcol : col = C (Classical.choose h) := by simp [col, Uref, h]
        rw [hcol]
        exact hZhom U hU hUZ (Classical.choose h) hspec.1 hspec.2
      · exact False.elim (h ⟨U, hU, hUZ⟩)
    have hsle : s col ≤ Z.card := by
      rw [hZcard]
      exact le_sup_of_fin s col
    obtain ⟨Z', hZ'sub, hZ'card⟩ := Finset.exists_subset_card_eq hsle
    refine ⟨col, Z', hZ'card, ?_⟩
    intro U hU hUZ'
    exact hZhomUref U hU (hUZ'.trans hZ'sub)
