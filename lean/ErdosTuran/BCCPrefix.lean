import Mathlib
import ErdosTuran.AdditiveBasis
import ErdosTuran.Koenig

/-!
# Borwein–Choi–Chu 前缀扩展剪枝引理（Lemma 2.6 / Lemma 3.1）

文献：P. Borwein, S. Choi, F. Chu, *An old conjecture of Erdős–Turán on
additive bases*, Math. Comp. **75** (2006), 475–484, Lemma 2.6 (p. 479) 与
Lemma 3.1 (p. 480)。本文件用有序表示函数 `repCountOrdered`（即论文中
`s_n(z)^2` 的系数 `B_i`）形式化其**纯逻辑骨架**，并与无序版本对接：

1. `repCountOrdered_insert_of_gt`：若 `n < γ`，则加入新元素 `γ ∉ F`
   不改变 `R_F(n)`（因为求和 `a + b = n < γ` 不可能用到 `γ`）。
2. `repCountOrdered_eq_zero_of_forall_le`：若 `F ⊆ [0,d]` 且 `2d < n`，则 `R_F(n) = 0`。
3. `bcc_first_zero_prunes`（Lemma 3.1）：设 `φ` 是 `R_F` 的零点且 `φ < γ`，
   则 `insert γ F` 的表示函数在 `φ` 处仍为 0，故任何满足「覆盖到 `γ`」
   的扩展都必须有 `γ ≤ φ`。
4. `bcc_extension_le_two_mul_max`（Lemma 2.6）：取 `φ = 2d+1` 得
   `γ ≤ 2d+1`；即新元素不得越过 `2·max F + 1`。
5. 无序对应版本 `repCount_insert_of_gt` / `bcc_first_zero_prunes_unord` /
   `bcc_extension_le_two_mul_max_unord`，直接对接 `GoodFinset`。

零 `sorry`、零额外公理。
-/

namespace ErdosTuran

/-! ## 有序版本（论文的 B_i） -/

/-- 若 `n < γ` 且 `γ ∉ F`，则 `R_{insert γ F}(n) = R_F(n)`。 -/
lemma repCountOrdered_insert_of_gt {F : Finset ℕ} {γ n : ℕ}
    (_hγF : γ ∉ F) (hnγ : n < γ) :
    repCountOrdered ((insert γ F : Finset ℕ) : Set ℕ) n =
      repCountOrdered (F : Set ℕ) n := by
  unfold repCountOrdered
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_coe, Finset.mem_insert]
  constructor
  · rintro ⟨ha_lt, ha_or, hna_or⟩
    have ha_ne : a ≠ γ := ne_of_lt (lt_of_le_of_lt (Nat.lt_succ_iff.mp ha_lt) hnγ)
    have hna_ne : n - a ≠ γ := ne_of_lt (lt_of_le_of_lt (Nat.sub_le n a) hnγ)
    exact ⟨ha_lt, ha_or.resolve_left ha_ne, hna_or.resolve_left hna_ne⟩
  · rintro ⟨ha_lt, haF, hnaF⟩
    exact ⟨ha_lt, Or.inr haF, Or.inr hnaF⟩

/-- 若 `F ⊆ [0,d]` 且 `2*d < n`，则 `R_F(n) = 0`。 -/
lemma repCountOrdered_eq_zero_of_forall_le {F : Finset ℕ} {d n : ℕ}
    (hF : ∀ a ∈ F, a ≤ d) (hn : 2 * d < n) :
    repCountOrdered (F : Set ℕ) n = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hpos
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_coe] at ha
  have ha_le_n : a ≤ n := Nat.lt_succ_iff.mp ha.1
  have ha_d : a ≤ d := hF a ha.2.1
  have hna_d : n - a ≤ d := hF (n - a) ha.2.2
  omega

/-- **BCC Lemma 3.1（有序形式）**：若 `R_F(φ) = 0` 而 `φ < γ`，则
    `R_{insert γ F}(φ) = 0`；因此任何覆盖到 `γ` 的扩展必有 `γ ≤ φ`。 -/
theorem bcc_first_zero_prunes {F : Finset ℕ} {φ γ : ℕ}
    (hzero : repCountOrdered (F : Set ℕ) φ = 0)
    (hγF : γ ∉ F) (hφγ : φ < γ)
    (hcover : ∀ n ≤ γ, 1 ≤ repCountOrdered ((insert γ F : Finset ℕ) : Set ℕ) n) :
    False := by
  have hz' : repCountOrdered ((insert γ F : Finset ℕ) : Set ℕ) φ = 0 := by
    rw [repCountOrdered_insert_of_gt hγF hφγ, hzero]
  have hc := hcover φ (by omega)
  omega

/-- **BCC Lemma 2.6 的扩展上界（有序形式）**：`F ⊆ [0,d]` 时任何覆盖到 `γ`
    的单元素扩展都满足 `γ ≤ 2*d + 1`。 -/
theorem bcc_extension_le_two_mul_max {F : Finset ℕ} {d γ : ℕ}
    (hF : ∀ a ∈ F, a ≤ d) (hγF : γ ∉ F) (hγ : 2 * d + 1 < γ)
    (hcover : ∀ n ≤ γ, 1 ≤ repCountOrdered ((insert γ F : Finset ℕ) : Set ℕ) n) :
    False := by
  have hz : repCountOrdered (F : Set ℕ) (2 * d + 1) = 0 :=
    repCountOrdered_eq_zero_of_forall_le hF (by omega)
  exact bcc_first_zero_prunes hz hγF (by omega) hcover

/-! ## 无序版本（对接 r_A 与 GoodFinset） -/

/-- 若 `n < γ` 且 `γ ∉ F`，则 `r_{insert γ F}(n) = r_F(n)`。 -/
lemma repCount_insert_of_gt {F : Finset ℕ} {γ n : ℕ}
    (_hγF : γ ∉ F) (hnγ : n < γ) :
    repCount ((insert γ F : Finset ℕ) : Set ℕ) n =
      repCount (F : Set ℕ) n := by
  unfold repCount
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_coe, Finset.mem_insert]
  constructor
  · rintro ⟨ha_lt, ha_or, hna_or, hle⟩
    have ha_ne : a ≠ γ := ne_of_lt (lt_of_le_of_lt (Nat.lt_succ_iff.mp ha_lt) hnγ)
    have hna_ne : n - a ≠ γ := ne_of_lt (lt_of_le_of_lt (Nat.sub_le n a) hnγ)
    exact ⟨ha_lt, ha_or.resolve_left ha_ne, hna_or.resolve_left hna_ne, hle⟩
  · rintro ⟨ha_lt, haF, hnaF, hle⟩
    exact ⟨ha_lt, Or.inr haF, Or.inr hnaF, hle⟩

/-- 若 `F ⊆ [0,d]` 且 `2*d < n`，则 `r_F(n) = 0`。 -/
lemma repCount_eq_zero_of_forall_le {F : Finset ℕ} {d n : ℕ}
    (hF : ∀ a ∈ F, a ≤ d) (hn : 2 * d < n) :
    repCount (F : Set ℕ) n = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hpos
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_coe] at ha
  have ha_le_n : a ≤ n := Nat.lt_succ_iff.mp ha.1
  have ha_d : a ≤ d := hF a ha.2.1
  have hna_d : n - a ≤ d := hF (n - a) ha.2.2.1
  omega

/-- **BCC Lemma 3.1（无序形式）**：`r_F(φ) = 0` 且 `φ < γ` ⇒ `insert γ F`
    在 `φ` 处仍无表示，故覆盖到 `γ` 的扩展必有 `γ ≤ φ`。 -/
theorem bcc_first_zero_prunes_unord {F : Finset ℕ} {φ γ : ℕ}
    (hzero : repCount (F : Set ℕ) φ = 0)
    (hγF : γ ∉ F) (hφγ : φ < γ)
    (hcover : ∀ n ≤ γ, 1 ≤ repCount ((insert γ F : Finset ℕ) : Set ℕ) n) :
    False := by
  have hz' : repCount ((insert γ F : Finset ℕ) : Set ℕ) φ = 0 := by
    rw [repCount_insert_of_gt hγF hφγ, hzero]
  have hc := hcover φ (by omega)
  omega

/-- **对接 `GoodFinset`**：若 `G = insert γ F ⊆ [0,N]` 满足 `GoodFinset M N G`
    且 `γ ≤ N`、`2d+1 < γ`、`F ⊆ [0,d]`，则矛盾（只要 `2d+1 ≤ N`）。 -/
theorem goodFinset_no_extension_beyond_two_mul_max
    {M N d γ : ℕ} {F : Finset ℕ}
    (hF : ∀ a ∈ F, a ≤ d) (hγF : γ ∉ F) (hγ : 2 * d + 1 < γ)
    (hγN : γ ≤ N) (hG : GoodFinset M N (insert γ F)) :
    False := by
  have hz : repCount (F : Set ℕ) (2 * d + 1) = 0 :=
    repCount_eq_zero_of_forall_le hF (by omega)
  have hcov : ∀ n ≤ γ, 1 ≤ repCount ((insert γ F : Finset ℕ) : Set ℕ) n := by
    intro n hn
    exact (hG.2 n (by omega)).1
  exact bcc_first_zero_prunes_unord hz hγF (by omega) hcov

/-- 推论：`GoodFinset M N A` 中，设 `d` 是 `A` 的一个上界，则 `A` 的任何
    元素都不超过 `max d (2 * ?)` 的平凡形式不适用；这里给出可直接使用的
    「首个零点之前不能引入新元素」的对称形式：若 `r_F(φ) = 0` 且
    `φ ∈ (max F, N]`，则 `GoodFinset M N (insert γ F)`（含 `φ < γ ≤ N`）不成立。 -/
theorem goodFinset_first_zero_prunes
    {M N φ γ : ℕ} {F : Finset ℕ}
    (hzero : repCount (F : Set ℕ) φ = 0)
    (hγF : γ ∉ F) (hφγ : φ < γ) (hγN : γ ≤ N)
    (hG : GoodFinset M N (insert γ F)) :
    False := by
  have hcov : ∀ n ≤ γ, 1 ≤ repCount ((insert γ F : Finset ℕ) : Set ℕ) n := by
    intro n hn
    exact (hG.2 n (by omega)).1
  exact bcc_first_zero_prunes_unord hzero hγF hφγ hcov

end ErdosTuran
