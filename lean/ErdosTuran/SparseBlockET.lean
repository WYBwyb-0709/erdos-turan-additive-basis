import ErdosTuran.AdditiveBasis
import ErdosTuran.SparseBlock
import ErdosTuran.TwoBoundedCube

set_option maxHeartbeats 1000000

/-!
# 稀疏块集合的 Erdős–Turán 性质（Nešetřil–Serra 2008 Corollary 4.3，结论部分）

NS 2008 综述 §4 的 Corollary 4.3 原文：

> **Corollary 4.3.** For every `ε > 0` there is a set `X ⊂ ℕ` with `X(n) > n^{1−ε}`
> such that every additive basis `A ⊂ X` is 2–bounded. In particular `A` verifies the
> ET–Conjecture.

本文件把 `SparseBlock.lean` 的机制部分（`X_l` 的每个基都是 2-bounded，
界函数 `f(k) = l·k`）与 `TwoBoundedCube.lean` 的
`twoBounded_hilbertCube_unbounded`（2-bounded 基满足 ET 性质）连接起来，
得到「In particular `A` verifies the ET–Conjecture」的完整形式化：

* `isBasis_exists_repr`：`IsBasis A`（每个 `n` 的无序表示数 ≥ 1）给出
  每个 `n` 的两元素分解 `n = x + y`、`x, y ∈ A`；
* `sparseBlock_ET`：`A ⊆ X_l` 是加法基 ⟹ `A` 的表示函数无界；
* `sparseBlock_ET_of_isBasis`：同上，以 `IsBasis A` 为直接假设。

零 sorry、零自定义 axiom。
-/

namespace ErdosTuran

/-- `IsBasis A`（每个 `n` 的无序表示数 ≥ 1）给出每个 `n` 的两元素分解：
    `n = x + y`、`x, y ∈ A`。 -/
lemma isBasis_exists_repr {A : Set ℕ} (hA : IsBasis A) (n : ℕ) :
    ∃ x ∈ A, ∃ y ∈ A, n = x + y := by
  classical
  have h3 : 1 ≤ repCount A n := hA n
  have h2 : 0 < repCount A n := by omega
  have hne : ((Finset.range (n + 1)).filter
      (fun a => a ∈ A ∧ n - a ∈ A ∧ a ≤ n - a)).Nonempty := by
    simp only [repCount] at h2
    exact Finset.card_pos.mp h2
  obtain ⟨a, ha⟩ := hne
  have hpro : a ∈ A ∧ n - a ∈ A ∧ a ≤ n - a := (Finset.mem_filter.mp ha).2
  exact ⟨a, hpro.1, n - a, hpro.2.1, by omega⟩

/-- **NS 2008 Corollary 4.3（In particular 部分）**：稀疏块集合 `X_l` 的每个加法基
    满足 Erdős–Turán 猜想的结论（无序表示函数无界）。

    组合：`sparseBlock_isBoundedBy`（`X_l` 的基都是 2-bounded，`f(k) = l·k`）
    与 `twoBounded_hilbertCube_unbounded`（2-bounded 基 ⟹ ET 性质）。 -/
theorem sparseBlock_ET {l : ℕ} (hl : 0 < l) {A : Set ℕ}
    (hA : ∀ a ∈ A, SparseBlock l a)
    (hBasis : ∀ n : ℕ, ∃ x ∈ A, ∃ y ∈ A, n = x + y) :
    ¬ IsBounded A :=
  twoBounded_hilbertCube_unbounded (sparseBlock_isBoundedBy hl hA hBasis)

/-- NS 2008 Corollary 4.3 的 `IsBasis` 版本：以无序表示函数逐项非零为直接假设。 -/
theorem sparseBlock_ET_of_isBasis {l : ℕ} (hl : 0 < l) {A : Set ℕ}
    (hA : ∀ a ∈ A, SparseBlock l a) (hBasis : IsBasis A) :
    ¬ IsBounded A :=
  sparseBlock_ET hl hA (isBasis_exists_repr hBasis)

end ErdosTuran
