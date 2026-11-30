/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib

/-!
# Blocks of consecutive indices cut out by an increasing chain

Let `k : ℕ → ℕ` with `k 0 < k 1 < ⋯ < k r`.  The chain cuts `ℕ` into the blocks
`[0, k 0)`, `[k 0, k 1)`, …, `[k (r - 1), k r)`, `[k r, ∞)`, numbered `0, 1, …, r, r + 1`.
`Discrete.blockIndex k r s` is the number of the block that contains `s`, defined as the number
of `i ≤ r` with `k i ≤ s`; it is nondecreasing in `s` by construction.

The main result, `Discrete.sum_blockIndex`, regroups a sum over `s < N` of a weight that
depends on `s` only through its block.
-/

open Finset

namespace Auctions

namespace BilateralTrade

namespace Discrete

variable {k : ℕ → ℕ} {r s N i j : ℕ}

/-- The number of the block of the chain `k 0 < ⋯ < k r` that contains `s`: the number of
indices `i ≤ r` with `k i ≤ s`. -/
def blockIndex (k : ℕ → ℕ) (r s : ℕ) : ℕ :=
  #{i ∈ range (r + 1) | k i ≤ s}

theorem blockIndex_mono (k : ℕ → ℕ) (r : ℕ) : Monotone (blockIndex k r) := fun s t h =>
  card_le_card fun i hi => by
    simp only [mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.trans h⟩

theorem blockIndex_le (k : ℕ → ℕ) (r s : ℕ) : blockIndex k r s ≤ r + 1 := by
  simpa [blockIndex] using card_filter_le (range (r + 1)) fun i => k i ≤ s

/-- A chain that increases at each step up to `r` is nondecreasing on `{0, …, r}`. -/
theorem chain_le_chain (hk : ∀ i < r, k i < k (i + 1)) (hij : i ≤ j) (hj : j ≤ r) :
    k i ≤ k j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (Nat.le_of_succ_le hj)).trans (hk j (Nat.lt_of_succ_le hj)).le

/-- Below the first vertex the block index is `0`.

Proof sketch: the filtered set is empty (`Finset.card_eq_zero`, `Finset.filter_eq_empty_iff`):
for `i ≤ r`, `s < k 0 ≤ k i` by `chain_le_chain`. -/
theorem blockIndex_of_lt (hk : ∀ i < r, k i < k (i + 1)) (hs : s < k 0) :
    blockIndex k r s = 0 := by
  rw [blockIndex, card_eq_zero, filter_eq_empty_iff]
  intro i hi h
  have := chain_le_chain hk (Nat.zero_le i) (Nat.lt_succ_iff.mp (mem_range.mp hi))
  omega

/-- Between the vertices `i` and `i + 1` the block index is `i + 1`.

Proof sketch: the filtered set is `range (i + 1)` (`Finset.ext`; then `Finset.card_range`):
for `j ≤ i`, `k j ≤ k i ≤ s` by `chain_le_chain`; for `i + 1 ≤ j ≤ r`,
`s < k (i + 1) ≤ k j`. -/
theorem blockIndex_of_mem (hk : ∀ i < r, k i < k (i + 1)) (hi : i < r) (h1 : k i ≤ s)
    (h2 : s < k (i + 1)) : blockIndex k r s = i + 1 := by
  have hset : {j ∈ range (r + 1) | k j ≤ s} = range (i + 1) := by
    ext j
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hj, hjs⟩
      by_contra hc
      have := chain_le_chain hk (show i + 1 ≤ j by omega) (by omega)
      omega
    · intro hj
      exact ⟨by omega, (chain_le_chain hk (by omega : j ≤ i) hi.le).trans h1⟩
  rw [blockIndex, hset, card_range]

/-- From the last vertex on the block index is `r + 1`.

Proof sketch: every `i ≤ r` has `k i ≤ k r ≤ s` (`chain_le_chain`), so the filter keeps all of
`range (r + 1)` (`Finset.filter_true_of_mem`, `Finset.card_range`). -/
theorem blockIndex_of_le (hk : ∀ i < r, k i < k (i + 1)) (hs : k r ≤ s) :
    blockIndex k r s = r + 1 := by
  rw [blockIndex, filter_true_of_mem, card_range]
  intro i hi
  exact (chain_le_chain hk (Nat.lt_succ_iff.mp (mem_range.mp hi)) le_rfl).trans hs

/-- The sum over the indices below the vertex `j ≤ r`, regrouped by blocks.

Proof sketch: induction on `j`.  For `j = 0` every `s < k 0` has block index `0`
(`blockIndex_of_lt`; `Finset.mul_sum`).  For the step split `range (k (j + 1))` at `k j`
(`Finset.sum_range_add_sum_Ico` with `k j ≤ k (j + 1)`); on `Ico (k j) (k (j + 1))` the block
index is `j + 1` (`blockIndex_of_mem`), and the sum of `h` over that interval is the
difference of the two range sums (`Finset.sum_Ico_eq_sub`); `Finset.sum_range_succ` on the
right. -/
theorem sum_blockIndex_range (hk : ∀ i < r, k i < k (i + 1)) (τ h : ℕ → ℝ) (hj : j ≤ r) :
    ∑ s ∈ range (k j), τ (blockIndex k r s) * h s
      = τ 0 * ∑ s ∈ range (k 0), h s
        + ∑ i ∈ range j, τ (i + 1) * (∑ s ∈ range (k (i + 1)), h s - ∑ s ∈ range (k i), h s) := by
  induction j with
  | zero =>
    simp only [range_zero, sum_empty, add_zero, mul_sum]
    refine sum_congr rfl fun s hs => ?_
    rw [blockIndex_of_lt hk (mem_range.mp hs)]
  | succ j ih =>
    have hjr : j < r := by omega
    have hle := (hk j hjr).le
    rw [sum_range_succ, ← add_assoc, ← ih hjr.le, ← sum_Ico_eq_sub _ hle,
      ← sum_range_add_sum_Ico _ hle, mul_sum]
    congr 1
    refine sum_congr rfl fun s hs => ?_
    rw [mem_Ico] at hs
    rw [blockIndex_of_mem hk hjr hs.1 hs.2]

/-- **Regrouping by blocks.**  A sum over `s < N` of `τ (blockIndex k r s) * h s`, for a chain
with `k r ≤ N`, is the sum over the blocks of `τ` at the block times the sum of `h` over the
block.

Proof sketch: split `range N` at `k r` (`Finset.sum_range_add_sum_Ico`); the first part is
`sum_blockIndex_range` at `j = r`; on `Ico (k r) N` the block index is `r + 1`
(`blockIndex_of_le`), and the sum of `h` there is a difference of range sums
(`Finset.sum_Ico_eq_sub`). -/
theorem sum_blockIndex (hk : ∀ i < r, k i < k (i + 1)) (hN : k r ≤ N) (τ h : ℕ → ℝ) :
    ∑ s ∈ range N, τ (blockIndex k r s) * h s
      = τ 0 * ∑ s ∈ range (k 0), h s
        + ∑ i ∈ range r, τ (i + 1) * (∑ s ∈ range (k (i + 1)), h s - ∑ s ∈ range (k i), h s)
        + τ (r + 1) * (∑ s ∈ range N, h s - ∑ s ∈ range (k r), h s) := by
  rw [← sum_Ico_eq_sub _ hN, ← sum_range_add_sum_Ico (fun s => τ (blockIndex k r s) * h s) hN, sum_blockIndex_range hk τ h le_rfl]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [blockIndex_of_le hk (mem_Ico.mp hs).1]

/-- For the chain `1 < 3 < 5` the blocks are `{0}`, `{1, 2}`, `{3, 4}` and `{5, 6, …}`. -/
example : blockIndex (fun i => 2 * i + 1) 2 0 = 0 ∧ blockIndex (fun i => 2 * i + 1) 2 2 = 1 ∧
    blockIndex (fun i => 2 * i + 1) 2 4 = 2 ∧ blockIndex (fun i => 2 * i + 1) 2 7 = 3 := by
  decide

end Discrete

end BilateralTrade

end Auctions
