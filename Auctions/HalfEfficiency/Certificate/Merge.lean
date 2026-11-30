/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.Certificate.Masses

/-!
# Merging the two lowest seller types

`mergeLow f` is the seller obtained from `f` by putting the masses of the two lowest types
together at index `0` and shifting all higher types down by one index.  The merged seller has
one support point less, which is what the induction in
`Auctions.HalfEfficiency.Certificate.Certificate` runs on.  This file relates every quantity of
the merged seller to that of `f`.

## Main definitions

* `Discrete.mergeLow f`: the masses `(f 0 + f 1, f 2, f 3, …)`.

## Main results

* `Discrete.IsWeaklyRegular.mergeLow`: merging preserves weak regularity.
* `Discrete.rowCost_eq_mergeLow`: the cost of a threshold row that uses up the lowest seller,
  in terms of the cost of the same mass for the merged seller.
* `Discrete.spliceGap_identity`: the difference of the sums of the two virtual sequences that
  appears when rows are spliced is `(1 + α)` times the splice gap of `cum f`.
-/

open Finset

namespace Auctions

namespace BilateralTrade

namespace Discrete

variable {f : ℕ → ℝ} {α m : ℝ}

/-- The seller with the two lowest types merged: mass `f 0 + f 1` at index `0`, and the mass
`f (s + 1)` at every index `s ≥ 1`. -/
def mergeLow (f : ℕ → ℝ) (s : ℕ) : ℝ :=
  if s = 0 then f 0 + f 1 else f (s + 1)

@[simp] theorem mergeLow_zero (f : ℕ → ℝ) : mergeLow f 0 = f 0 + f 1 := by
  simp [mergeLow]

@[simp] theorem mergeLow_succ (f : ℕ → ℝ) (s : ℕ) : mergeLow f (s + 1) = f (s + 2) := by
  simp [mergeLow]

theorem mergeLow_nonneg (hf : ∀ s, 0 ≤ f s) (s : ℕ) : 0 ≤ mergeLow f s := by
  cases s with
  | zero => rw [mergeLow_zero]; exact add_nonneg (hf 0) (hf 1)
  | succ s => rw [mergeLow_succ]; exact hf _

theorem mergeLow_zero_pos (hf : ∀ s, 0 ≤ f s) (hf0 : 0 < f 0) : 0 < mergeLow f 0 := by
  rw [mergeLow_zero]
  linarith [hf 1]

/-- Merging lowers a bound on the support by one. -/
theorem mergeLow_eq_zero {N : ℕ} (h : ∀ s, N + 1 < s → f s = 0) (s : ℕ) (hs : N < s) :
    mergeLow f s = 0 := by
  cases s with
  | zero => exact absurd hs (Nat.not_lt_zero N)
  | succ s => rw [mergeLow_succ]; exact h _ (by omega)

theorem cum_mergeLow_succ (f : ℕ → ℝ) (s : ℕ) : cum (mergeLow f) (s + 1) = cum f (s + 2) := by
  induction s with
  | zero => simp [cum, sum_range_succ]
  | succ s ih => rw [cum_succ, ih, mergeLow_succ, cum_succ f (s + 2)]

theorem cumArea_succ_mergeLow (f : ℕ → ℝ) (b : ℕ) :
    cumArea f (b + 1) = f 0 + cumArea (mergeLow f) b := by
  have h : ∑ t ∈ range b, cum f (t + 1 + 1) = cumArea (mergeLow f) b :=
    sum_congr rfl fun t _ => (cum_mergeLow_succ f t).symm
  rw [cumArea, sum_range_succ', h, zero_add, cum_one, add_comm]

theorem costMass_mergeLow_succ (α : ℝ) (f : ℕ → ℝ) (s : ℕ) :
    costMass α (mergeLow f) (s + 1) = costMass α f (s + 2) - (1 + α) * f (s + 2) := by
  rw [costMass, costMass, mergeLow_succ, cum_mergeLow_succ]
  push_cast
  ring

theorem thresholdRow_mergeLow_succ (f : ℕ → ℝ) (m : ℝ) (s : ℕ) :
    thresholdRow (mergeLow f) m (s + 1) = thresholdRow f m (s + 2) := by
  rw [thresholdRow, thresholdRow, mergeLow_succ, cum_mergeLow_succ]

/-- The virtual sequence of the merged seller is the virtual sequence of the shifted
cumulative sequence of `f`. -/
theorem atomSeq_mergeLow (α : ℝ) (f : ℕ → ℝ) (b : ℕ) :
    atomSeq α (mergeLow f) b = virtualSeq (1 + α)⁻¹ (fun j => cum f (j + 1)) b :=
  virtualSeq_congr (fun j => cum_mergeLow_succ f j) b

/-- **Merging preserves weak regularity.**  At index `0` the left side vanishes; at `s + 1`
the inequality for the merged seller is the inequality for `f` at `s + 2` with
`(1 + α) * f (s + 2) * f (s + 3)` subtracted from both sides. -/
theorem IsWeaklyRegular.mergeLow (hα : 0 ≤ α) (hf : ∀ s, 0 ≤ f s) (h : IsWeaklyRegular α f) :
    IsWeaklyRegular α (mergeLow f) := by
  rw [isWeaklyRegular_iff] at h ⊢
  intro s
  cases s with
  | zero =>
    rw [costMass_zero, zero_mul]
    exact mul_nonneg (costMass_nonneg hα (mergeLow_nonneg hf) 1) (mergeLow_nonneg hf 0)
  | succ s =>
    have h2 := h (s + 2)
    have e : s + 1 + 2 = s + 2 + 1 := rfl
    rw [costMass_mergeLow_succ, costMass_mergeLow_succ, mergeLow_succ, mergeLow_succ, e]
    linarith

/-- **The cost of a row in terms of the merged seller.**  For a mass `m` that uses up the
lowest seller (`f 0 ≤ m`) and stays within the sellers below `b + 2`, the row cost for `f`
equals the row cost for the merged seller, plus `(1 + α) * (m - f 0)`, plus `α * f 0` times
the probability with which seller `1` trades.

Seller `0` costs nothing and trades for sure; seller `1` costs
`(1 + α) * f 1 + α * f 0` per unit of probability; seller `t + 2` costs `(1 + α) * f (t + 2)`
more than seller `t + 1` of the merged seller, and the row serves the mass `m` in total
(`sum_mul_thresholdRow`). -/
theorem rowCost_eq_mergeLow (α : ℝ) (hf : ∀ s, 0 ≤ f s) (hf0 : 0 < f 0) (h1 : f 0 ≤ m) {b : ℕ}
    (h2 : m ≤ cum f (b + 2)) :
    rowCost α f (b + 2) m = rowCost α (mergeLow f) (b + 1) m + (1 + α) * (m - f 0)
      + α * f 0 * thresholdRow f m 1 := by
  have h0 : thresholdRow f m 0 = 1 := thresholdRow_eq_one hf0 (by simpa using h1)
  have hsum := sum_mul_thresholdRow hf (hf0.le.trans h1) (b + 2)
  rw [min_eq_left h2, sum_range_succ', sum_range_succ', h0] at hsum
  simp only [zero_add, mul_one] at hsum
  have hA : rowCost α f (b + 2) m
      = ∑ t ∈ range b, thresholdRow f m (t + 1 + 1) * costMass α f (t + 1 + 1)
        + thresholdRow f m 1 * costMass α f 1 := by
    rw [rowCost, sum_range_succ', sum_range_succ', costMass_zero, mul_zero, add_zero]
  have hB : rowCost α (mergeLow f) (b + 1) m
      = ∑ t ∈ range b, thresholdRow f m (t + 1 + 1)
        * (costMass α f (t + 1 + 1) - (1 + α) * f (t + 1 + 1)) := by
    rw [rowCost, sum_range_succ', costMass_zero, mul_zero, add_zero]
    exact sum_congr rfl fun t _ => by rw [thresholdRow_mergeLow_succ, costMass_mergeLow_succ]
  have hC : costMass α f 1 = (1 + α) * f 1 + α * f 0 := by simp [costMass]
  have hD : ∑ t ∈ range b, thresholdRow f m (t + 1 + 1)
        * (costMass α f (t + 1 + 1) - (1 + α) * f (t + 1 + 1))
      = ∑ t ∈ range b, thresholdRow f m (t + 1 + 1) * costMass α f (t + 1 + 1)
        - (1 + α) * ∑ t ∈ range b, f (t + 1 + 1) * thresholdRow f m (t + 1 + 1) := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun t _ => by ring
  rw [hA, hB, hD, hC]
  linear_combination (1 + α) * hsum

/-- The inequality form of `rowCost_eq_mergeLow`: seller `1` trades with probability at most
one. -/
theorem rowCost_le_mergeLow (hα : 0 ≤ α) (hf : ∀ s, 0 ≤ f s) (hf0 : 0 < f 0) (h1 : f 0 ≤ m)
    {b : ℕ} (h2 : m ≤ cum f (b + 2)) :
    rowCost α f (b + 2) m ≤ (1 + α) * m - f 0 + rowCost α (mergeLow f) (b + 1) m := by
  rw [rowCost_eq_mergeLow α hf hf0 h1 h2]
  linarith [mul_le_mul_of_nonneg_left (thresholdRow_le_one f m 1) (mul_nonneg hα hf0.le)]

/-- **The splice gap as a difference of sums.**  Subtract `atomSeq_identity` for `f` at `k + 1`
from the one for the merged seller at `k`; the areas differ by `f 0`
(`cumArea_succ_mergeLow`). -/
theorem spliceGap_identity (hα : 0 ≤ α) (f : ℕ → ℝ) (k : ℕ) :
    α * ∑ j ∈ range k, atomSeq α (mergeLow f) j - α * ∑ j ∈ range (k + 1), atomSeq α f j
      + f 0 / 2 = (1 + α) * spliceGap (1 + α)⁻¹ (cum f) k := by
  have hB := atomSeq_identity hα (mergeLow f) k
  rw [atomSeq_mergeLow] at hB
  have h1 : (1 + α) * (1 + α)⁻¹ = 1 := mul_inv_cancel₀ (by linarith : (0 : ℝ) < 1 + α).ne'
  have hA : (1 + α) * ((k : ℝ) + 1) * virtualSeq (1 + α)⁻¹ (cum f) (k + 1)
      = α * ∑ j ∈ range (k + 1), atomSeq α f j + (f 0 + cumArea (mergeLow f) k) / 2 := by
    have h := atomSeq_identity hα f (k + 1)
    rw [cumArea_succ_mergeLow] at h
    push_cast at h
    exact h
  rw [spliceGap, cum_one]
  linear_combination hA - hB - f 0 * h1

/-- Merging `(1, 2, 3, …)` gives `(3, 3, 4, …)`. -/
example : mergeLow (fun s => (s : ℝ) + 1) 0 = 3 ∧ mergeLow (fun s => (s : ℝ) + 1) 1 = 3 := by
  refine ⟨?_, ?_⟩ <;> norm_num [mergeLow]

end Discrete

end BilateralTrade

end Auctions
