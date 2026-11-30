/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.Discretization.Surplus

/-!
# A seller with monotone virtual cost discretizes to weakly regular masses

If `S.virtualCost 1` is nondecreasing on `[S.lo, S.hi]`, the masses `sellerMass S n` are weakly
regular at every multiplier `α ≥ 0` (`isWeaklyRegular_sellerMass`).  The discrete virtual cost
of cell `i` is, up to an affine change, the average of the virtual cost over the cell, and
averages of a monotone function over consecutive cells are ordered.  No derivative of the
virtual cost is used.
-/

open MeasureTheory Function Set Finset

namespace Auctions

namespace BilateralTrade

variable (S : ValueDistribution) {n : ℕ}

/-- The integral of a monotone virtual cost over a cell is at most its value at the upper end
times the mass.

Proof sketch. `MeasureTheory.setIntegral_congr_set (sellerCell_ae_eq S hn i)` and
`S.setIntegral_le_mul_of_monotoneOn hS` on `Ioc (gridPoint S n i) (gridPoint S n (i + 1))`, inside
`[S.lo, S.hi]` by `gridPoint_mem_Icc S hn`. -/
theorem setIntegral_sellerCell_virtualCost_le_mul
    (hS : MonotoneOn (S.virtualCost 1) (Icc S.lo S.hi)) (hn : 0 < n) {i : ℕ} (hi : i < n) :
    ∫ s in sellerCell S n i, S.virtualCost 1 s ∂S.law
      ≤ S.virtualCost 1 (gridPoint S n (i + 1)) * sellerMass S n i := by
  rw [setIntegral_congr_set (sellerCell_ae_eq S hn i)]
  exact S.setIntegral_le_mul_of_monotoneOn hS (gridPoint_mem_Icc S hn hi.le).1
    (monotone_gridPoint S n (Nat.le_succ i)) (gridPoint_mem_Icc S hn hi).2

/-- The integral of a monotone virtual cost over a cell is at least its value at the lower end
times the mass.

Proof sketch. As `setIntegral_sellerCell_virtualCost_le_mul`, for the cell `i + 1` and with
`S.mul_le_setIntegral_of_monotoneOn hS`. -/
theorem mul_le_setIntegral_sellerCell_virtualCost
    (hS : MonotoneOn (S.virtualCost 1) (Icc S.lo S.hi)) (hn : 0 < n) {i : ℕ} (hi : i + 1 < n) :
    S.virtualCost 1 (gridPoint S n (i + 1)) * sellerMass S n (i + 1)
      ≤ ∫ s in sellerCell S n (i + 1), S.virtualCost 1 s ∂S.law := by
  rw [setIntegral_congr_set (sellerCell_ae_eq S hn (i + 1))]
  exact S.mul_le_setIntegral_of_monotoneOn hS (gridPoint_mem_Icc S hn hi.le).1
    (monotone_gridPoint S n (Nat.le_succ (i + 1))) (gridPoint_mem_Icc S hn hi).2

/-- Cell averages of a monotone virtual cost are ordered, cross-multiplied by the masses.

Proof sketch. With `ψ = S.virtualCost 1 (gridPoint S n (i + 1))`: the left side is at most
`ψ * sellerMass S n i * sellerMass S n (i + 1)` by `setIntegral_sellerCell_virtualCost_le_mul`
(times `sellerMass S n (i + 1) ≥ 0`), which is at most the right side by
`mul_le_setIntegral_sellerCell_virtualCost` (times `sellerMass S n i ≥ 0`). -/
theorem setIntegral_sellerCell_mul_le (hS : MonotoneOn (S.virtualCost 1) (Icc S.lo S.hi))
    (hn : 0 < n) {i : ℕ} (hi : i + 1 < n) :
    (∫ s in sellerCell S n i, S.virtualCost 1 s ∂S.law) * sellerMass S n (i + 1)
      ≤ (∫ s in sellerCell S n (i + 1), S.virtualCost 1 s ∂S.law) * sellerMass S n i := by
  have h1 := setIntegral_sellerCell_virtualCost_le_mul S hS hn (Nat.lt_of_succ_lt hi)
  have h2 := mul_le_setIntegral_sellerCell_virtualCost S hS hn hi
  calc (∫ s in sellerCell S n i, S.virtualCost 1 s ∂S.law) * sellerMass S n (i + 1)
      ≤ S.virtualCost 1 (gridPoint S n (i + 1)) * sellerMass S n i * sellerMass S n (i + 1) :=
        mul_le_mul_of_nonneg_right h1 (sellerMass_nonneg S n _)
    _ = S.virtualCost 1 (gridPoint S n (i + 1)) * sellerMass S n (i + 1) * sellerMass S n i := by
        ring
    _ ≤ (∫ s in sellerCell S n (i + 1), S.virtualCost 1 s ∂S.law) * sellerMass S n i :=
        mul_le_mul_of_nonneg_right h2 (sellerMass_nonneg S n _)

/-- Weak regularity of the seller's masses between two consecutive cells of positive mass.

Proof sketch. Write `f = sellerMass S n`, `m = gridMesh S n > 0`, and `σ i` for the cell integral
of the virtual cost.  By `setIntegral_sellerCell_virtualCost` for `i = s` and `i = s + 1`,
`setIntegral_sellerCell_mul_le` reads
`(gridPoint S n (s + 1) * f s + m * cum f s) * f (s + 1)
  ≤ (gridPoint S n (s + 2) * f (s + 1) + m * cum f (s + 1)) * f s`,
and `gridPoint S n (s + 2) = gridPoint S n (s + 1) + m` (`gridPoint_succ`).  It suffices to prove
the claim multiplied by `m` (`le_of_mul_le_mul_left`); the difference of its two sides times `m`
is `m * f s * f (s + 1)` plus `α` times the slack of the displayed inequality, both nonnegative
(`nlinarith`, after `push_cast`). -/
theorem isWeaklyRegular_sellerMass_succ (hS : MonotoneOn (S.virtualCost 1) (Icc S.lo S.hi))
    (hn : 0 < n) {α : ℝ} (hα : 0 ≤ α) {s : ℕ} (hs : s + 1 < n) :
    ((1 + α) * s * sellerMass S n s + α * Discrete.cum (sellerMass S n) s)
        * sellerMass S n (s + 1)
      ≤ ((1 + α) * (s + 1 : ℕ) * sellerMass S n (s + 1)
          + α * Discrete.cum (sellerMass S n) (s + 1)) * sellerMass S n s := by
  have h3 := setIntegral_sellerCell_mul_le S hS hn hs
  rw [setIntegral_sellerCell_virtualCost S hn (Nat.lt_of_succ_lt hs),
    setIntegral_sellerCell_virtualCost S hn hs, gridPoint_succ S n (s + 1)] at h3
  have hm := gridMesh_pos S hn
  have hff := mul_nonneg (sellerMass_nonneg S n s) (sellerMass_nonneg S n (s + 1))
  refine le_of_mul_le_mul_left ?_ hm
  push_cast
  nlinarith [mul_nonneg hα (sub_nonneg.2 h3), mul_nonneg hm.le hff]

/-- **Monotone virtual cost gives weakly regular masses, at every multiplier.**  Between two
cells of positive mass this is `isWeaklyRegular_sellerMass_succ`; from the last cell on, the
next mass is zero and the condition is trivial. -/
theorem isWeaklyRegular_sellerMass (hS : MonotoneOn (S.virtualCost 1) (Icc S.lo S.hi))
    (hn : 0 < n) {α : ℝ} (hα : 0 ≤ α) : Discrete.IsWeaklyRegular α (sellerMass S n) := by
  intro s
  rcases lt_or_ge (s + 1) n with hs | hs
  · exact isWeaklyRegular_sellerMass_succ S hS hn hα hs
  · rw [sellerMass_eq_zero S hn hs]
    simp only [mul_zero, zero_add]
    exact mul_nonneg (mul_nonneg hα (Discrete.cum_nonneg (sellerMass_nonneg S n) _))
      (sellerMass_nonneg S n s)

end BilateralTrade

end Auctions
