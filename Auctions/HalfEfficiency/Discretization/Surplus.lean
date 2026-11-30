/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.Discretization.StepRule
import Auctions.HalfEfficiency.Discretization.CellFormula
import Auctions.BilateralTrade.VirtualSurplus

/-!
# The virtual surplus of a step rule dominates the discrete virtual surplus

For a discrete rule `x` with values in `[0, 1]` and no trade in the buyer's cell `0`,

`gridMesh S n * dSurplus N (sellerMass S n) (buyerMass S B n) x
  ≤ virtualSurplus S B (stepRule S n x)`

(`gridMesh_mul_dSurplus_le_virtualSurplus`).  The integral of the seller's virtual cost over
one of her first `n` cells telescopes to exactly the discrete expression
(`setIntegral_sellerCell_virtualCost`); for the buyer's virtual value the discrete expression
is a lower bound (`le_setIntegral_buyerCell_virtualValue`), with equality when the cell lies
inside `[B.lo, B.hi]`.  The inequality is strict in general: the continuous model has no types
outside the supports, hence pays no information rent to them, while the discrete expression
charges rent on every cell.  Only this direction is needed.
-/

open MeasureTheory Function Set Finset

namespace Auctions

namespace BilateralTrade

variable (S B : ValueDistribution) {n N : ℕ} {x : ℕ → ℕ → ℝ}

/-- The virtual surplus of a step rule, by the cell formula.

Proof sketch. Unfold `virtualSurplus` and `virtualGain`; rewrite `(stepRule S n x θ : ℝ)` with
`coe_stepRule S n hx`, and apply `integral_sub_mul_comp_idx S B hn hnN hN
(S.integrable_virtualCost 1) (B.integrable_virtualValue 1) x`. -/
theorem virtualSurplus_stepRule_eq (hn : 0 < n) (hnN : n ≤ N)
    (hN : B.hi < gridPoint S n (N + 1)) (hx : ∀ s b, x s b ∈ Icc (0 : ℝ) 1) :
    virtualSurplus S B (stepRule S n x) = ∑ i ∈ range N, ∑ j ∈ range N, x i j *
      (S.law.real (sellerCell S n i) * ∫ b in buyerCell S n j, B.virtualValue 1 b ∂B.law
        - B.law.real (buyerCell S n j) * ∫ s in sellerCell S n i, S.virtualCost 1 s ∂S.law) := by
  unfold virtualSurplus virtualGain
  simp_rw [coe_stepRule S n hx]
  exact integral_sub_mul_comp_idx S B hn hnN hN (S.integrable_virtualCost 1)
    (B.integrable_virtualValue 1) x

/-- **The seller's cell integral.**  Over one of the first `n` cells the virtual cost
integrates to the representative times the mass plus the mesh times the mass below.

Proof sketch. `MeasureTheory.setIntegral_congr_set (sellerCell_ae_eq S hn i)`, then
`S.setIntegral_virtualCost_one` on `Ioc (gridPoint S n i) (gridPoint S n (i + 1))`, which lies
in `[S.lo, S.hi]` by `gridPoint_mem_Icc S hn` (`i ≤ n`, `i + 1 ≤ n`).  The result
`c * S.cdf c - a * S.cdf a` equals `c * (S.cdf c - S.cdf a) + (c - a) * S.cdf a`; use
`gridPoint_succ` for `c - a = gridMesh S n` and `cum_sellerMass` for `S.cdf a`; `ring`. -/
theorem setIntegral_sellerCell_virtualCost (hn : 0 < n) {i : ℕ} (hi : i < n) :
    ∫ s in sellerCell S n i, S.virtualCost 1 s ∂S.law
      = gridPoint S n (i + 1) * sellerMass S n i
        + gridMesh S n * Discrete.cum (sellerMass S n) i := by
  have h1 := gridPoint_mem_Icc S hn hi.le
  have h2 := gridPoint_mem_Icc S hn (Nat.succ_le_of_lt hi)
  rw [setIntegral_congr_set (sellerCell_ae_eq S hn i),
    S.setIntegral_virtualCost_one h1.1 (monotone_gridPoint S n (Nat.le_succ i)) h2.2,
    cum_sellerMass, sellerMass, gridPoint_succ S n i]
  ring

/-- For every cell of the seller the discrete expression bounds the cell integral of the
virtual cost from above.

Proof sketch. For `i < n` this is `setIntegral_sellerCell_virtualCost`.  For `n ≤ i` the
integral is `0`: `setIntegral_congr_set (sellerCell_ae_eq S hn i)` and
`S.setIntegral_law_Ioc_of_hi_le _ _ (hi_le_gridPoint S hn hi)`; the right side is nonnegative
since `sellerMass S n i = 0` (`sellerMass_eq_zero`), `gridMesh_nonneg` and
`Discrete.cum_nonneg (sellerMass_nonneg S n) i`. -/
theorem setIntegral_sellerCell_virtualCost_le (hn : 0 < n) (i : ℕ) :
    ∫ s in sellerCell S n i, S.virtualCost 1 s ∂S.law
      ≤ gridPoint S n (i + 1) * sellerMass S n i
        + gridMesh S n * Discrete.cum (sellerMass S n) i := by
  rcases lt_or_ge i n with hi | hi
  · exact (setIntegral_sellerCell_virtualCost S hn hi).le
  · rw [setIntegral_congr_set (sellerCell_ae_eq S hn i),
      S.setIntegral_law_Ioc_of_hi_le _ _ (hi_le_gridPoint S hn hi), sellerMass_eq_zero S hn hi,
      mul_zero, zero_add]
    exact mul_nonneg (gridMesh_nonneg S n) (Discrete.cum_nonneg (sellerMass_nonneg S n) i)

/-- **The buyer's cell integral.**  Over a cell `j ≥ 1` the virtual value integrates to at
least the representative times the mass minus the mesh times the mass above.

Proof sketch. `MeasureTheory.setIntegral_congr_set (buyerCell_ae_eq S B hn hj)`, then
`B.le_setIntegral_virtualValue_one` on `Ioc a c` with `a = gridPoint S n (j + 1)`,
`c = gridPoint S n (j + 2)`.  Its left side `a * (1 - B.cdf a) - c * (1 - B.cdf c)` equals
`a * (B.cdf c - B.cdf a) - (c - a) * (1 - B.cdf c)`; use `gridPoint_succ` for `c - a` and
`tail_buyerMass S B n hjN hN` for `1 - B.cdf c`; `ring`. -/
theorem le_setIntegral_buyerCell_virtualValue (hn : 0 < n) {j : ℕ} (hj : 1 ≤ j) (hjN : j < N)
    (hN : B.hi ≤ gridPoint S n (N + 1)) :
    gridPoint S n (j + 1) * buyerMass S B n j
        - gridMesh S n * Discrete.tail N (buyerMass S B n) j
      ≤ ∫ b in buyerCell S n j, B.virtualValue 1 b ∂B.law := by
  have hc : gridPoint S n (j + 2) = gridPoint S n (j + 1) + gridMesh S n :=
    gridPoint_succ S n (j + 1)
  rw [setIntegral_congr_set (buyerCell_ae_eq S B hn hj)]
  refine le_trans (le_of_eq ?_)
    (B.le_setIntegral_virtualValue_one (monotone_gridPoint S n (by omega : j + 1 ≤ j + 2)))
  rw [tail_buyerMass S B n hjN hN, buyerMass, hc]
  ring

/-- The contribution of a pair of cells to the virtual surplus is at least the discrete one.

Proof sketch. Rewrite the masses with `law_real_sellerCell`, `law_real_buyerCell`.  Multiply
`le_setIntegral_buyerCell_virtualValue` by `sellerMass S n i ≥ 0` and
`setIntegral_sellerCell_virtualCost_le` by `buyerMass S B n j ≥ 0`, subtract, and use
`gridPoint_sub_gridPoint S n (j + 1) (i + 1)`; `nlinarith`, or `linarith` after `ring_nf`. -/
theorem gridMesh_mul_le_surplus_cell (hn : 0 < n) (i : ℕ) {j : ℕ} (hj : 1 ≤ j) (hjN : j < N)
    (hN : B.hi ≤ gridPoint S n (N + 1)) :
    gridMesh S n * (sellerMass S n i * buyerMass S B n j * ((j : ℝ) - i)
        - sellerMass S n i * Discrete.tail N (buyerMass S B n) j
        - buyerMass S B n j * Discrete.cum (sellerMass S n) i)
      ≤ S.law.real (sellerCell S n i) * ∫ b in buyerCell S n j, B.virtualValue 1 b ∂B.law
        - B.law.real (buyerCell S n j) * ∫ s in sellerCell S n i, S.virtualCost 1 s ∂S.law := by
  rw [law_real_sellerCell S hn i, law_real_buyerCell S B hn hj]
  have h1 := mul_le_mul_of_nonneg_left (le_setIntegral_buyerCell_virtualValue S B hn hj hjN hN)
    (sellerMass_nonneg S n i)
  have h2 := mul_le_mul_of_nonneg_left (setIntegral_sellerCell_virtualCost_le S hn i)
    (buyerMass_nonneg S B n j)
  have h3 : sellerMass S n i * buyerMass S B n j * (gridPoint S n (j + 1) - gridPoint S n (i + 1))
      = sellerMass S n i * buyerMass S B n j * ((j : ℝ) - i) * gridMesh S n := by
    rw [gridPoint_sub_gridPoint]; push_cast; ring
  linarith

/-- **The virtual surplus of the step rule is at least the discrete virtual surplus times the
mesh.**

Proof sketch. As `gridMesh_mul_dGains_le_gains`: rewrite with `virtualSurplus_stepRule_eq`,
unfold `Discrete.dSurplus`, `Finset.mul_sum` twice, `Finset.sum_le_sum` twice.  For `j = 0`
both terms vanish by `hx0`; for `1 ≤ j` (and `j < N` from `Finset.mem_range`) multiply
`gridMesh_mul_le_surplus_cell S B hn i hj hjN hN.le` by `x i j ≥ 0`. -/
theorem gridMesh_mul_dSurplus_le_virtualSurplus (hn : 0 < n) (hnN : n ≤ N)
    (hN : B.hi < gridPoint S n (N + 1)) (hx : ∀ s b, x s b ∈ Icc (0 : ℝ) 1)
    (hx0 : ∀ s, x s 0 = 0) :
    gridMesh S n * Discrete.dSurplus N (sellerMass S n) (buyerMass S B n) x
      ≤ virtualSurplus S B (stepRule S n x) := by
  rw [virtualSurplus_stepRule_eq S B hn hnN hN hx, Discrete.dSurplus, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · simp [hx0]
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (gridMesh_mul_le_surplus_cell S B hn i hj1 (Finset.mem_range.1 hj) hN.le) (hx i j).1

end BilateralTrade

end Auctions
