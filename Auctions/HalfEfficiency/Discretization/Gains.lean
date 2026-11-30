/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.Discretization.StepRule
import Auctions.HalfEfficiency.Discretization.CellFormula

/-!
# The gains of a step rule dominate the discrete gains

For a discrete rule `x` with values in `[0, 1]` and no trade in the buyer's cell `0`,

`gridMesh S n * dGains N (sellerMass S n) (buyerMass S B n) x ≤ gains S B (stepRule S n x)`

(`gridMesh_mul_dGains_le_gains`).  The seller's cost is at most the representative
`gridPoint (i + 1)` of her cell and the buyer's value at least the representative
`gridPoint (j + 1)` of his, so every pair of cells contributes at least its discrete gain
`(j - i) * mesh` times its mass.
-/

open MeasureTheory Function Set Finset

namespace Auctions

namespace BilateralTrade

variable (S B : ValueDistribution) {n N : ℕ} {x : ℕ → ℕ → ℝ}

/-- The gains of a step rule, by the cell formula.

Proof sketch. Unfold `gains`, rewrite `(stepRule S n x θ : ℝ)` with `coe_stepRule S n hx`
(under `integral_congr_ae`), and apply `integral_sub_mul_comp_idx S B hn hnN hN
S.integrable_id_law B.integrable_id_law x`. -/
theorem gains_stepRule_eq (hn : 0 < n) (hnN : n ≤ N) (hN : B.hi < gridPoint S n (N + 1))
    (hx : ∀ s b, x s b ∈ Icc (0 : ℝ) 1) :
    gains S B (stepRule S n x) = ∑ i ∈ range N, ∑ j ∈ range N, x i j *
      (S.law.real (sellerCell S n i) * ∫ b in buyerCell S n j, b ∂B.law
        - B.law.real (buyerCell S n j) * ∫ s in sellerCell S n i, s ∂S.law) := by
  have h := integral_sub_mul_comp_idx S B hn hnN hN S.integrable_id_law B.integrable_id_law x
  rw [gains, ← h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun θ => by
    simp only [coe_stepRule S n hx])

/-- The seller's mean cost over a cell is at most the representative of the cell.

Proof sketch. `MeasureTheory.setIntegral_congr_set (sellerCell_ae_eq S hn i)`, then
`S.setIntegral_id_le_mul (monotone_gridPoint S n (Nat.le_succ i))`; the right side is
`gridPoint S n (i + 1) * sellerMass S n i` by definition. -/
theorem setIntegral_sellerCell_id_le (hn : 0 < n) (i : ℕ) :
    ∫ s in sellerCell S n i, s ∂S.law ≤ gridPoint S n (i + 1) * sellerMass S n i := by
  rw [setIntegral_congr_set (sellerCell_ae_eq S hn i)]
  exact S.setIntegral_id_le_mul (monotone_gridPoint S n (Nat.le_succ i))

/-- The buyer's mean value over a cell `j ≥ 1` is at least the representative of the cell.

Proof sketch. `MeasureTheory.setIntegral_congr_set (buyerCell_ae_eq S B hn hj)`, then
`B.mul_le_setIntegral_id (monotone_gridPoint S n (Nat.le_succ (j + 1)))`. -/
theorem mul_buyerMass_le_setIntegral_buyerCell_id (hn : 0 < n) {j : ℕ} (hj : 1 ≤ j) :
    gridPoint S n (j + 1) * buyerMass S B n j ≤ ∫ b in buyerCell S n j, b ∂B.law := by
  rw [setIntegral_congr_set (buyerCell_ae_eq S B hn hj)]
  exact B.mul_le_setIntegral_id (monotone_gridPoint S n (Nat.le_succ (j + 1)))

/-- The contribution of a pair of cells to the gains is at least the discrete one.

Proof sketch. Rewrite the masses with `law_real_sellerCell S hn i`, `law_real_buyerCell S B hn hj`.
Multiply `mul_buyerMass_le_setIntegral_buyerCell_id` by `sellerMass S n i ≥ 0` and
`setIntegral_sellerCell_id_le` by `buyerMass S B n j ≥ 0`, subtract, and use
`gridPoint_sub_gridPoint S n (j + 1) (i + 1)` (`Nat.cast_add`, `add_sub_add_right_eq_sub`);
`nlinarith` or `linarith` after `ring_nf`. -/
theorem gridMesh_mul_le_gains_cell (hn : 0 < n) (i : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    gridMesh S n * (sellerMass S n i * buyerMass S B n j * ((j : ℝ) - i))
      ≤ S.law.real (sellerCell S n i) * ∫ b in buyerCell S n j, b ∂B.law
        - B.law.real (buyerCell S n j) * ∫ s in sellerCell S n i, s ∂S.law := by
  rw [law_real_sellerCell S hn i, law_real_buyerCell S B hn hj]
  have h1 := mul_le_mul_of_nonneg_left (mul_buyerMass_le_setIntegral_buyerCell_id S B hn hj)
    (sellerMass_nonneg S n i)
  have h2 := mul_le_mul_of_nonneg_left (setIntegral_sellerCell_id_le S hn i)
    (buyerMass_nonneg S B n j)
  have h3 := gridPoint_sub_gridPoint S n (j + 1) (i + 1)
  push_cast at h3
  have h4 : gridMesh S n * (sellerMass S n i * buyerMass S B n j * ((j : ℝ) - i))
      = sellerMass S n i * (gridPoint S n (j + 1) * buyerMass S B n j)
        - buyerMass S B n j * (gridPoint S n (i + 1) * sellerMass S n i) := by
    linear_combination (-(sellerMass S n i * buyerMass S B n j)) * h3
  rw [h4]
  linarith

/-- **The gains of the step rule are at least the discrete gains times the mesh.**

Proof sketch. Rewrite the right side with `gains_stepRule_eq`; unfold `Discrete.dGains` and
push the factor inside (`Finset.mul_sum` twice); compare term by term (`Finset.sum_le_sum`
twice).  For `j = 0` both terms are `0` by `hx0`.  For `1 ≤ j` multiply
`gridMesh_mul_le_gains_cell S B hn i hj` by `x i j ≥ 0` (`mul_le_mul_of_nonneg_left`, `(hx i j).1`)
and rearrange with `ring`. -/
theorem gridMesh_mul_dGains_le_gains (hn : 0 < n) (hnN : n ≤ N)
    (hN : B.hi < gridPoint S n (N + 1)) (hx : ∀ s b, x s b ∈ Icc (0 : ℝ) 1)
    (hx0 : ∀ s, x s 0 = 0) :
    gridMesh S n * Discrete.dGains N (sellerMass S n) (buyerMass S B n) x
      ≤ gains S B (stepRule S n x) := by
  rw [gains_stepRule_eq S B hn hnN hN hx, Discrete.dGains, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [hx0]
  · have h := mul_le_mul_of_nonneg_left (gridMesh_mul_le_gains_cell S B hn i hj) (hx i j).1
    linarith [show gridMesh S n * (x i j * (sellerMass S n i * buyerMass S B n j * ((j : ℝ) - i)))
      = x i j * (gridMesh S n * (sellerMass S n i * buyerMass S B n j * ((j : ℝ) - i))) by ring]

end BilateralTrade

end Auctions
