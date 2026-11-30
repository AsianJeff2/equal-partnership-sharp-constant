/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.Discretization.CellFormula
import Auctions.HalfEfficiency.Benchmarks

/-!
# The first best against the discrete first best

`firstBest S B ≤ gridMesh S n * dFirstBest N (sellerMass S n) (buyerMass S B n)
  + 2 * gridMesh S n`

(`firstBest_le_gridMesh_mul_dFirstBest`): a cost in cell `i` is at least `gridPoint i` and a
value in cell `j` is below `gridPoint (j + 2)`, so the true gain exceeds the discrete gain
`(j - i) * mesh` by less than two mesh widths.  Only this direction is needed.
-/

open MeasureTheory Function Set Finset

namespace Auctions

namespace BilateralTrade

variable (S B : ValueDistribution) {n N : ℕ}

/-- Pointwise, the gain from trade is at most the discrete gain of the two cells plus two mesh
widths.

Proof sketch. Put `i = sellerIdx S n (θ 0)`, `j = buyerIdx S n (θ 1)`.  By
`gridPoint_sellerIdx_le S hn h0` and `lt_gridPoint_buyerIdx S hn (θ 1)`,
`θ 1 - θ 0 ≤ gridPoint S n (j + 2) - gridPoint S n i = (j + 2 - i) * gridMesh S n`
(`gridPoint_sub_gridPoint`, `Nat.cast_add`).  With `m = gridMesh S n ≥ 0` and
`(j - i) ≤ max (j - i) 0`, `0 ≤ max (j - i) 0` (`le_max_left`, `le_max_right`), both
`θ 1 - θ 0` and `0` are at most `m * max (j - i) 0 + 2 * m` (`max_le`, `nlinarith`). -/
theorem max_sub_le_gridMesh_mul (hn : 0 < n) {θ : Fin 2 → ℝ} (h0 : S.lo ≤ θ 0) :
    max (θ 1 - θ 0) 0
      ≤ gridMesh S n * max ((buyerIdx S n (θ 1) : ℝ) - sellerIdx S n (θ 0)) 0
        + 2 * gridMesh S n := by
  set i := sellerIdx S n (θ 0)
  set j := buyerIdx S n (θ 1)
  have hi := gridPoint_sellerIdx_le S hn h0
  have hj := lt_gridPoint_buyerIdx S hn (θ 1)
  have hd := gridPoint_sub_gridPoint S n (j + 2) i
  have hm := gridMesh_nonneg S n
  have h1 : ((j : ℝ) - i) * gridMesh S n ≤ gridMesh S n * max ((j : ℝ) - i) 0 := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) hm
  have h2 : 0 ≤ gridMesh S n * max ((j : ℝ) - i) 0 := mul_nonneg hm (le_max_right _ _)
  push_cast at hd
  refine max_le ?_ (by linarith)
  nlinarith

/-- The expected discrete gain of the two cells is the discrete first best.

Proof sketch. `integral_comp_idx S B hn hnN hN fun i j => max ((j : ℝ) - i) 0`; unfold
`Discrete.dFirstBest` and compare term by term (`Finset.sum_congr`).  For `j = 0` both terms
are `0` (`max_eq_right`, since `(0 : ℝ) - i ≤ 0`).  For `1 ≤ j` rewrite the masses with
`law_real_sellerCell S hn i` and `law_real_buyerCell S B hn hj`; `ring`. -/
theorem integral_max_idx_eq_dFirstBest (hn : 0 < n) (hnN : n ≤ N)
    (hN : B.hi < gridPoint S n (N + 1)) :
    ∫ θ, max ((buyerIdx S n (θ 1) : ℝ) - sellerIdx S n (θ 0)) 0 ∂(env S B).prior
      = Discrete.dFirstBest N (sellerMass S n) (buyerMass S B n) := by
  rw [integral_comp_idx S B hn hnN hN fun i j => max ((j : ℝ) - i) 0, Discrete.dFirstBest]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have : max (((0 : ℕ) : ℝ) - i) 0 = 0 := max_eq_right (by simp)
    simp only [this, zero_mul, mul_zero]
  · rw [law_real_sellerCell S hn i, law_real_buyerCell S B hn hj]
    ring

/-- **The first best is at most the discrete first best times the mesh, plus two mesh
widths.**

Proof sketch. Unfold `firstBest`.  `MeasureTheory.integral_mono_ae` with
`integrable_max_sub S B`, the integrable function `θ ↦ gridMesh S n * max (j θ - i θ) 0 +
2 * gridMesh S n` (`(integrable_comp_idx S B hn hnN hN _).const_mul _`, `integrable_const`), and
the pointwise bound `max_sub_le_gridMesh_mul` on the type box (`(env S B).ae_mem_typeBox`,
`mem_typeBox_iff`).  Then `MeasureTheory.integral_add`, `MeasureTheory.integral_const_mul`,
`integral_max_idx_eq_dFirstBest`, and `MeasureTheory.integral_const` with
`MeasureTheory.probReal_univ` (the prior is a probability measure). -/
theorem firstBest_le_gridMesh_mul_dFirstBest (hn : 0 < n) (hnN : n ≤ N)
    (hN : B.hi < gridPoint S n (N + 1)) :
    firstBest S B
      ≤ gridMesh S n * Discrete.dFirstBest N (sellerMass S n) (buyerMass S B n)
        + 2 * gridMesh S n := by
  have hφ := (integrable_comp_idx S B hn hnN hN fun i j => max ((j : ℝ) - i) 0).const_mul
    (gridMesh S n)
  have hc : Integrable (fun _ : Fin 2 → ℝ => 2 * gridMesh S n) (env S B).prior :=
    integrable_const _
  have hle : firstBest S B ≤ ∫ θ, (gridMesh S n
      * max ((buyerIdx S n (θ 1) : ℝ) - sellerIdx S n (θ 0)) 0 + 2 * gridMesh S n)
        ∂(env S B).prior := by
    refine integral_mono_ae (integrable_max_sub S B) (hφ.add hc)
      ((env S B).ae_mem_typeBox.mono fun θ hθ => ?_)
    exact max_sub_le_gridMesh_mul S hn ((mem_typeBox_iff S B).1 hθ).1.1
  refine hle.trans_eq ?_
  rw [integral_add hφ hc, integral_const_mul, integral_max_idx_eq_dFirstBest S B hn hnN hN,
    integral_const, probReal_univ, one_smul]

end BilateralTrade

end Auctions
