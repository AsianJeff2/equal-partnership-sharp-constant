/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.Discrete.Model
import Auctions.HalfEfficiency.Discretization.Cells

/-!
# The masses of the cells

`sellerMass S n i` and `buyerMass S B n j` are the masses of the grid cells, written with the
distribution functions.  They are the seller's and buyer's masses of the discrete model
(`Discrete`) attached to the pair `(S, B)` and the grid:

* `law_real_sellerCell`, `law_real_buyerCell`: they are the masses of the cells (for the buyer,
  of the cells `j ≥ 1`; `buyerMass S B n 0` is the mass of `(gridPoint 1, gridPoint 2]` only);
* `cum_sellerMass`: the discrete cumulative mass is `S.cdf` at the grid point;
* `tail_buyerMass`: the discrete tail is `1 - B.cdf` at the grid point, once the grid covers
  the buyer's values;
* `sellerMass_pos`, `sellerMass_eq_zero`: the seller's masses are positive exactly on the first
  `n` cells.  In particular `0 < sellerMass S n 0`, which is the normalization the certificate
  asks for: no shift of the origin is needed.
-/

open MeasureTheory Set Finset

namespace Auctions

namespace BilateralTrade

variable (S B : ValueDistribution) (n : ℕ)

/-- The mass of the seller's cell `i`. -/
noncomputable def sellerMass (i : ℕ) : ℝ :=
  S.cdf (gridPoint S n (i + 1)) - S.cdf (gridPoint S n i)

/-- The mass of the buyer's cell `j` (for `j = 0`: of its top part
`(gridPoint 1, gridPoint 2]`). -/
noncomputable def buyerMass (j : ℕ) : ℝ :=
  B.cdf (gridPoint S n (j + 2)) - B.cdf (gridPoint S n (j + 1))

theorem sellerMass_nonneg (i : ℕ) : 0 ≤ sellerMass S n i :=
  sub_nonneg.2 (S.monotone_cdf (monotone_gridPoint S n (Nat.le_succ i)))

theorem buyerMass_nonneg (j : ℕ) : 0 ≤ buyerMass S B n j :=
  sub_nonneg.2 (B.monotone_cdf (monotone_gridPoint S n (Nat.le_succ (j + 1))))

/-- The discrete cumulative mass of the seller is her distribution function at the grid
point.

Proof sketch. Unfold `Discrete.cum` and `sellerMass`; `Finset.sum_range_sub` telescopes to
`S.cdf (gridPoint S n i) - S.cdf (gridPoint S n 0)`, and the last term is `0` by
`gridPoint_zero` and `S.cdf_lo`. -/
theorem cum_sellerMass (i : ℕ) : Discrete.cum (sellerMass S n) i = S.cdf (gridPoint S n i) := by
  induction i with
  | zero => simp [Discrete.cum, S.cdf_lo]
  | succ i ih => rw [Discrete.cum, Finset.sum_range_succ, ← Discrete.cum, ih, sellerMass]; ring

/-- The buyer's masses strictly between the indices `j` and `N` telescope. -/
theorem sum_buyerMass_Ioo {N j : ℕ} (hj : j < N) :
    B.cdf (gridPoint S n (N + 1)) - B.cdf (gridPoint S n (j + 2)) =
      Discrete.tail N (buyerMass S B n) j := by
  induction N, hj using Nat.le_induction with
  | base => simp [Discrete.tail, Finset.Ioo_add_one_right_eq_Ioc]
  | succ N hN ih =>
    rw [Discrete.tail, ← Finset.Ico_add_one_left_eq_Ioo, Finset.sum_Ico_succ_top (show j + 1 ≤ N from hN), Finset.Ico_add_one_left_eq_Ioo,
      ← Discrete.tail, ← ih, buyerMass]
    ring

/-- The discrete tail of the buyer is his survival function at the grid point, once the grid
covers his values.

Proof sketch. Unfold `Discrete.tail` and `buyerMass`.  Induction on `N` from `j + 1`
(`Nat.le_induction`), or: `Ioo j N = Ico (j + 1) N`, `Finset.sum_Ico_eq_sum_range`, and
`Finset.sum_range_sub` for `k ↦ B.cdf (gridPoint S n (j + 2 + k))`; the sum is
`B.cdf (gridPoint S n (N + 1)) - B.cdf (gridPoint S n (j + 2))`, and the first term is `1` by
`B.cdf_of_hi_le hN`. -/
theorem tail_buyerMass {N j : ℕ} (hj : j < N) (hN : B.hi ≤ gridPoint S n (N + 1)) :
    Discrete.tail N (buyerMass S B n) j = 1 - B.cdf (gridPoint S n (j + 2)) := by
  rw [← sum_buyerMass_Ioo S B n hj, B.cdf_of_hi_le hN]

variable {n}

/-- The mass of the seller's cell.

Proof sketch. `MeasureTheory.measureReal_congr (sellerCell_ae_eq S hn i)` and
`S.law_real_Ioc (monotone_gridPoint S n (Nat.le_succ i))`. -/
theorem law_real_sellerCell (hn : 0 < n) (i : ℕ) :
    S.law.real (sellerCell S n i) = sellerMass S n i := by
  rw [measureReal_congr (sellerCell_ae_eq S hn i),
    S.law_real_Ioc (monotone_gridPoint S n (Nat.le_succ i)), sellerMass]

/-- The mass of the buyer's cell `j ≥ 1`.

Proof sketch. `MeasureTheory.measureReal_congr (buyerCell_ae_eq S B hn hj)` and
`B.law_real_Ioc (monotone_gridPoint S n (Nat.le_succ (j + 1)))`. -/
theorem law_real_buyerCell (hn : 0 < n) {j : ℕ} (hj : 1 ≤ j) :
    B.law.real (buyerCell S n j) = buyerMass S B n j := by
  rw [measureReal_congr (buyerCell_ae_eq S B hn hj),
    B.law_real_Ioc (monotone_gridPoint S n (Nat.le_succ (j + 1))), buyerMass]

/-- The seller's first `n` cells have positive mass.

Proof sketch. `sub_pos.2` of `S.strictMonoOn_cdf` applied to `gridPoint S n i <
gridPoint S n (i + 1)` (`strictMono_gridPoint S hn`), both in `Icc S.lo S.hi` by
`gridPoint_mem_Icc S hn` (`i ≤ n`, `i + 1 ≤ n`). -/
theorem sellerMass_pos (hn : 0 < n) {i : ℕ} (hi : i < n) : 0 < sellerMass S n i := by
  exact sub_pos.2 (S.strictMonoOn_cdf (gridPoint_mem_Icc S hn hi.le)
    (gridPoint_mem_Icc S hn hi) (strictMono_gridPoint S hn (Nat.lt_succ_self i)))

/-- The seller's cells from the `n`-th on have no mass.

Proof sketch. Both grid points are at least `S.hi` (`hi_le_gridPoint S hn`), so both values of
the distribution function are `1` (`S.cdf_of_hi_le`); `sub_self`. -/
theorem sellerMass_eq_zero (hn : 0 < n) {i : ℕ} (hi : n ≤ i) : sellerMass S n i = 0 := by
  rw [sellerMass, S.cdf_of_hi_le (hi_le_gridPoint S hn (hi.trans (Nat.le_succ i))),
    S.cdf_of_hi_le (hi_le_gridPoint S hn hi), sub_self]

/-- The seller's masses have finite support.

Proof sketch. The support is contained in `↑(Finset.range n)`: if `sellerMass S n i ≠ 0` then
`i < n` by `sellerMass_eq_zero` (contrapositive).  `Set.Finite.subset (Finset.finite_toSet _)`. -/
theorem finite_support_sellerMass (hn : 0 < n) : (Function.support (sellerMass S n)).Finite := by
  refine (Finset.range n).finite_toSet.subset fun i hi => ?_
  simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hi ⊢
  by_contra h
  exact hi (sellerMass_eq_zero S hn (not_lt.1 h))

end BilateralTrade

end Auctions
