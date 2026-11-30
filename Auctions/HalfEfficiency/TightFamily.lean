/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Auctions.Analysis.PositivePartSq

/-!
# The functions of the tight family

Real-variable calculus for the family of distributions showing that the constant `1 / 2` in the
bound `secondBest ≥ firstBest / 2` cannot be improved.  With parameters `0 < a < 1`, `0 < η` and
`0 < d ≤ 1`, put

* `tightPhi a η s = (η / (η + 1 - s)) ^ a`, a distribution function on `(-∞, 1]` whose virtual
  cost at the multiplier `a` is constant: `s + a * Φ s / Φ' s = 1 + η`;
* `tightCdf a η d s = Φ s - Φ 0 * (max (d - s) 0 / d) ^ 2`, which removes the mass `Φ 0` that `Φ`
  leaves at and below `0` and spreads it over `[0, d]` with a triangular density;
* `tightPdf a η d s = a * Φ s / (η + 1 - s) + Φ 0 * (2 * max (d - s) 0 / d ^ 2)`, its derivative.

The extremal family of Liu, Qin, Ren and Wang (arXiv:2606.03849, the upper-bound construction)
is `Φ` with an atom of
mass `Φ 0` at `0`; a distribution with an atom is not a `ValueDistribution`, so the atom is
smeared here.  The square of the positive part keeps the density continuous
(`hasDerivAt_sq_max_sub_zero`).

## Main statements

* `BilateralTrade.hasDerivAt_tightPhi`, `BilateralTrade.hasDerivAt_tightCdf`.
* `BilateralTrade.continuousOn_tightPdf`, `BilateralTrade.tightPdf_pos`,
  `BilateralTrade.integral_tightPdf`, `BilateralTrade.integral_tightPdf_one`: `tightPdf` is a
  continuous positive density on `[0, 1]` with distribution function `tightCdf`.

The estimates of `Φ` used for the two benchmarks are in `Auctions.HalfEfficiency.TightEstimates`.
-/

open MeasureTheory Set

namespace Auctions

namespace BilateralTrade

/-- The function `Φ s = (η / (η + 1 - s)) ^ a`. -/
noncomputable def tightPhi (a η s : ℝ) : ℝ :=
  (η / (η + 1 - s)) ^ a

/-- The distribution function of the tight seller: `Φ` minus the smeared atom. -/
noncomputable def tightCdf (a η d s : ℝ) : ℝ :=
  tightPhi a η s - tightPhi a η 0 * (max (d - s) 0 / d) ^ 2

/-- The density of the tight seller. -/
noncomputable def tightPdf (a η d s : ℝ) : ℝ :=
  a * tightPhi a η s / (η + 1 - s) + tightPhi a η 0 * (2 * max (d - s) 0 / d ^ 2)

variable {a η d s t : ℝ}

theorem tightPhi_pos (hη : 0 < η) (hs : s < η + 1) : 0 < tightPhi a η s :=
  Real.rpow_pos_of_pos (div_pos hη (by linarith)) a

theorem tightPhi_one (hη : 0 < η) : tightPhi a η 1 = 1 := by
  simp [tightPhi, hη.ne']

theorem tightPhi_one_sub (a η t : ℝ) : tightPhi a η (1 - t) = (η / (η + t)) ^ a := by
  rw [tightPhi]; congr 2; ring

theorem tightCdf_of_le (hs : d ≤ s) : tightCdf a η d s = tightPhi a η s := by
  simp [tightCdf, max_eq_right (sub_nonpos.mpr hs)]

theorem tightPdf_of_le (hs : d ≤ s) :
    tightPdf a η d s = a * tightPhi a η s / (η + 1 - s) := by
  simp [tightPdf, max_eq_right (sub_nonpos.mpr hs)]

theorem tightCdf_zero (hd : 0 < d) : tightCdf a η d 0 = 0 := by
  simp [tightCdf, max_eq_left hd.le, hd.ne']

/-- The derivative of `Φ`.

Proof sketch.  The inner function `s ↦ η / (η + 1 - s)` has derivative `η / (η + 1 - s) ^ 2` at
`s` (`HasDerivAt.div` of `hasDerivAt_const` and `(hasDerivAt_id s).const_sub (η + 1)`, or
`HasDerivAt.inv`; `η + 1 - s ≠ 0`).  Compose with `Real.hasDerivAt_rpow_const (Or.inl h)` where
`h : η / (η + 1 - s) ≠ 0` (`HasDerivAt.rpow_const`), giving
`a * (η / (η + 1 - s)) ^ (a - 1) * (η / (η + 1 - s) ^ 2)`.  Rewrite the power with
`Real.rpow_sub_one h a` and simplify with `field_simp`. -/
theorem hasDerivAt_tightPhi (hη : 0 < η) (hs : s < η + 1) :
    HasDerivAt (tightPhi a η) (a * tightPhi a η s / (η + 1 - s)) s := by
  have hne : η + 1 - s ≠ 0 := by linarith
  have hpos : 0 < η / (η + 1 - s) := div_pos hη (by linarith)
  have h1 : HasDerivAt (fun x => η / (η + 1 - x)) (η / (η + 1 - s) ^ 2) s := by
    convert (hasDerivAt_const s η).div ((hasDerivAt_id s).const_sub (η + 1)) hne using 1
    · rfl
    · simp
  convert h1.rpow_const (p := a) (Or.inl hpos.ne') using 1
  · rfl
  · rw [tightPhi, Real.rpow_sub_one hpos.ne']
    field_simp

theorem continuousOn_tightPhi (hη : 0 < η) : ContinuousOn (tightPhi a η) (Iio (η + 1)) :=
  fun _ hs => (hasDerivAt_tightPhi hη hs).continuousAt.continuousWithinAt

/-- The derivative of `tightCdf` is `tightPdf`.

Proof sketch.  Unfold `tightCdf` and `tightPdf`.  Write `(max (d - s) 0 / d) ^ 2` as
`(max (d - s) 0) ^ 2 / d ^ 2` (`div_pow`).  Then `(hasDerivAt_tightPhi hη hs).sub
(((hasDerivAt_sq_max_sub_zero d s).div_const (d ^ 2)).const_mul (tightPhi a η 0))` has derivative
`a * Φ s / (η + 1 - s) - Φ 0 * (-(2 * max (d - s) 0) / d ^ 2)`; `convert` and `ring`.  (No
assumption on `d`: for `d = 0` both correction terms vanish.) -/
theorem hasDerivAt_tightCdf (hη : 0 < η) (hs : s < η + 1) :
    HasDerivAt (tightCdf a η d) (tightPdf a η d s) s := by
  have h := (hasDerivAt_tightPhi (a := a) hη hs).sub
    (((hasDerivAt_sq_max_sub_zero d s).div_const (d ^ 2)).const_mul (tightPhi a η 0))
  have hfun : tightCdf a η d = fun s => tightPhi a η s -
      tightPhi a η 0 * ((max (d - s) 0) ^ 2 / d ^ 2) := by
    funext x; simp [tightCdf, div_pow]
  rw [hfun]
  convert h using 1
  simp only [tightPdf]; ring

/-- The density is continuous on `[0, 1]`.

Proof sketch.  Unfold `tightPdf`.  On `Icc 0 1 ⊆ Iio (η + 1)` the function `tightPhi a η` is
continuous (`(continuousOn_tightPhi hη).mono`), and `s ↦ η + 1 - s` is continuous and nonzero
there, so the first term is continuous (`ContinuousOn.div`, `ContinuousOn.mul`,
`continuousOn_const`).  The second term is continuous everywhere
(`(continuous_const.sub continuous_id).max continuous_const`, `Continuous.div_const`,
`Continuous.mul`, `Continuous.continuousOn`). -/
theorem continuousOn_tightPdf (hη : 0 < η) : ContinuousOn (tightPdf a η d) (Icc 0 1) := by
  have hsub : Icc (0 : ℝ) 1 ⊆ Iio (η + 1) := fun x hx => by simp only [mem_Iio]; linarith [hx.2]
  have h1 : ContinuousOn (fun s => a * tightPhi a η s / (η + 1 - s)) (Icc 0 1) :=
    (continuousOn_const.mul ((continuousOn_tightPhi hη).mono hsub)).div
      (continuousOn_const.sub continuousOn_id) fun x hx => by linarith [hx.2]
  have h2 : Continuous fun s => tightPhi a η 0 * (2 * max (d - s) 0 / d ^ 2) :=
    continuous_const.mul
      ((continuous_const.mul ((continuous_const.sub continuous_id).max continuous_const)).div_const _)
  exact h1.add h2.continuousOn

/-- The density is positive on `[0, 1]`.

Proof sketch.  The first term is positive: `0 < a`, `tightPhi_pos hη _` and `0 < η + 1 - s`
(`div_pos`, `mul_pos`).  The second is nonnegative: `(tightPhi_pos hη _).le` at `0`,
`le_max_right`, `sq_nonneg` (`mul_nonneg`, `div_nonneg`).  `add_pos_of_pos_of_nonneg`. -/
theorem tightPdf_pos (ha : 0 < a) (hη : 0 < η) (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < tightPdf a η d s := by
  have hs1 : s < η + 1 := by linarith [hs.2]
  refine add_pos_of_pos_of_nonneg ?_ ?_
  · exact div_pos (mul_pos ha (tightPhi_pos hη hs1)) (by linarith)
  · exact mul_nonneg (tightPhi_pos hη (by linarith)).le
      (div_nonneg (mul_nonneg zero_le_two (le_max_right _ _)) (sq_nonneg _))

/-- The distribution function is the integral of the density.

Proof sketch.  `intervalIntegral.integral_eq_sub_of_hasDerivAt`: for `x ∈ uIcc 0 s = Icc 0 s`
(`Set.uIcc_of_le hs.1`), `x ≤ 1 < η + 1` and `hasDerivAt_tightCdf hη _` applies; the density is
interval integrable because it is continuous on `Icc 0 1 ⊇ uIcc 0 s`
(`(continuousOn_tightPdf hη).mono`, `ContinuousOn.intervalIntegrable`).  This gives
`tightCdf a η d s - tightCdf a η d 0`, and `tightCdf_zero hd`, `sub_zero` finish. -/
theorem integral_tightPdf (hη : 0 < η) (hd : 0 < d) (hs : s ∈ Icc (0 : ℝ) 1) :
    ∫ x in (0 : ℝ)..s, tightPdf a η d x = tightCdf a η d s := by
  have hu : uIcc 0 s = Icc 0 s := uIcc_of_le hs.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := tightCdf a η d), tightCdf_zero hd,
    sub_zero]
  · intro x hx
    rw [hu] at hx
    exact hasDerivAt_tightCdf hη (by linarith [hx.2, hs.2])
  · refine ((continuousOn_tightPdf hη).mono ?_).intervalIntegrable
    rw [hu]
    exact Icc_subset_Icc_right hs.2

/-- The density integrates to one. -/
theorem integral_tightPdf_one (hη : 0 < η) (hd : 0 < d) (hd1 : d ≤ 1) :
    ∫ x in (0 : ℝ)..1, tightPdf a η d x = 1 := by
  rw [integral_tightPdf hη hd (right_mem_Icc.mpr zero_le_one), tightCdf_of_le hd1,
    tightPhi_one hη]

end BilateralTrade

end Auctions
