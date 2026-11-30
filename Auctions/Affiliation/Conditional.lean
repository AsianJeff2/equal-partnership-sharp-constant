/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Affiliation.Density

/-!
# Conditional distribution of the highest rival signal

For a `SignalDensity` `h`, the conditional distribution function and density of the highest
rival signal `Y` given the own signal `X = x` are
`h.condCdf x y = G(y | x) = cum x y / marginal x` and
`h.condPdf x y = g(y | x) = pdf x y / marginal x`.
The reverse hazard rate is `h.revHazard x y = g(y | x) / G(y | x) = pdf x y / cum x y`, and
`h.diagHazard t = h.revHazard t t` is its value on the diagonal, the coefficient of the
differential equation for the first-price equilibrium strategy.  The marginal density of the
own signal is `h.marginalPdf x = marginal x / mass`.

Conventions at the boundary: `h.revHazard x 0 = 0` and `h.diagHazard 0 = 0` (division by
zero), although the reverse hazard rate is not integrable there
(`SignalDensity.integral_revHazard`); statements about it are made on `(0, hi]`.

## Main statements

* `SignalDensity.integral_condPdf`, `SignalDensity.hasDerivAt_condCdf`,
  `SignalDensity.condCdf_hi`: `G(· | x)` is a distribution function on `[0, hi]` with density
  `g(· | x)`.
* `SignalDensity.revHazard_eq_div`: the reverse hazard rate is `g / G`.
* `SignalDensity.integral_revHazard`: its integral is the increment of `log (cum x ·)`.
* `SignalDensity.integral_marginalPdf`: the marginal density integrates to one.
-/

open Set Function MeasureTheory intervalIntegral

namespace Auctions

namespace SignalDensity

variable (h : SignalDensity) {x y t : ℝ}

/-- The conditional distribution function `G(y | x)` of the highest rival signal given the own
signal `x`. -/
noncomputable def condCdf (x y : ℝ) : ℝ := h.cum x y / h.marginal x

/-- The conditional density `g(y | x)` of the highest rival signal given the own signal `x`. -/
noncomputable def condPdf (x y : ℝ) : ℝ := h.pdf x y / h.marginal x

/-- The reverse hazard rate `g(y | x) / G(y | x)`, written without the normalization. -/
noncomputable def revHazard (x y : ℝ) : ℝ := h.pdf x y / h.cum x y

/-- The reverse hazard rate on the diagonal, `g(t | t) / G(t | t)`. -/
noncomputable def diagHazard (t : ℝ) : ℝ := h.revHazard t t

/-- The total mass `∫ x in 0..hi, marginal x` of the density. -/
noncomputable def mass : ℝ := ∫ x in (0:ℝ)..h.hi, h.marginal x

/-- The marginal density of the own signal. -/
noncomputable def marginalPdf (x : ℝ) : ℝ := h.marginal x / h.mass

/-! ### The conditional distribution function and density -/

@[simp] theorem condCdf_zero (x : ℝ) : h.condCdf x 0 = 0 := by simp [condCdf]

theorem condCdf_hi (hx : x ∈ Icc 0 h.hi) : h.condCdf x h.hi = 1 :=
  div_self (h.marginal_pos hx).ne'

theorem condCdf_nonneg (hx : x ∈ Icc 0 h.hi) (hy : y ∈ Icc 0 h.hi) : 0 ≤ h.condCdf x y :=
  div_nonneg (h.cum_nonneg hx hy) (h.marginal_pos hx).le

theorem condCdf_pos (hx : x ∈ Icc 0 h.hi) (hy : y ∈ Ioc 0 h.hi) : 0 < h.condCdf x y :=
  div_pos (h.cum_pos hx hy) (h.marginal_pos hx)

theorem monotoneOn_condCdf (hx : x ∈ Icc 0 h.hi) : MonotoneOn (h.condCdf x) (Icc 0 h.hi) :=
  fun _ hy _ hy' hyy => div_le_div_of_nonneg_right
    ((h.strictMonoOn_cum hx).monotoneOn hy hy' hyy) (h.marginal_pos hx).le

theorem condCdf_le_one (hx : x ∈ Icc 0 h.hi) (hy : y ∈ Icc 0 h.hi) : h.condCdf x y ≤ 1 :=
  (h.monotoneOn_condCdf hx hy ⟨h.hi_pos.le, le_rfl⟩ hy.2).trans_eq (h.condCdf_hi hx)

theorem condPdf_nonneg (hx : x ∈ Icc 0 h.hi) (hy : y ∈ Icc 0 h.hi) : 0 ≤ h.condPdf x y :=
  div_nonneg (h.pdf_nonneg hx hy) (h.marginal_pos hx).le

theorem condPdf_pos (hx : x ∈ Icc 0 h.hi) (hy : y ∈ Ioc 0 h.hi) : 0 < h.condPdf x y :=
  div_pos (h.pdf_pos x hx y hy) (h.marginal_pos hx)

theorem continuousOn_condPdf (hx : x ∈ Icc 0 h.hi) :
    ContinuousOn (h.condPdf x) (Icc 0 h.hi) :=
  (h.continuousOn_pdf_right hx).div_const _

/-- The conditional density integrates to the conditional distribution function. -/
theorem integral_condPdf (x y : ℝ) : ∫ t in (0:ℝ)..y, h.condPdf x t = h.condCdf x y := by
  simp [condPdf, condCdf, cum, intervalIntegral.integral_div]

theorem integral_condPdf_hi (hx : x ∈ Icc 0 h.hi) : ∫ t in (0:ℝ)..h.hi, h.condPdf x t = 1 := by
  rw [integral_condPdf, h.condCdf_hi hx]

theorem hasDerivAt_condCdf (hx : x ∈ Icc 0 h.hi) (hy : y ∈ Ioo 0 h.hi) :
    HasDerivAt (h.condCdf x) (h.condPdf x y) y :=
  (h.hasDerivAt_cum hx hy).div_const _

/-! ### The reverse hazard rate -/

@[simp] theorem revHazard_zero (x : ℝ) : h.revHazard x 0 = 0 := by simp [revHazard]

@[simp] theorem diagHazard_zero : h.diagHazard 0 = 0 := by simp [diagHazard]

/-- The reverse hazard rate is the conditional density over the conditional distribution
function. -/
theorem revHazard_eq_div (hx : x ∈ Icc 0 h.hi) (y : ℝ) :
    h.revHazard x y = h.condPdf x y / h.condCdf x y :=
  (div_div_div_cancel_right₀ (h.marginal_pos hx).ne' _ _).symm

theorem revHazard_pos (hx : x ∈ Icc 0 h.hi) (hy : y ∈ Ioc 0 h.hi) : 0 < h.revHazard x y :=
  div_pos (h.pdf_pos x hx y hy) (h.cum_pos hx hy)

theorem diagHazard_pos (ht : t ∈ Ioc 0 h.hi) : 0 < h.diagHazard t :=
  h.revHazard_pos (Ioc_subset_Icc_self ht) ht

/-- The reverse hazard rate of a type is continuous on `(0, hi]`. -/
theorem continuousOn_revHazard (hx : x ∈ Icc 0 h.hi) :
    ContinuousOn (h.revHazard x) (Ioc 0 h.hi) :=
  ((h.continuousOn_pdf_right hx).mono Ioc_subset_Icc_self).div
    ((h.continuousOn_cum hx).mono Ioc_subset_Icc_self) fun _ ht => (h.cum_pos hx ht).ne'

/-- The reverse hazard rate is the logarithmic derivative of the partial integral:
`∫ t in y..z, g(t | x) / G(t | x) = log (cum x z) - log (cum x y)` for `0 < y ≤ z ≤ hi`.  In
particular the reverse hazard rate is not integrable at `0`, where `cum x y → 0`. -/
theorem integral_revHazard (hx : x ∈ Icc 0 h.hi) {z : ℝ} (hy : 0 < y) (hyz : y ≤ z)
    (hz : z ≤ h.hi) :
    ∫ t in y..z, h.revHazard x t = Real.log (h.cum x z) - Real.log (h.cum x y) := by
  have hsub : Icc y z ⊆ Ioc 0 h.hi := fun t ht => ⟨hy.trans_le ht.1, ht.2.trans hz⟩
  refine integral_eq_sub_of_hasDerivAt_of_le (f := fun t => Real.log (h.cum x t)) hyz ?_ ?_ ?_
  · exact ((h.continuousOn_cum hx).mono (hsub.trans Ioc_subset_Icc_self)).log
      fun t ht => (h.cum_pos hx (hsub ht)).ne'
  · intro t ht
    have ht' : t ∈ Ioo 0 h.hi := ⟨hy.trans ht.1, ht.2.trans_le hz⟩
    exact (h.hasDerivAt_cum hx ht').log (h.cum_pos hx (Ioo_subset_Ioc_self ht')).ne'
  · exact ((h.continuousOn_revHazard hx).mono (by rwa [uIcc_of_le hyz])).intervalIntegrable

/-! ### The marginal density of the own signal -/

/-- The total mass is positive.  Proof: `intervalIntegral_pos_of_pos_on` with
`continuousOn_marginal` (`ContinuousOn.intervalIntegrable`, `uIcc_of_le`), `marginal_pos` and
`hi_pos`. -/
theorem mass_pos : 0 < h.mass :=
  intervalIntegral_pos_of_pos_on
    (h.continuousOn_marginal.mono (by rw [uIcc_of_le h.hi_pos.le])).intervalIntegrable
    (fun _ hx => h.marginal_pos (Ioo_subset_Icc_self hx)) h.hi_pos

theorem marginalPdf_pos (hx : x ∈ Icc 0 h.hi) : 0 < h.marginalPdf x :=
  div_pos (h.marginal_pos hx) h.mass_pos

theorem continuousOn_marginalPdf : ContinuousOn h.marginalPdf (Icc 0 h.hi) :=
  h.continuousOn_marginal.div_const _

/-- The marginal density integrates to one. -/
theorem integral_marginalPdf : ∫ x in (0:ℝ)..h.hi, h.marginalPdf x = 1 := by
  simp only [marginalPdf, intervalIntegral.integral_div]
  exact div_self h.mass_pos.ne'

end SignalDensity

end Auctions
