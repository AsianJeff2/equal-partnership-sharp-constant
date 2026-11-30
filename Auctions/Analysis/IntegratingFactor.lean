/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib

/-!
# The integrating factor of a singular linear differential equation

Let `s` be continuous and nonnegative on `(0, w]` and not integrable at `0` (in the application
`s t = g(t|t) / G(t|t)` is the reverse hazard rate of an affiliated density on the diagonal).
The function `integratingFactor s x y = exp (-∫ t in y..x, s t)` is Krishna's `L(y | x)`: as a
function of `y` it is continuous and increasing on `(0, x]`, equals `1` at `y = x`, and has
derivative `s y * integratingFactor s x y`.  The lemmas below assume that it tends to `0` as
`y → 0` from the right, that is, that `∫ t in y..w, s t → ∞`; then it is a distribution function
on `[0, x]` with no atom at `0`, whose density `s y * integratingFactor s x y` is integrable
although `s` is not.  A sufficient condition is `c / t ≤ s t` for some `c > 0`
(`tendsto_integratingFactor_of_div_le`).

## Main definitions

* `Auctions.integratingFactor s x y = exp (-∫ t in y..x, s t)`.
* `Auctions.integratingFactorExt s w`: the same function of `y`, set to `0` for `y ≤ 0`.

## Main statements

* `Auctions.hasDerivAt_integratingFactor`, `Auctions.tendsto_integratingFactor_of_div_le`,
  `Auctions.continuousOn_integratingFactorExt`
* `Auctions.integrableOn_mul_integratingFactor`, `Auctions.integral_mul_integratingFactor`:
  the density is integrable on `(0, w]` and its integral over `(0, x]` is the factor at `x`.
* `Auctions.integratingFactor_eq_div`: `L(y | x) = L(y | w) / L(x | w)`.

The value `integratingFactor s x 0` is not meaningful (the integral inside is that of a function
which is not integrable, hence `0` by convention); statements avoid it.
-/

open Set MeasureTheory intervalIntegral Filter Topology

namespace Auctions

/-- Krishna's `L(y | x) = exp (-∫ t in y..x, s t)`, the integrating factor of the equation
`b' = (φ - b) * s`. -/
noncomputable def integratingFactor (s : ℝ → ℝ) (x y : ℝ) : ℝ := Real.exp (-∫ t in y..x, s t)

variable {w c : ℝ} {s : ℝ → ℝ}

theorem integratingFactor_pos (s : ℝ → ℝ) (x y : ℝ) : 0 < integratingFactor s x y :=
  Real.exp_pos _

@[simp] theorem integratingFactor_self (s : ℝ → ℝ) (x : ℝ) : integratingFactor s x x = 1 := by
  simp [integratingFactor]

/-- A function continuous on `(0, w]` is interval integrable between two points of `(0, w]`. -/
theorem intervalIntegrable_of_continuousOn_Ioc (hs : ContinuousOn s (Ioc 0 w)) {y z : ℝ} (hy : y ∈
    Ioc 0 w)
    (hz : z ∈ Ioc 0 w) : IntervalIntegrable s volume y z :=
  (hs.mono (fun t ht => by
    rcases le_total y z with h | h
    · rw [uIcc_of_le h] at ht; exact ⟨hy.1.trans_le ht.1, ht.2.trans hz.2⟩
    · rw [uIcc_of_ge h] at ht; exact ⟨hz.1.trans_le ht.1, ht.2.trans hy.2⟩)).intervalIntegrable

/-- The derivative of `L(· | w)` at `y ∈ (0, w)` is `s y * L(y | w)`
(`intervalIntegral.integral_hasDerivAt_left`, `HasDerivAt.exp`). -/
theorem hasDerivAt_integratingFactor (hs : ContinuousOn s (Ioc 0 w)) {y : ℝ} (hy : y ∈ Ioo 0 w) :
    HasDerivAt (integratingFactor s w) (s y * integratingFactor s w y) y := by
  have hw : w ∈ Ioc 0 w := ⟨hy.1.trans hy.2, le_rfl⟩
  have hso : ContinuousOn s (Ioo 0 w) := hs.mono Ioo_subset_Ioc_self
  have h1 : HasDerivAt (fun u => ∫ t in u..w, s t) (-s y) y :=
    integral_hasDerivAt_left (intervalIntegrable_of_continuousOn_Ioc hs (Ioo_subset_Ioc_self hy) hw)
      (hso.stronglyMeasurableAtFilter isOpen_Ioo y hy) (hso.continuousAt (Ioo_mem_nhds hy.1 hy.2))
  have h2 := (h1.neg).exp
  simp only [neg_neg] at h2
  rw [mul_comm]
  exact h2

/-- If `c / t ≤ s t` on `(0, w]` then `L(y | w) ≤ exp (c * (log y - log w)) = (y / w) ^ c`
(`integral_inv_of_pos`, `intervalIntegral.integral_mono_on`). -/
theorem integratingFactor_le (hs : ContinuousOn s (Ioc 0 w)) (hsc : ∀ t ∈ Ioc 0 w, c / t ≤ s t)
    {y : ℝ} (hy : y ∈ Ioc 0 w) : integratingFactor s w y ≤ Real.exp (c * (Real.log y - Real.log w))
        := by
  have hw : w ∈ Ioc 0 w := ⟨hy.1.trans_le hy.2, le_rfl⟩
  have h1 : ∫ t in y..w, c * t⁻¹ = c * Real.log (w / y) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hy.1 hw.1]
  have h2 : (∫ t in y..w, c * t⁻¹) ≤ ∫ t in y..w, s t := by
    refine integral_mono_on hy.2 ?_ (intervalIntegrable_of_continuousOn_Ioc hs hy hw) ?_
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hy.2]
      exact continuousOn_const.mul (continuousOn_inv₀.mono fun t ht => (hy.1.trans_le ht.1).ne')
    · intro t ht
      simpa [div_eq_mul_inv] using hsc t ⟨hy.1.trans_le ht.1, ht.2⟩
  rw [integratingFactor, Real.exp_le_exp]
  rw [h1, Real.log_div hw.1.ne' hy.1.ne'] at h2
  linarith

/-- If `c / t ≤ s t` on `(0, w]` for some `c > 0`, then `L(y | w) → 0` as `y → 0` from the
right: the factor is a distribution function with no atom at `0`. -/
theorem tendsto_integratingFactor_of_div_le (hw : 0 < w) (hs : ContinuousOn s (Ioc 0 w))
    (hc : 0 < c) (hsc : ∀ t ∈ Ioc 0 w, c / t ≤ s t) :
    Tendsto (integratingFactor s w) (𝓝[>] 0) (𝓝 0) := by
  have hlog : Tendsto Real.log (𝓝[>] 0) atBot :=
    Real.tendsto_log_nhdsNE_zero.mono_left (nhdsWithin_mono _ fun y hy => ne_of_gt hy)
  have h1 : Tendsto (fun y => Real.exp (c * (Real.log y - Real.log w))) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atBot hc (tendsto_atBot_add_const_right _ _ hlog))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · exact Eventually.of_forall fun y => (Real.exp_pos _).le
  · filter_upwards [Ioc_mem_nhdsGT hw] with y hy using integratingFactor_le hs hsc hy

/-- `L(· | w)` is continuous on `(0, w]`. -/
theorem continuousOn_integratingFactor (hs : ContinuousOn s (Ioc 0 w)) : ContinuousOn
    (integratingFactor s w) (Ioc 0 w) := by
  intro y hy
  have hy2 : (0:ℝ) < y / 2 := half_pos hy.1
  have hsub : Icc (y / 2) w ⊆ Ioc 0 w := fun t ht => ⟨hy2.trans_le ht.1, ht.2⟩
  have hle : y / 2 ≤ w := (half_le_self hy.1.le).trans hy.2
  have h1 : ContinuousOn (fun u => ∫ t in u..w, s t) (Icc (y / 2) w) := by
    have := continuousOn_primitive_interval_left (μ := volume) (f := s) (a := y / 2) (b := w)
      (by rw [uIcc_of_le hle]; exact (hs.mono hsub).integrableOn_Icc)
    rwa [uIcc_of_le hle] at this
  have h2 : ContinuousOn (integratingFactor s w) (Icc (y / 2) w) := (h1.neg).rexp
  refine (h2 y ⟨(half_le_self hy.1.le), hy.2⟩).mono_of_mem_nhdsWithin ?_
  exact mem_nhdsWithin.2 ⟨Ioi (y / 2), isOpen_Ioi, half_lt_self hy.1, fun z hz => ⟨hz.1.le, hz.2.2⟩⟩

/-- `L(· | w)` extended by `0` to `y ≤ 0`; it is continuous on `[0, w]`
(`continuousOn_integratingFactorExt`). -/
noncomputable def integratingFactorExt (s : ℝ → ℝ) (w y : ℝ) : ℝ := if y ≤ 0 then 0 else
    integratingFactor s w y

theorem integratingFactorExt_of_pos {y : ℝ} (hy : 0 < y) : integratingFactorExt s w y =
    integratingFactor s w y := by simp [integratingFactorExt, not_le.mpr hy]

@[simp] theorem integratingFactorExt_zero : integratingFactorExt s w 0 = 0 := by
  simp [integratingFactorExt]

/-- If `L(y | w) → 0` as `y → 0` from the right, the extension by zero is continuous on
`[0, w]`. -/
theorem continuousOn_integratingFactorExt (hw : 0 < w) (hs : ContinuousOn s (Ioc 0 w))
    (hlim : Tendsto (integratingFactor s w) (𝓝[>] 0) (𝓝 0)) :
    ContinuousOn (integratingFactorExt s w) (Icc 0 w) := by
  intro y hy
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · have : Tendsto (integratingFactorExt s w) (𝓝[>] 0) (𝓝 (integratingFactorExt s w 0)) := by
      have h0 : integratingFactorExt s w 0 = 0 := by simp [integratingFactorExt]
      rw [h0]
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      simp [integratingFactorExt, not_le.mpr hy]
    rw [ContinuousWithinAt, ← Ioc_union_left hw.le, nhdsWithin_union, nhdsWithin_singleton]
    refine Tendsto.sup ?_ (tendsto_pure_nhds _ _)
    exact this.mono_left (nhdsWithin_mono _ Ioc_subset_Ioi_self)
  · have h1 : ContinuousWithinAt (integratingFactor s w) (Ioc 0 w) y :=
      continuousOn_integratingFactor hs y ⟨hy0, hy.2⟩
    have h2 : ContinuousWithinAt (integratingFactorExt s w) (Ioc 0 w) y :=
      h1.congr (fun z hz => integratingFactorExt_of_pos hz.1) (integratingFactorExt_of_pos hy0)
    refine h2.mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, hy0, fun z hz => ⟨hz.1, hz.2.2⟩⟩

theorem hasDerivAt_integratingFactorExt (hs : ContinuousOn s (Ioc 0 w)) {y : ℝ} (hy : y ∈ Ioo 0 w) :
    HasDerivAt (integratingFactorExt s w) (s y * integratingFactor s w y) y :=
  (hasDerivAt_integratingFactor hs hy).congr_of_eventuallyEq <| by
    filter_upwards [Ioi_mem_nhds hy.1] with z hz using integratingFactorExt_of_pos hz

/-- The density `s y * L(y | w)` of the integrating factor is integrable on `(0, w]`, although
`s` is not: it is the nonnegative derivative of a function continuous on `[0, w]`
(`intervalIntegral.integrableOn_deriv_of_nonneg`). -/
theorem integrableOn_mul_integratingFactor (hw : 0 < w) (hs : ContinuousOn s (Ioc 0 w))
    (hs0 : ∀ t ∈ Ioc 0 w, 0 ≤ s t) (hlim : Tendsto (integratingFactor s w) (𝓝[>] 0) (𝓝 0)) :
    IntegrableOn (fun y => s y * integratingFactor s w y) (Ioc 0 w) := by
  refine integrableOn_deriv_of_nonneg (continuousOn_integratingFactorExt hw hs hlim)
    (fun y hy => hasDerivAt_integratingFactorExt hs hy) fun y hy => ?_
  exact mul_nonneg (hs0 y (Ioo_subset_Ioc_self hy)) (Real.exp_pos _).le

/-- `∫ y in 0..x, s y * L(y | w) = L(x | w)`: the fundamental theorem of calculus up to the
singular endpoint (`intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`). -/
theorem integral_mul_integratingFactor (hw : 0 < w) (hs : ContinuousOn s (Ioc 0 w))
    (hs0 : ∀ t ∈ Ioc 0 w, 0 ≤ s t) (hlim : Tendsto (integratingFactor s w) (𝓝[>] 0) (𝓝 0))
    {x : ℝ} (hx : x ∈ Ioc 0 w) :
    ∫ y in (0:ℝ)..x, s y * integratingFactor s w y = integratingFactor s w x := by
  have h := integral_eq_sub_of_hasDerivAt_of_le hx.1.le
    ((continuousOn_integratingFactorExt hw hs hlim).mono (Icc_subset_Icc_right hx.2))
    (fun y hy => hasDerivAt_integratingFactorExt hs ⟨hy.1, hy.2.trans_le hx.2⟩)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le).2
      ((integrableOn_mul_integratingFactor hw hs hs0 hlim).mono_set (Ioc_subset_Ioc_right hx.2)))
  rw [h, integratingFactorExt_of_pos hx.1]; simp [integratingFactorExt]

/-- `L(y | x) = L(y | w) / L(x | w)` for `x, y ∈ (0, w]`
(`intervalIntegral.integral_add_adjacent_intervals`, `Real.exp_sub`). -/
theorem integratingFactor_eq_div (hs : ContinuousOn s (Ioc 0 w)) {y x : ℝ} (hy : y ∈ Ioc 0 w)
    (hx : x ∈ Ioc 0 w) :
    integratingFactor s x y = integratingFactor s w y / integratingFactor s w x := by
  have hw : w ∈ Ioc 0 w := ⟨hx.1.trans_le hx.2, le_rfl⟩
  have h := integral_add_adjacent_intervals (intervalIntegrable_of_continuousOn_Ioc hs hy hx)
    (intervalIntegrable_of_continuousOn_Ioc hs hx hw)
  simp only [integratingFactor]
  rw [← Real.exp_sub]
  congr 1
  linarith

/-- The density of `L(· | x)` integrates to `1` over `(0, x]`: `L(· | x)` is a distribution
function on `[0, x]`.  Proof: `integratingFactor_eq_div` under the integral
(`intervalIntegral.integral_congr_ae'`, the point `0` has measure zero), then
`integral_mul_integratingFactor` and `div_self`. -/
theorem integral_mul_integratingFactor_self (hw : 0 < w) (hs : ContinuousOn s (Ioc 0 w))
    (hs0 : ∀ t ∈ Ioc 0 w, 0 ≤ s t) (hlim : Tendsto (integratingFactor s w) (𝓝[>] 0) (𝓝 0))
    {x : ℝ} (hx : x ∈ Ioc 0 w) :
    ∫ y in (0:ℝ)..x, s y * integratingFactor s x y = 1 := by
  have hcongr : ∫ y in (0:ℝ)..x, s y * integratingFactor s x y =
      ∫ y in (0:ℝ)..x, s y * integratingFactor s w y / integratingFactor s w x := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun y hy => ?_)
    rw [uIoc_of_le hx.1.le] at hy
    rw [integratingFactor_eq_div hs ⟨hy.1, hy.2.trans hx.2⟩ hx, mul_div_assoc]
  rw [hcongr, intervalIntegral.integral_div, integral_mul_integratingFactor hw hs hs0 hlim hx,
    div_self (integratingFactor_pos _ _ _).ne']

end Auctions
