/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Probability.ValueDistribution

/-!
# The distribution of the highest of several independent valuations: calculus

For a value distribution `F` and a number `m` of independent draws, the highest draw has
distribution function `F.maxCdf m u = F.cdf u ^ m` and density
`F.maxPdf m u = m * F.cdf u ^ (m - 1) * F.pdf u`.  This file contains the one-variable calculus
of these two functions; the link with product measures is in
`Auctions.Probability.MaxExpectation`.

## Main statements

* `ValueDistribution.hasDerivAt_maxCdf`: `maxPdf m` is the derivative of `maxCdf m`.
* `ValueDistribution.integral_maxPdf`: `∫ u in s..t, maxPdf m u = maxCdf m t - maxCdf m s`.
* `ValueDistribution.integral_id_mul_maxPdf` (integration by parts):
  `∫ u in s..hi, u * maxPdf m u = hi - s * maxCdf m s - ∫ u in s..hi, maxCdf m u`.
* `ValueDistribution.integral_cdf_mul_id_mul_maxPdf`:
  `∫ u in lo..hi, cdf u * u * maxPdf m u = m / (m + 1) * (hi - ∫ u in lo..hi, maxCdf (m + 1) u)`.
-/

open MeasureTheory Set

namespace Auctions

namespace ValueDistribution

variable (F : ValueDistribution)

/-- The distribution function of the highest of `m` independent valuations. -/
noncomputable def maxCdf (m : ℕ) (u : ℝ) : ℝ :=
  F.cdf u ^ m

/-- The density of the highest of `m` independent valuations. -/
noncomputable def maxPdf (m : ℕ) (u : ℝ) : ℝ :=
  m * F.cdf u ^ (m - 1) * F.pdf u

@[simp]
theorem maxCdf_zero (u : ℝ) : F.maxCdf 0 u = 1 := by
  simp [maxCdf]

@[simp]
theorem maxCdf_one (u : ℝ) : F.maxCdf 1 u = F.cdf u := by
  simp [maxCdf]

@[simp]
theorem maxPdf_zero (u : ℝ) : F.maxPdf 0 u = 0 := by
  simp [maxPdf]

@[simp]
theorem maxPdf_one (u : ℝ) : F.maxPdf 1 u = F.pdf u := by
  simp [maxPdf]

theorem maxCdf_lo {m : ℕ} (hm : m ≠ 0) : F.maxCdf m F.lo = 0 := by
  simp [maxCdf, hm]

@[simp]
theorem maxCdf_hi (m : ℕ) : F.maxCdf m F.hi = 1 := by
  simp [maxCdf]

theorem maxCdf_nonneg (m : ℕ) (u : ℝ) : 0 ≤ F.maxCdf m u :=
  pow_nonneg (F.cdf_nonneg u) m

theorem maxCdf_le_one (m : ℕ) (u : ℝ) : F.maxCdf m u ≤ 1 :=
  pow_le_one₀ (F.cdf_nonneg u) (F.cdf_le_one u)

theorem monotone_maxCdf (m : ℕ) : Monotone (F.maxCdf m) := fun _ _ h =>
  pow_le_pow_left₀ (F.cdf_nonneg _) (F.monotone_cdf h) m

theorem maxPdf_nonneg (m : ℕ) {u : ℝ} (hu : u ∈ Icc F.lo F.hi) : 0 ≤ F.maxPdf m u :=
  mul_nonneg (mul_nonneg m.cast_nonneg (pow_nonneg (F.cdf_nonneg u) _)) (F.pdf_pos u hu).le

theorem maxCdf_succ (m : ℕ) (u : ℝ) : F.maxCdf (m + 1) u = F.maxCdf m u * F.cdf u :=
  pow_succ _ _

/-- The highest of `m ≥ 1` valuations has a strictly increasing distribution function on the
interval. -/
theorem strictMonoOn_maxCdf {m : ℕ} (hm : m ≠ 0) : StrictMonoOn (F.maxCdf m) (Icc F.lo F.hi) :=
  fun _ hs _ ht h => pow_lt_pow_left₀ (F.strictMonoOn_cdf hs ht h) (F.cdf_nonneg _) hm

theorem continuousOn_maxCdf (m : ℕ) : ContinuousOn (F.maxCdf m) (Icc F.lo F.hi) :=
  F.continuousOn_cdf.pow m

theorem continuousOn_maxPdf (m : ℕ) : ContinuousOn (F.maxPdf m) (Icc F.lo F.hi) :=
  (continuousOn_const.mul (F.continuousOn_cdf.pow _)).mul F.continuousOn_pdf

theorem intervalIntegrable_maxCdf (m : ℕ) (s t : ℝ) : IntervalIntegrable (F.maxCdf m) volume s t :=
  (F.monotone_maxCdf m).intervalIntegrable

/-- The level `r ∈ [0, 1]` is attained by the distribution function of the highest of `m ≥ 1`
valuations. -/
theorem exists_maxCdf_eq {m : ℕ} (hm : m ≠ 0) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ∃ u ∈ Icc F.lo F.hi, F.maxCdf m u = r := by
  have h := intermediate_value_Icc F.lo_le_hi (F.continuousOn_maxCdf m)
  rw [F.maxCdf_lo hm, F.maxCdf_hi] at h
  exact h hr

/-- In the interior of the interval, `maxPdf m` is the derivative of `maxCdf m`.

Proof sketch. `(F.hasDerivAt_cdf hu).pow m` (`HasDerivAt.pow`) has derivative
`m * F.cdf u ^ (m - 1) * F.pdf u`, which is `F.maxPdf m u` by definition. -/
theorem hasDerivAt_maxCdf (m : ℕ) {u : ℝ} (hu : u ∈ Ioo F.lo F.hi) :
    HasDerivAt (F.maxCdf m) (F.maxPdf m u) u := by
  exact (F.hasDerivAt_cdf hu).pow m

/-- Multiplying the density of the highest of `m` valuations by the distribution function
gives a multiple of the density of the highest of `m + 1` valuations.

Proof sketch. Unfold `maxPdf`.  For `m = 0` both sides vanish.  For `m = k + 1`,
`Nat.add_sub_cancel`, `pow_succ`, `Nat.cast_add_one` and `field_simp`; `ring`. -/
theorem cdf_mul_maxPdf (m : ℕ) (u : ℝ) :
    F.cdf u * F.maxPdf m u = (m : ℝ) / (m + 1) * F.maxPdf (m + 1) u := by
  cases m with
  | zero => simp
  | succ k =>
    simp only [maxPdf, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp
    ring

/-- The fundamental theorem of calculus for the highest of `m` valuations, for ordered
endpoints. -/
theorem integral_maxPdf_of_le (m : ℕ) {s t : ℝ} (hs : s ∈ Icc F.lo F.hi) (ht : t ∈ Icc F.lo F.hi)
    (hst : s ≤ t) : ∫ u in s..t, F.maxPdf m u = F.maxCdf m t - F.maxCdf m s := by
  have hsub : Icc s t ⊆ Icc F.lo F.hi := Icc_subset_Icc hs.1 ht.2
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
    ((F.continuousOn_maxCdf m).mono hsub)
    (fun x hx => F.hasDerivAt_maxCdf m ⟨hs.1.trans_lt hx.1, hx.2.trans_le ht.2⟩)
    (((F.continuousOn_maxPdf m).mono hsub).intervalIntegrable_of_Icc hst)

/-- The fundamental theorem of calculus for the highest of `m` valuations.

Proof sketch. Assume `s ≤ t` (otherwise use `intervalIntegral.integral_symm`).  Apply
`intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le` on `[s, t]` with `continuousOn_maxCdf`
(restricted by `Icc_subset_Icc hs.1 ht.2`), `hasDerivAt_maxCdf` on `Ioo s t ⊆ Ioo F.lo F.hi`,
and interval integrability of the density from `continuousOn_maxPdf`
(`ContinuousOn.intervalIntegrable_of_Icc`). -/
theorem integral_maxPdf (m : ℕ) {s t : ℝ} (hs : s ∈ Icc F.lo F.hi) (ht : t ∈ Icc F.lo F.hi) :
    ∫ u in s..t, F.maxPdf m u = F.maxCdf m t - F.maxCdf m s := by
  rcases le_total s t with hst | hts
  · exact F.integral_maxPdf_of_le m hs ht hst
  · rw [intervalIntegral.integral_symm, F.integral_maxPdf_of_le m ht hs hts, neg_sub]

/-- Integration by parts for the expectation of the highest of `m` valuations above a level.

Proof sketch. `intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right` on `[s, hi]`
with `u = id`, `u' = 1`, `v = F.maxCdf m`, `v' = F.maxPdf m`: continuity from
`continuousOn_id` and `continuousOn_maxCdf` (`Set.uIcc_of_le hs.2`), derivatives from
`hasDerivAt_id` and `hasDerivAt_maxCdf` (`HasDerivAt.hasDerivWithinAt`, on
`Ioo s F.hi ⊆ Ioo F.lo F.hi`), integrability from `intervalIntegrable_const` and
`continuousOn_maxPdf`.  The boundary term is `F.hi * 1 - s * F.maxCdf m s` (`maxCdf_hi`), and
`one_mul` in the remaining integral. -/
theorem integral_id_mul_maxPdf (m : ℕ) {s : ℝ} (hs : s ∈ Icc F.lo F.hi) :
    ∫ u in s..F.hi, u * F.maxPdf m u =
      F.hi - s * F.maxCdf m s - ∫ u in s..F.hi, F.maxCdf m u := by
  have hsub : Icc s F.hi ⊆ Icc F.lo F.hi := Icc_subset_Icc hs.1 le_rfl
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
    (u := id) (u' := fun _ => (1 : ℝ)) (v := F.maxCdf m) (v' := F.maxPdf m) (a := s) (b := F.hi)
    continuousOn_id ((F.continuousOn_maxCdf m).mono (by rw [uIcc_of_le hs.2]; exact hsub))
    (fun x _ => (hasDerivAt_id x).hasDerivWithinAt)
    (fun x hx => by
      rw [min_eq_left hs.2, max_eq_right hs.2] at hx
      exact (F.hasDerivAt_maxCdf m ⟨hs.1.trans_lt hx.1, hx.2⟩).hasDerivWithinAt)
    intervalIntegrable_const
    (((F.continuousOn_maxPdf m).mono hsub).intervalIntegrable_of_Icc hs.2)
  simpa [maxCdf_hi] using h

/-- The expectation of the highest of `m + 1` valuations, written against the density of the
highest of `m` valuations.

Proof sketch. By `cdf_mul_maxPdf` the integrand is
`m / (m + 1) * (u * F.maxPdf (m + 1) u)` (`mul_left_comm`); pull the constant out with
`intervalIntegral.integral_const_mul` and apply `integral_id_mul_maxPdf` at `s = F.lo`, where
`F.maxCdf (m + 1) F.lo = 0` (`maxCdf_lo`). -/
theorem integral_cdf_mul_id_mul_maxPdf (m : ℕ) :
    ∫ u in F.lo..F.hi, F.cdf u * u * F.maxPdf m u =
      (m : ℝ) / (m + 1) * (F.hi - ∫ u in F.lo..F.hi, F.maxCdf (m + 1) u) := by
  have h : ∀ u, F.cdf u * u * F.maxPdf m u = (m : ℝ) / (m + 1) * (u * F.maxPdf (m + 1) u) := by
    intro u
    rw [mul_right_comm, F.cdf_mul_maxPdf]
    ring
  simp_rw [h, intervalIntegral.integral_const_mul, F.integral_id_mul_maxPdf (m + 1) F.lo_mem_Icc,
    F.maxCdf_lo (Nat.succ_ne_zero m), mul_zero, sub_zero]

/-- The probability that one further valuation exceeds the highest of `m` valuations.

Proof sketch. By `cdf_mul_maxPdf` and `intervalIntegral.integral_const_mul` the integral is
`m / (m + 1) * ∫ u in F.lo..F.hi, F.maxPdf (m + 1) u`, and the last integral is
`1 - 0` by `integral_maxPdf`, `maxCdf_hi` and `maxCdf_lo`. -/
theorem integral_cdf_mul_maxPdf (m : ℕ) :
    ∫ u in F.lo..F.hi, F.cdf u * F.maxPdf m u = (m : ℝ) / (m + 1) := by
  simp_rw [F.cdf_mul_maxPdf, intervalIntegral.integral_const_mul,
    F.integral_maxPdf (m + 1) F.lo_mem_Icc F.hi_mem_Icc, maxCdf_hi,
    F.maxCdf_lo (Nat.succ_ne_zero m), sub_zero, mul_one]

/-- The integral of a monotone function minus its value at the left endpoint is nonnegative,
whatever the order of the endpoints.

Proof sketch. If `v ≤ t`, `intervalIntegral.integral_nonneg` with `F.monotone_maxCdf m`.  If
`t ≤ v`, rewrite with `intervalIntegral.integral_symm`; the integrand is nonpositive on
`[t, v]`, so the integral over `t..v` is nonpositive (`intervalIntegral.integral_nonneg` for the
negated integrand, `intervalIntegral.integral_neg`). -/
theorem integral_maxCdf_sub_nonneg (m : ℕ) (v t : ℝ) :
    0 ≤ ∫ u in v..t, (F.maxCdf m u - F.maxCdf m v) := by
  rcases le_total v t with hvt | htv
  · exact intervalIntegral.integral_nonneg hvt fun u hu => sub_nonneg.2 (F.monotone_maxCdf m hu.1)
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg htv fun u hu =>
      neg_nonneg.2 (sub_nonpos.2 (F.monotone_maxCdf m hu.2))

/-- The highest of `m + 1` valuations is larger in expectation than the highest of `m`: the
integral of `maxCdf m - maxCdf (m + 1)` over the interval is positive.

Proof sketch. The integrand `F.maxCdf m u * (1 - F.cdf u)` is continuous on the interval
(`continuousOn_maxCdf`, `F.continuousOn_cdf`), hence interval integrable, and positive on
`Ioo F.lo F.hi` (`cdf_pos`, `cdf_lt_one`, `pow_pos`).  Conclude with
`intervalIntegral.intervalIntegral_pos_of_pos_on` and `F.lo_lt_hi`. -/
theorem integral_maxCdf_mul_one_sub_cdf_pos (m : ℕ) :
    0 < ∫ u in F.lo..F.hi, F.maxCdf m u * (1 - F.cdf u) := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun u hu => ?_) F.lo_lt_hi
  · exact ((F.continuousOn_maxCdf m).mul (continuousOn_const.sub F.continuousOn_cdf)
      ).intervalIntegrable_of_Icc F.lo_le_hi
  · exact mul_pos (pow_pos (F.cdf_pos ⟨hu.1, hu.2.le⟩) m)
      (sub_pos.2 (F.cdf_lt_one ⟨hu.1.le, hu.2⟩))

end ValueDistribution

end Auctions
