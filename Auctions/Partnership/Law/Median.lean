/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Law.Quantile

/-!
# Medians of a value law and the lower-half selector

A point `a` is a median of the law `L` when `P(v < a) ≤ 1/2 ≤ P(v ≤ a)`.  Every law has a
median, and medians lie in the interval of the law.

The lower-half selector of `L` at a median `a` is `1` below `a`, `0` above `a`, and at `a` the
fraction of the atom that completes the mass below `a` to exactly one half.  Its expectation is
`1/2`; the file computes its expectation on half-lines.  Atoms and gaps are allowed.

## Main definitions

* `ValueLaw.IsMedian`, `ValueLaw.atomWeight`, `ValueLaw.lowerSel`.

## Main statements

* `ValueLaw.exists_isMedian`, `ValueLaw.IsMedian.mem_Icc`.
* `ValueLaw.integral_lowerSel`, `ValueLaw.integral_lowerSel_mul_ite_le`,
  `ValueLaw.integral_lowerSel_mul_ite_lt`.
* `ValueLaw.cdfLeft_ae_eq_cdf`, `ValueLaw.integral_ite_lt_mul_ite_le`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace ValueLaw

variable (L : ValueLaw) {a z : ℝ}

/-- The point `a` is a median of the law: `P(v < a) ≤ 1/2 ≤ P(v ≤ a)`. -/
def IsMedian (a : ℝ) : Prop :=
  L.cdfLeft a ≤ 1 / 2 ∧ 1 / 2 ≤ L.cdf a

/-- Every law has a median: the least point at which twice the distribution function reaches
one. -/
theorem exists_isMedian : ∃ a, L.IsMedian a := by
  have h1 := LawTwoPartner.one_le_cdf_add_cdf_quantilePoint L L
  have h2 := LawTwoPartner.cdfLeft_add_cdfLeft_quantilePoint_le_one L L
  exact ⟨LawTwoPartner.quantilePoint L L, by linarith, by linarith⟩

variable {L}

theorem IsMedian.half_le_cdf (h : L.IsMedian a) (hz : a ≤ z) : 1 / 2 ≤ L.cdf z :=
  h.2.trans (L.monotone_cdf hz)

theorem IsMedian.cdf_le_half (h : L.IsMedian a) (hz : z < a) : L.cdf z ≤ 1 / 2 :=
  (L.cdf_le_cdfLeft hz).trans h.1

theorem IsMedian.cdfLeft_le_half (h : L.IsMedian a) (hz : z ≤ a) : L.cdfLeft z ≤ 1 / 2 :=
  (L.monotone_cdfLeft hz).trans h.1

theorem IsMedian.half_le_cdfLeft (h : L.IsMedian a) (hz : a < z) : 1 / 2 ≤ L.cdfLeft z :=
  h.2.trans (L.cdf_le_cdfLeft hz)

/-- A median lies in the interval of the law. -/
theorem IsMedian.mem_Icc (h : L.IsMedian a) : a ∈ Icc L.lo L.hi := by
  constructor
  · by_contra hlt
    have h0 := L.cdf_of_lt_lo (not_le.1 hlt)
    have h2 := h.2
    linarith
  · by_contra hlt
    have h1 := L.cdf_le_cdfLeft (not_le.1 hlt)
    rw [L.cdf_of_hi_le le_rfl] at h1
    have h2 := h.1
    linarith

/-- A common median of two laws is a common quantile at the share `1/2`. -/
theorem IsMedian.isCommonQuantile {L₀ L₁ : ValueLaw} (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian a) :
    LawTwoPartner.IsCommonQuantile (1 / 2) L₀ L₁ a :=
  ⟨h₁.1, h₁.2, by have := h₀.1; linarith, by have := h₀.2; linarith⟩

variable (L)

/-- The fraction of the atom at `a` that completes the mass strictly below `a` to one half:
`(1/2 - P(v < a)) / P(v = a)`, and `0` when there is no atom at `a`. -/
noncomputable def atomWeight (a : ℝ) : ℝ :=
  (1 / 2 - L.cdfLeft a) / (L.cdf a - L.cdfLeft a)

/-- The lower-half selector at `a`: `1` below `a`, `atomWeight a` at `a`, `0` above `a`. -/
noncomputable def lowerSel (a : ℝ) (s : ℝ) : ℝ :=
  if s < a then 1 else if s = a then L.atomWeight a else 0

variable {L}

/-- At a median the atom weight is in `[0, 1]`.

Proof sketch.  Unfold `atomWeight`.  `div_nonneg` with `h.1` and `L.cdfLeft_le_cdf a`.  For the
upper bound, if `L.cdf a - L.cdfLeft a = 0` the quotient is `0` (`div_zero`); otherwise
`div_le_one` (the denominator is positive) and `h.2`. -/
theorem IsMedian.atomWeight_mem (h : L.IsMedian a) : L.atomWeight a ∈ Icc (0 : ℝ) 1 := by
  unfold atomWeight
  have h1 := h.1
  have h2 := h.2
  have h3 := L.cdfLeft_le_cdf a
  refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
  rcases h3.lt_or_eq with hlt | heq
  · rw [div_le_one (by linarith)]
    linarith
  · rw [heq, sub_self, div_zero]
    exact zero_le_one

theorem IsMedian.lowerSel_mem (h : L.IsMedian a) (s : ℝ) : L.lowerSel a s ∈ Icc (0 : ℝ) 1 := by
  unfold lowerSel
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact h.atomWeight_mem
  · exact ⟨le_rfl, zero_le_one⟩

variable (L) in
theorem measurable_lowerSel (a : ℝ) : Measurable (L.lowerSel a) :=
  Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite (measurableSet_singleton a) measurable_const measurable_const)

theorem lowerSel_of_lt {s : ℝ} (hs : s < a) : L.lowerSel a s = 1 := by
  simp [lowerSel, hs]

theorem lowerSel_of_gt {s : ℝ} (hs : a < s) : L.lowerSel a s = 0 := by
  simp [lowerSel, not_lt.2 hs.le, hs.ne']

/-- The selector is nonincreasing at a median. -/
theorem IsMedian.antitone_lowerSel (h : L.IsMedian a) : Antitone (L.lowerSel a) := by
  intro s t hst
  rcases lt_trichotomy t a with ht | ht | ht
  · rw [lowerSel_of_lt ht, lowerSel_of_lt (hst.trans_lt ht)]
  · rcases hst.lt_or_eq with hs | hs
    · rw [lowerSel_of_lt (hs.trans_eq ht)]
      exact (h.lowerSel_mem t).2
    · rw [hs]
  · rw [lowerSel_of_gt ht]
    exact (h.lowerSel_mem s).1

/-- At a median the selector has expectation one half.

Proof sketch.  Pointwise
`lowerSel a s = (Iio a).indicator 1 s + atomWeight a * ({a} : Set ℝ).indicator 1 s`
(`lt_trichotomy`), so the integral is `L.cdfLeft a + atomWeight a * L.law.real {a}`
(`integral_add`, `integral_indicator_one`/`integral_indicator`, `integral_const_mul`), and
`L.law.real {a} = L.cdf a - L.cdfLeft a` (`Iic a = Iio a ∪ {a}`, `measureReal_union`).  If the
atom has mass `0` then `L.cdfLeft a = L.cdf a = 1/2` by `h`; otherwise `div_mul_cancel₀`. -/
theorem IsMedian.integral_lowerSel (h : L.IsMedian a) : ∫ s, L.lowerSel a s ∂L.law = 1 / 2 := by
  have hpt : L.lowerSel a = fun s => (if s < a then (1 : ℝ) else 0) +
      L.atomWeight a * ((if s ≤ a then (1 : ℝ) else 0) - (if s < a then 1 else 0)) := by
    funext s
    rcases lt_trichotomy s a with hs | hs | hs
    · simp [lowerSel, hs, hs.le]
    · simp [lowerSel, hs]
    · simp [lowerSel, not_lt.2 hs.le, hs.ne', not_le.2 hs]
  have hi : Integrable (fun s => L.atomWeight a *
      ((if s ≤ a then (1 : ℝ) else 0) - (if s < a then 1 else 0))) L.law :=
    ((L.integrable_ite_le a).sub (L.integrable_ite_lt a)).const_mul _
  rw [hpt, integral_add (L.integrable_ite_lt a) hi, integral_const_mul, integral_sub (L.integrable_ite_le a) (L.integrable_ite_lt a),
    L.integral_ite_le, L.integral_ite_lt]
  unfold atomWeight
  have h1 := h.1
  have h2 := h.2
  rcases (L.cdfLeft_le_cdf a).lt_or_eq with hlt | heq
  · rw [div_mul_cancel₀ _ (by linarith)]
    ring
  · rw [heq, sub_self, mul_zero, add_zero]
    rw [heq] at h1
    linarith

/-- The expectation of the selector on `{s ≤ z}`: `P(s ≤ z)` for `z < a`, one half for `a ≤ z`.

Proof sketch.  If `z < a`, the integrand is `if s ≤ z then 1 else 0` (`s ≤ z < a` gives
`lowerSel a s = 1`); `ValueLaw.integral_ite_le`.  If `a ≤ z`, the integrand is `lowerSel a s`
(for `z < s` both sides are `0` by `lowerSel_of_gt`); `IsMedian.integral_lowerSel`. -/
theorem IsMedian.integral_lowerSel_mul_ite_le (h : L.IsMedian a) (z : ℝ) :
    ∫ s, L.lowerSel a s * (if s ≤ z then (1 : ℝ) else 0) ∂L.law =
      if z < a then L.cdf z else 1 / 2 := by
  split_ifs with hz
  · rw [← L.integral_ite_le z]
    congr 1
    funext s
    by_cases hs : s ≤ z
    · simp [hs, lowerSel_of_lt (hs.trans_lt hz)]
    · simp [hs]
  · rw [← h.integral_lowerSel]
    congr 1
    funext s
    by_cases hs : s ≤ z
    · simp [hs]
    · rw [lowerSel_of_gt ((not_lt.1 hz).trans_lt (not_le.1 hs))]
      simp

/-- The expectation of the selector on `{s < z}`: `P(s < z)` for `z ≤ a`, one half for `a < z`.

Proof sketch.  As `integral_lowerSel_mul_ite_le`, with `ValueLaw.integral_ite_lt`: for `z ≤ a`
and `s < z` the selector is `1`; for `a < z` and `z ≤ s` it is `0`. -/
theorem IsMedian.integral_lowerSel_mul_ite_lt (h : L.IsMedian a) (z : ℝ) :
    ∫ s, L.lowerSel a s * (if s < z then (1 : ℝ) else 0) ∂L.law =
      if z ≤ a then L.cdfLeft z else 1 / 2 := by
  split_ifs with hz
  · rw [← L.integral_ite_lt z]
    congr 1
    funext s
    by_cases hs : s < z
    · simp [hs, lowerSel_of_lt (hs.trans_le hz)]
    · simp [hs]
  · rw [← h.integral_lowerSel]
    congr 1
    funext s
    by_cases hs : s < z
    · simp [hs]
    · rw [lowerSel_of_gt ((not_le.1 hz).trans_le (not_lt.1 hs))]
      simp

variable (L)

/-- The left limit of the distribution function equals the distribution function at Lebesgue
almost every point.

Proof sketch.  At a point `u` where `L.cdf` is continuous, `L.tendsto_cdf_nhdsLT u` and
`tendsto_nhds_unique` (the continuous limit along `𝓝[<] u`) give `L.cdfLeft u = L.cdf u`.  The
set of discontinuities of the monotone `L.cdf` is countable
(`Monotone.countable_not_continuousAt`), hence Lebesgue-null (`Set.Countable.measure_zero`);
`ae_iff` and `measure_mono_null`. -/
theorem cdfLeft_ae_eq_cdf : L.cdfLeft =ᵐ[volume] L.cdf := by
  filter_upwards [L.monotone_cdf.countable_not_continuousAt.ae_notMem volume] with u hu
  have hc : ContinuousAt L.cdf u := by
    by_contra hn
    exact hu hn
  exact tendsto_nhds_unique (L.tendsto_cdf_nhdsLT u)
    (hc.tendsto.mono_left nhdsWithin_le_nhds)

/-- The probability of `{u < s ≤ w}` is `cdf w - cdf u` for `u < w` and `0` otherwise.

Proof sketch.  The integrand is the indicator of `Ioc u w`.  If `u < w`,
`Iic w = Iic u ∪ Ioc u w` disjointly, so `law.real (Ioc u w) = cdf w - cdf u`
(`measureReal_union`, or `integral_ite_le` twice after writing the product as a difference of
two indicators).  Otherwise `Ioc u w = ∅` and the integrand vanishes. -/
theorem integral_ite_lt_mul_ite_le (u w : ℝ) :
    ∫ s, (if u < s then (1 : ℝ) else 0) * (if s ≤ w then 1 else 0) ∂L.law =
      if u < w then L.cdf w - L.cdf u else 0 := by
  split_ifs with huw
  · rw [← L.integral_ite_le w, ← L.integral_ite_le u,
      ← integral_sub (L.integrable_ite_le w) (L.integrable_ite_le u)]
    congr 1
    funext s
    by_cases h1 : u < s
    · have h3 : ¬ s ≤ u := not_le.2 h1
      by_cases h2 : s ≤ w <;> simp [h1, h2, h3]
    · have h3 : s ≤ u := le_of_not_gt h1
      have h2 : s ≤ w := h3.trans huw.le
      simp [h1, h2, h3]
  · have : (fun s : ℝ => (if u < s then (1 : ℝ) else 0) * (if s ≤ w then 1 else 0)) =
        fun _ => 0 := by
      funext s
      by_cases h1 : u < s
      · have : ¬ s ≤ w := fun h2 => huw (h1.trans_le h2)
        simp [h1, this]
      · simp [h1]
    rw [this, integral_zero]

/-- Sanity check: below the median the selector is `1`, above it `0`, and at the median it is
the atom weight. -/
example (s : ℝ) :
    (s < a → L.lowerSel a s = 1) ∧ (a < s → L.lowerSel a s = 0) ∧
      L.lowerSel a a = L.atomWeight a :=
  ⟨fun h => lowerSel_of_lt h, fun h => lowerSel_of_gt h, by simp [lowerSel]⟩

end ValueLaw

end Auctions
