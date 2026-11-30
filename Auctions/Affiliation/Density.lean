/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Affiliation.LogSupermodular
import Auctions.Analysis.ParametricPrimitive

/-!
# Joint densities of a signal and the highest rival signal

A `SignalDensity` is a continuous function `pdf` on a square `[0, hi]²`, positive wherever the
rival signal is positive: the joint density, up to a positive constant, of a bidder's own signal
`X` and the highest rival signal `Y` (Krishna, *Auction Theory*, Chapter 6; Milgrom and Weber,
1982).  The density is not required to integrate to one: every conditional object below is
invariant under scaling.  It may vanish on the edge `y = 0`, as the density of the highest of
two or more rival signals does (three independent uniform bidders give `pdf x y = 2 * y`); it
is nonnegative there by continuity (`SignalDensity.pdf_nonneg`).

Affiliation is a predicate, not a field, so that each theorem shows whether it uses it:
`h.IsAffiliated` says that `pdf` is log-supermodular on the square, equivalently totally
positive of order two (`SignalDensity.isAffiliated_iff`).  Independent signals are the case
`h.IsProduct`.

All calculus is done with the unnormalized partial integral `h.cum x y = ∫ t in 0..y, pdf x t`
and `h.marginal x = h.cum x hi`; the conditional distribution function and density are the
quotients `h.condCdf x y = G(y | x)` and `h.condPdf x y = g(y | x)`
(`Auctions.Affiliation.Conditional`).  Functions are total on `ℝ`; their values outside the
square are not meaningful and no statement uses them.

## Main definitions

* `Auctions.SignalDensity`, `SignalDensity.IsAffiliated`, `SignalDensity.IsStrictlyAffiliated`,
  `SignalDensity.IsProduct`, `SignalDensity.IsSymmetric`
* `SignalDensity.cum`, `SignalDensity.marginal`

## Main statements

* `SignalDensity.cum_pos`, `SignalDensity.hasDerivAt_cum`, `SignalDensity.continuousOn_cum`
* `SignalDensity.continuousOn_cum_uncurry`, `SignalDensity.continuousOn_cum_diag`,
  `SignalDensity.continuousOn_marginal`: joint continuity, through the rectangle lemma.
* `SignalDensity.isAffiliated_of_tp2On`: affiliation may be checked where the rival signal is
  positive.
-/

open Set Function MeasureTheory intervalIntegral

namespace Auctions

/-- A continuous joint density (up to a positive constant) of a bidder's own signal and the
highest rival signal on the square `[0, hi]²`, positive wherever the rival signal is positive. -/
structure SignalDensity where
  /-- The highest signal `w`; signals lie in `[0, hi]`. -/
  hi : ℝ
  hi_pos : 0 < hi
  /-- The joint density `h x y` of the own signal `x` and the highest rival signal `y`. -/
  pdf : ℝ → ℝ → ℝ
  continuousOn_pdf : ContinuousOn (uncurry pdf) (Icc 0 hi ×ˢ Icc 0 hi)
  pdf_pos : ∀ x ∈ Icc 0 hi, ∀ y ∈ Ioc 0 hi, 0 < pdf x y

namespace SignalDensity

variable (h : SignalDensity) {x x' y y' a b : ℝ}

/-- The signals are affiliated: the density is log-supermodular on the square. -/
def IsAffiliated : Prop := LogSupermodularOn (uncurry h.pdf) (Icc 0 h.hi ×ˢ Icc 0 h.hi)

/-- The signals are strictly affiliated: the density is strictly totally positive of order
two where the rival signal is positive.  (On the edge `y = 0` the density may vanish, and then
no strict inequality can hold there.) -/
def IsStrictlyAffiliated : Prop := StrictTP2On h.pdf (Icc 0 h.hi) (Ioc 0 h.hi)

/-- The signals are independent: on the square the density is a product `α x * β y`. -/
def IsProduct : Prop :=
  ∃ α β : ℝ → ℝ, ∀ x ∈ Icc 0 h.hi, ∀ y ∈ Icc 0 h.hi, h.pdf x y = α x * β y

/-- The density is symmetric in the two signals.  With two bidders, `Y` is the rival's signal
and this says that the two bidders are in the same position: each faces the conditional law
`G(· | x)` of the other's signal. -/
def IsSymmetric : Prop := ∀ x ∈ Icc 0 h.hi, ∀ y ∈ Icc 0 h.hi, h.pdf x y = h.pdf y x

variable {h}

theorem isAffiliated_iff : h.IsAffiliated ↔ TP2On h.pdf (Icc 0 h.hi) (Icc 0 h.hi) :=
  logSupermodularOn_uncurry_iff_tp2On

/-- Affiliation in the form used in proofs: `h x y' * h x' y ≤ h x y * h x' y'` for `x ≤ x'`
and `y ≤ y'` in the square. -/
theorem IsAffiliated.tp2 (haff : h.IsAffiliated) (hx : x ∈ Icc 0 h.hi) (hx' : x' ∈ Icc 0 h.hi)
    (hy : y ∈ Icc 0 h.hi) (hy' : y' ∈ Icc 0 h.hi) (hxx : x ≤ x') (hyy : y ≤ y') :
    h.pdf x y' * h.pdf x' y ≤ h.pdf x y * h.pdf x' y' :=
  isAffiliated_iff.1 haff x hx x' hx' y hy y' hy' hxx hyy

/-- Independent signals are affiliated.  Proof: `isAffiliated_iff`; on the square the density
is `α x * β y`, for which the TP2 inequality is an equality (`tp2On_mul`, or rewrite the four
values and `ring_nf`). -/
theorem IsProduct.isAffiliated (hp : h.IsProduct) : h.IsAffiliated := by
  obtain ⟨α, β, hαβ⟩ := hp
  refine isAffiliated_iff.2 fun x hx x' hx' y hy y' hy' hxx hyy => ?_
  rw [hαβ x hx y' hy', hαβ x' hx' y hy, hαβ x hx y hy, hαβ x' hx' y' hy']
  exact tp2On_mul α β univ univ x trivial x' trivial y trivial y' trivial hxx hyy

variable (h)

/-! ### Continuity of the density in each variable -/

theorem continuousOn_pdf_right (hx : x ∈ Icc 0 h.hi) : ContinuousOn (h.pdf x) (Icc 0 h.hi) :=
  h.continuousOn_pdf.comp (f := fun y : ℝ => (x, y)) (by fun_prop) fun _ hy => ⟨hx, hy⟩

theorem continuousOn_pdf_left (hy : y ∈ Icc 0 h.hi) :
    ContinuousOn (fun x => h.pdf x y) (Icc 0 h.hi) :=
  h.continuousOn_pdf.comp (f := fun x : ℝ => (x, y)) (by fun_prop) fun _ hx => ⟨hx, hy⟩

theorem continuousOn_pdf_diag : ContinuousOn (fun t => h.pdf t t) (Icc 0 h.hi) :=
  h.continuousOn_pdf.comp (f := fun t : ℝ => (t, t)) (by fun_prop) fun _ ht => ⟨ht, ht⟩

theorem intervalIntegrable_pdf (hx : x ∈ Icc 0 h.hi) (ha : a ∈ Icc 0 h.hi)
    (hb : b ∈ Icc 0 h.hi) : IntervalIntegrable (h.pdf x) volume a b :=
  ((h.continuousOn_pdf_right hx).mono (uIcc_subset_Icc ha hb)).intervalIntegrable

/-- The density is nonnegative on the square: it is positive for `y > 0`, and `0` is a limit
point of `(0, hi]`. -/
theorem pdf_nonneg (hx : x ∈ Icc 0 h.hi) (hy : y ∈ Icc 0 h.hi) : 0 ≤ h.pdf x y := by
  rcases hy.1.eq_or_lt with rfl | hy0
  · have h0 : (0:ℝ) ∈ closure (Ioc 0 h.hi) := by
      rw [closure_Ioc h.hi_pos.ne]; exact ⟨le_rfl, h.hi_pos.le⟩
    exact ContinuousWithinAt.closure_le h0 continuousWithinAt_const
      ((h.continuousOn_pdf_right hx 0 ⟨le_rfl, h.hi_pos.le⟩).mono Ioc_subset_Icc_self)
      fun t ht => (h.pdf_pos x hx t ht).le
  · exact (h.pdf_pos x hx y ⟨hy0, hy.2⟩).le

variable {h} in
/-- Affiliation may be checked where the rival signal is positive: if the density is TP2 on
`[0, hi] × (0, hi]` then it is TP2 on the square.  Only the case `y = 0 < y'` is new: there the
inequality holds on `(0, y']` and passes to the limit point `0` by continuity. -/
theorem isAffiliated_of_tp2On (htp : TP2On h.pdf (Icc 0 h.hi) (Ioc 0 h.hi)) : h.IsAffiliated := by
  refine isAffiliated_iff.2 fun x hx x' hx' y hy y' hy' hxx hyy => ?_
  rcases hy.1.eq_or_lt with rfl | hy0
  · rcases hy'.1.eq_or_lt with rfl | hy0'
    · exact le_rfl
    · have h0 : (0:ℝ) ∈ closure (Ioc 0 y') := by
        rw [closure_Ioc hy0'.ne]; exact ⟨le_rfl, hy0'.le⟩
      have hsub : Ioc 0 y' ⊆ Icc 0 h.hi := fun t ht => ⟨ht.1.le, ht.2.trans hy'.2⟩
      have h00 : (0:ℝ) ∈ Icc 0 h.hi := ⟨le_rfl, h.hi_pos.le⟩
      refine ContinuousWithinAt.closure_le (f := fun t => h.pdf x y' * h.pdf x' t)
        (g := fun t => h.pdf x t * h.pdf x' y') h0
        (continuousWithinAt_const.mul ((h.continuousOn_pdf_right hx' 0 h00).mono hsub))
        (((h.continuousOn_pdf_right hx 0 h00).mono hsub).mul continuousWithinAt_const)
        fun t ht => ?_
      exact htp x hx x' hx' t ⟨ht.1, ht.2.trans hy'.2⟩ y' ⟨hy0', hy'.2⟩ hxx ht.2
  · exact htp x hx x' hx' y ⟨hy0, hy.2⟩ y' ⟨hy0.trans_le hyy, hy'.2⟩ hxx hyy

variable {h} in
theorem IsStrictlyAffiliated.isAffiliated (hs : h.IsStrictlyAffiliated) : h.IsAffiliated :=
  isAffiliated_of_tp2On hs.tp2On

/-! ### The partial integral and the marginal -/

/-- The unnormalized partial integral `∫ t in 0..y, h x t`: the conditional distribution
function `G(y | x)` times the marginal density of `x`. -/
noncomputable def cum (x y : ℝ) : ℝ := ∫ t in (0:ℝ)..y, h.pdf x t

/-- The unnormalized marginal density `∫ t in 0..hi, h x t` of the own signal. -/
noncomputable def marginal (x : ℝ) : ℝ := h.cum x h.hi

@[simp] theorem cum_zero (x : ℝ) : h.cum x 0 = 0 := by simp [cum]

theorem cum_hi (x : ℝ) : h.cum x h.hi = h.marginal x := rfl

/-- The partial integral is positive at `y ∈ (0, hi]`.  Proof: `intervalIntegral_pos_of_pos_on`
with `intervalIntegrable_pdf` and `pdf_pos` on `Ioo 0 y`. -/
theorem cum_pos (hx : x ∈ Icc 0 h.hi) (hy : y ∈ Ioc 0 h.hi) : 0 < h.cum x y :=
  intervalIntegral_pos_of_pos_on
    (h.intervalIntegrable_pdf hx ⟨le_rfl, h.hi_pos.le⟩ ⟨hy.1.le, hy.2⟩)
    (fun t ht => h.pdf_pos x hx t ⟨ht.1, ht.2.le.trans hy.2⟩) hy.1

theorem cum_nonneg (hx : x ∈ Icc 0 h.hi) (hy : y ∈ Icc 0 h.hi) : 0 ≤ h.cum x y := by
  rcases hy.1.eq_or_lt with rfl | hy0
  · simp
  · exact (h.cum_pos hx ⟨hy0, hy.2⟩).le

theorem marginal_pos (hx : x ∈ Icc 0 h.hi) : 0 < h.marginal x :=
  h.cum_pos hx ⟨h.hi_pos, le_rfl⟩

/-- The partial integral is strictly increasing in `y`.  Proof: for `y < y'` in `[0, hi]`,
`cum x y' - cum x y = ∫ t in y..y', h x t` (`intervalIntegral.integral_interval_sub_left`,
`intervalIntegrable_pdf`), positive by `intervalIntegral_pos_of_pos_on`. -/
theorem strictMonoOn_cum (hx : x ∈ Icc 0 h.hi) : StrictMonoOn (h.cum x) (Icc 0 h.hi) := by
  intro y hy y' hy' hyy
  have h0 : (0:ℝ) ∈ Icc 0 h.hi := ⟨le_rfl, h.hi_pos.le⟩
  rw [← sub_pos, cum, cum, integral_interval_sub_left (h.intervalIntegrable_pdf hx h0 hy')
    (h.intervalIntegrable_pdf hx h0 hy)]
  exact intervalIntegral_pos_of_pos_on (h.intervalIntegrable_pdf hx hy hy')
    (fun t ht => h.pdf_pos x hx t ⟨hy.1.trans_lt ht.1, ht.2.le.trans hy'.2⟩) hyy

/-- The derivative of the partial integral at an interior point is the density
(`intervalIntegral.integral_hasDerivAt_right`, with `intervalIntegrable_pdf`,
`ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo` and `ContinuousOn.continuousAt` with
`Icc_mem_nhds`, as in `hasDerivAt_deviationValue`). -/
theorem hasDerivAt_cum (hx : x ∈ Icc 0 h.hi) (hy : y ∈ Ioo 0 h.hi) :
    HasDerivAt (h.cum x) (h.pdf x y) y :=
  have hc := h.continuousOn_pdf_right hx
  integral_hasDerivAt_right
    (h.intervalIntegrable_pdf hx ⟨le_rfl, h.hi_pos.le⟩ (Ioo_subset_Icc_self hy))
    ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo y hy)
    (hc.continuousAt (Icc_mem_nhds hy.1 hy.2))

/-- The partial integral is jointly continuous on the square. -/
theorem continuousOn_cum_uncurry :
    ContinuousOn (fun p : ℝ × ℝ => h.cum p.1 p.2) (Icc 0 h.hi ×ˢ Icc 0 h.hi) :=
  continuousOn_parametric_primitive h.hi_pos.le h.hi_pos.le h.continuousOn_pdf

theorem continuousOn_cum (hx : x ∈ Icc 0 h.hi) : ContinuousOn (h.cum x) (Icc 0 h.hi) :=
  h.continuousOn_cum_uncurry.comp (f := fun y : ℝ => (x, y)) (by fun_prop) fun _ hy => ⟨hx, hy⟩

theorem continuousOn_cum_left (hy : y ∈ Icc 0 h.hi) :
    ContinuousOn (fun x => h.cum x y) (Icc 0 h.hi) :=
  h.continuousOn_cum_uncurry.comp (f := fun x : ℝ => (x, y)) (by fun_prop) fun _ hx => ⟨hx, hy⟩

/-- The partial integral is continuous along the diagonal. -/
theorem continuousOn_cum_diag : ContinuousOn (fun t => h.cum t t) (Icc 0 h.hi) :=
  continuousOn_primitive_diag h.hi_pos.le h.continuousOn_pdf

theorem continuousOn_marginal : ContinuousOn h.marginal (Icc 0 h.hi) :=
  continuousOn_integral_left h.hi_pos.le h.hi_pos.le h.continuousOn_pdf

end SignalDensity

end Auctions
