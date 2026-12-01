/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Extremal.FirstBest
import Auctions.Partnership.Scalar.Defs

/-!
# Two independent power laws with different parameters: the interior case

For `0 < x < 1`, `0 < y < 1` and `0 < k < 1` let `V_x`, `V_y` be independent with the laws
`Extremal.buyerMeasure x k`, `Extremal.buyerMeasure y k`.  Then
`(1 - k) * E|V_x + V_y - 1| = Dxy x y k` (`Extremal.integral_abs_buyerMeasure`).

The proof follows `Auctions.Partnership.Extremal.FirstBest`, which treats `x = y`: `1 - V_y` has
the law `sellerMeasure y k`, so `E|V_x + V_y - 1| = E|v₀ - v₁|` for the pair of value laws
`(buyerLaw x, sellerLaw y)`, and for every pair of value laws
`E|v₀ - v₁| = E[v₀] - E[v₁] + 2 * E[(v₁ - v₀)⁺]` (`LawTwoPartner.integral_abs_sub_prior`).  The
last expectation is the integral of `P(v₀ ≤ u) * P(v₁ > u)`; it is `revPairClosed x y k` when
`x + y ≤ 1` and `0` when `1 ≤ x + y`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace LawTwoPartner

variable (L₀ L₁ : ValueLaw)

/-- The integral against the prior as an iterated integral, first over partner `1`'s valuation
(`integral_interim` and `interim_zero`). -/
theorem integral_prior_eq_integral_integral {f : (Fin 2 → ℝ) → ℝ} (hf : Measurable f)
    (hfi : Integrable f (prior L₀ L₁)) :
    ∫ θ, f θ ∂prior L₀ L₁ = ∫ v, ∫ s, f ![v, s] ∂L₁.law ∂L₀.law := by
  have h := integral_interim (env 0 L₀ L₁).μ hfi 0
  refine h.symm.trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  exact interim_zero L₀ L₁ 0 hf v

/-- Pointwise, `|a - b|` is the sum of the first-best integrands at the shares `0` and `1`. -/
theorem abs_sub_eq_firstBest_integrands (a b : ℝ) :
    |a - b| = (max a b - (0 * a + (1 - 0) * b)) + (max a b - (1 * a + (1 - 1) * b)) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]
    ring

/-- `|v₀ - v₁|` is integrable for the prior of two value laws: it is the sum of the first-best
integrands at the shares `0` and `1` (`integrable_firstBest`). -/
theorem integrable_abs_sub_prior :
    Integrable (fun θ : Fin 2 → ℝ => |θ 0 - θ 1|) (prior L₀ L₁) :=
  ((integrable_firstBest 0 L₀ L₁).add (integrable_firstBest 1 L₀ L₁)).congr
    (Filter.Eventually.of_forall fun θ => (abs_sub_eq_firstBest_integrands (θ 0) (θ 1)).symm)

/-- `E|v₀ - v₁| = E[v₀] - E[v₁] + 2 * E[(v₁ - v₀)⁺]` for two independent value laws.

By `abs_sub_eq_firstBest_integrands` the left side is `firstBest 0 L₀ L₁ + firstBest 1 L₀ L₁`,
and `firstBest_zero_eq` gives `firstBest 0 L₀ L₁ = L₀.mean - L₁.mean + firstBest 1 L₀ L₁`. -/
theorem integral_abs_sub_prior :
    ∫ θ, |θ 0 - θ 1| ∂prior L₀ L₁ = L₀.mean - L₁.mean + 2 * firstBest 1 L₀ L₁ := by
  have e : ∫ θ, |θ 0 - θ 1| ∂prior L₀ L₁ = firstBest 0 L₀ L₁ + firstBest 1 L₀ L₁ := by
    unfold firstBest
    rw [prior_eq, prior_eq,
      ← integral_add (integrable_firstBest 0 L₀ L₁) (integrable_firstBest 1 L₀ L₁)]
    exact integral_congr_ae
      (Filter.Eventually.of_forall fun θ => abs_sub_eq_firstBest_integrands (θ 0) (θ 1))
  rw [e, firstBest_zero_eq]
  ring

end LawTwoPartner

namespace Extremal

open LawTwoPartner

variable {x y k : ℝ}

/-- The closed form of `E[(1 - V_x - V_y)⁺]` in the overlap case `x + y ≤ 1`: the integral of
`(1 - (x / τ) ^ k) * (1 - (y / (1 - τ)) ^ k)` over `[x, 1 - y]`, expanded.
`revPairClosed x x k = revGains x k`. -/
noncomputable def revPairClosed (x y k : ℝ) : ℝ :=
  1 - x - y - x ^ k * ((1 - y) ^ (1 - k) - x ^ (1 - k)) / (1 - k) -
    y ^ k * ((1 - x) ^ (1 - k) - y ^ (1 - k)) / (1 - k) + x ^ k * y ^ k * Hint x y k

theorem revPair_self (x k : ℝ) : revPairClosed x x k = revGains x k := by
  unfold revPairClosed revGains
  rw [Hint_self]
  ring

/-- `∫ τ in x..(1 - y), τ ^ (-k) = ((1 - y) ^ (1 - k) - x ^ (1 - k)) / (1 - k)` for `k < 1`. -/
theorem integral_rpow_neg_pair (x y : ℝ) (hk1 : k < 1) :
    ∫ τ in x..(1 - y), τ ^ (-k) = ((1 - y) ^ (1 - k) - x ^ (1 - k)) / (1 - k) := by
  rw [integral_rpow (Or.inl (by linarith))]
  rw [show -k + 1 = 1 - k by ring]

/-- `∫ τ in x..(1 - y), (1 - τ) ^ (-k) = ((1 - x) ^ (1 - k) - y ^ (1 - k)) / (1 - k)` for
`k < 1`. -/
theorem integral_one_sub_rpow_neg_pair (x y : ℝ) (hk1 : k < 1) :
    ∫ τ in x..(1 - y), (1 - τ) ^ (-k) = ((1 - x) ^ (1 - k) - y ^ (1 - k)) / (1 - k) := by
  have h := intervalIntegral.integral_comp_sub_left (a := x) (b := 1 - y)
    (fun τ : ℝ => τ ^ (-k)) 1
  rw [h, sub_sub_cancel]
  exact integral_rpow_neg_pair y x hk1

/-- On `[x, 1 - y]` with `0 < x`, `0 < y`, the integrand
`(1 - (x / τ) ^ k) * (1 - (y / (1 - τ)) ^ k)` is
`1 - x ^ k * τ ^ (-k) - y ^ k * (1 - τ) ^ (-k) + x ^ k * y ^ k * (τ ^ (-k) * (1 - τ) ^ (-k))`. -/
theorem revPairIntegrand_eq_div {τ : ℝ} (hx : 0 < x) (hy : 0 < y) (hτ : τ ∈ Icc x (1 - y)) :
    (1 - (x / τ) ^ k) * (1 - (y / (1 - τ)) ^ k) =
      1 - x ^ k * τ ^ (-k) - y ^ k * (1 - τ) ^ (-k) +
        x ^ k * y ^ k * (τ ^ (-k) * (1 - τ) ^ (-k)) := by
  have hτ0 : 0 < τ := hx.trans_le hτ.1
  have hτ1 : 0 < 1 - τ := by linarith [hτ.2]
  rw [Real.div_rpow hx.le hτ0.le, Real.div_rpow hy.le hτ1.le, Real.rpow_neg hτ0.le,
    Real.rpow_neg hτ1.le]
  ring

/-- The integral of `(1 - (x / τ) ^ k) * (1 - (y / (1 - τ)) ^ k)` over `[x, 1 - y]` is
`revPairClosed x y k`, for `0 < x`, `0 < y`, `x + y ≤ 1` and `k < 1`.

Proof sketch.  As `integral_revGains`.  `intervalIntegral.integral_congr` with
`revPairIntegrand_eq_div` (on `uIcc x (1 - y) = Icc x (1 - y)`, `uIcc_of_le`).  The three functions
`τ ^ (-k)`, `(1 - τ) ^ (-k)` and their product are continuous on `Icc x (1 - y)`
(`ContinuousOn.rpow_const` with `τ ≠ 0`, `1 - τ ≠ 0`), hence interval integrable
(`ContinuousOn.intervalIntegrable`).  Integrate term by term (`intervalIntegral.integral_add`,
`integral_sub`, `integral_const_mul`, `integral_const`) with `integral_rpow_neg_pair`,
`integral_one_sub_rpow_neg_pair`; the last term is `Hint x y k` by definition.  Unfold
`revPairClosed`; `ring`. -/
theorem integral_revPair (hx : 0 < x) (hy : 0 < y) (hxy : x + y ≤ 1) (hk1 : k < 1) :
    ∫ τ in x..(1 - y), (1 - (x / τ) ^ k) * (1 - (y / (1 - τ)) ^ k) = revPairClosed x y k := by
  have hle : x ≤ 1 - y := by linarith
  rw [intervalIntegral.integral_congr (g := fun τ => 1 - x ^ k * τ ^ (-k) - y ^ k * (1 - τ) ^ (-k) +
      x ^ k * y ^ k * (τ ^ (-k) * (1 - τ) ^ (-k))) fun τ hτ => by
    rw [uIcc_of_le hle] at hτ
    exact revPairIntegrand_eq_div hx hy hτ]
  have c1 : ContinuousOn (fun τ : ℝ => τ ^ (-k)) (Icc x (1 - y)) :=
    continuousOn_id.rpow_const fun _ hτ => Or.inl (hx.trans_le hτ.1).ne'
  have c2 : ContinuousOn (fun τ : ℝ => (1 - τ) ^ (-k)) (Icc x (1 - y)) :=
    (continuousOn_const.sub continuousOn_id).rpow_const fun τ hτ =>
      Or.inl (by have := hτ.2; linarith : (1 : ℝ) - τ ≠ 0)
  have hI : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc x (1 - y)) →
      IntervalIntegrable f volume x (1 - y) := fun hf => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hle]
    exact hf
  have i1 := hI c1
  have i2 := hI c2
  have i3 : IntervalIntegrable (fun τ : ℝ => τ ^ (-k) * (1 - τ) ^ (-k)) volume x (1 - y) :=
    hI (c1.mul c2)
  have ic : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume x (1 - y) := intervalIntegrable_const
  rw [intervalIntegral.integral_add ((ic.sub (i1.const_mul _)).sub (i2.const_mul _))
      (i3.const_mul _),
    intervalIntegral.integral_sub (ic.sub (i1.const_mul _)) (i2.const_mul _),
    intervalIntegral.integral_sub ic (i1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_rpow_neg_pair x y hk1,
    integral_one_sub_rpow_neg_pair x y hk1, intervalIntegral.integral_const, smul_eq_mul]
  unfold revPairClosed Hint
  ring

/-- The overlap case of `Dxy` in terms of the two means and `revPairClosed`:
`D = (1 - k) * (m_x + m_y - 1 + 2 * R)`, using `x ^ k * x ^ (1 - k) = x` and
`y ^ k * y ^ (1 - k) = y`. -/
theorem Dxy_eq_means_of_lt (hx : 0 < x) (hy : 0 < y) (hk1 : k < 1) (hxy : x + y < 1) :
    Dxy x y k = (1 - k) * (buyerMean x k + buyerMean y k - 1 + 2 * revPairClosed x y k) := by
  have h : 1 - k ≠ 0 := by linarith
  have ex : x ^ k * x ^ (1 - k) = x := by
    rw [← Real.rpow_add hx, show k + (1 - k) = 1 by ring, Real.rpow_one]
  have ey : y ^ k * y ^ (1 - k) = y := by
    rw [← Real.rpow_add hy, show k + (1 - k) = 1 by ring, Real.rpow_one]
  simp only [Dxy, hxy, ↓reduceIte, buyerMean, revPairClosed]
  field_simp
  linear_combination (-2) * ex - 2 * ey

/-- The ordered case of `Dxy` in terms of the two means. -/
theorem Dxy_of_one_le (hk1 : k < 1) (hxy : 1 ≤ x + y) :
    Dxy x y k = (1 - k) * (buyerMean x k + buyerMean y k - 1) := by
  have h : 1 - k ≠ 0 := by linarith
  have hxy' : ¬ (x + y < 1) := not_lt.2 hxy
  simp only [Dxy, hxy', ↓reduceIte, buyerMean]
  field_simp
  ring

section

variable (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y) (hy1 : y < 1) (hk : 0 < k)

/-- For `x + y ≤ 1`: `E[(v₁ - v₀)⁺]` for the laws `buyerLaw x` and `sellerLaw y`, as an integral
over `[x, 1 - y]`.

Proof sketch.  As `firstBest_one_family`.  `firstBest_one_eq_integral_cdf` with `a = x`, `b = 1`
(hypotheses `le_rfl`, `le_rfl`, `1 - y ≤ 1`).  Split
`∫ u in x..1 = ∫ u in x..(1 - y) + ∫ u in (1 - y)..1`
(`intervalIntegral.integral_add_adjacent_intervals`; interval integrability as in
`firstBest_one_family`, from `ValueLaw.monotone_cdf`).  On `[1 - y, 1]` partner `1`'s
distribution function is `1` (`ValueLaw.cdf_of_hi_le`), so the second piece is `0`.  On
`[x, 1 - y]`: `buyerLaw_cdf hx hx1 hk` (as `u ≤ 1 - y < 1`) and `sellerLaw_cdf hy hy1 hk` (as
`0 < x ≤ u ≤ 1 - y`). -/
theorem firstBest_one_pair (hxy : x + y ≤ 1) :
    firstBest 1 (buyerLaw hx hx1 hk) (sellerLaw hy hy1 hk) =
      ∫ τ in x..(1 - y), (1 - (x / τ) ^ k) * (1 - (y / (1 - τ)) ^ k) := by
  have hb₁ : (sellerLaw hy hy1 hk).hi ≤ 1 := by
    show 1 - y ≤ 1
    linarith
  rw [firstBest_one_eq_integral_cdf (buyerLaw hx hx1 hk) (sellerLaw hy hy1 hk) (a := x) (b := 1)
    le_rfl le_rfl hb₁]
  set F₀ := (buyerLaw hx hx1 hk).cdf
  set F₁ := (sellerLaw hy hy1 hk).cdf
  have hfun : (fun u => F₀ u * (1 - F₁ u)) = fun u => F₀ u - F₀ u * F₁ u := by
    funext u
    ring
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun u => F₀ u * (1 - F₁ u)) volume a b := by
    intro a b
    rw [hfun]
    exact (buyerLaw hx hx1 hk).monotone_cdf.intervalIntegrable.sub
      (Monotone.intervalIntegrable fun s t hst =>
        mul_le_mul ((buyerLaw hx hx1 hk).monotone_cdf hst)
          ((sellerLaw hy hy1 hk).monotone_cdf hst) ((sellerLaw hy hy1 hk).cdf_nonneg _)
          ((buyerLaw hx hx1 hk).cdf_nonneg _))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint x (1 - y)) (hint (1 - y) 1)]
  have hz : ∫ u in (1 - y)..1, F₀ u * (1 - F₁ u) = 0 := by
    rw [← intervalIntegral.integral_zero (a := 1 - y) (b := 1) (μ := volume)]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (by linarith)] at hu
    rw [show F₁ u = 1 from ValueLaw.cdf_of_hi_le _ (show (sellerLaw hy hy1 hk).hi ≤ u from hu.1)]
    ring
  rw [hz, add_zero]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le (by linarith)] at hu
  rw [show F₀ u = _ from buyerLaw_cdf hx hx1 hk ⟨hu.1, by linarith [hu.2]⟩,
    show F₁ u = _ from sellerLaw_cdf hy hy1 hk ⟨by linarith [hu.1], hu.2⟩]

/-- For `1 ≤ x + y` the supports are ordered and `E[(v₁ - v₀)⁺] = 0`.

Proof sketch.  `firstBest_one_eq_integral_cdf` with `a = x`, `b = 1`; for `u ∈ [x, 1]`,
`(sellerLaw hy hy1 hk).hi = 1 - y ≤ x ≤ u`, so the distribution function of partner `1` is `1`
(`ValueLaw.cdf_of_hi_le`) and the integrand is `0` (`intervalIntegral.integral_congr`,
`intervalIntegral.integral_zero`). -/
theorem firstBest_one_pair_of_le (hxy : 1 ≤ x + y) :
    firstBest 1 (buyerLaw hx hx1 hk) (sellerLaw hy hy1 hk) = 0 := by
  have hb₁ : (sellerLaw hy hy1 hk).hi ≤ 1 := by
    show 1 - y ≤ 1
    linarith
  rw [firstBest_one_eq_integral_cdf (buyerLaw hx hx1 hk) (sellerLaw hy hy1 hk) (a := x) (b := 1)
    le_rfl le_rfl hb₁]
  rw [← intervalIntegral.integral_zero (a := x) (b := 1) (μ := volume)]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le hx1.le] at hu
  rw [ValueLaw.cdf_of_hi_le _ (show (sellerLaw hy hy1 hk).hi ≤ u from
    show 1 - y ≤ u by linarith [hu.1])]
  ring

/-- The iterated integral of `|v + s - 1|` against two power laws is `E|v₀ - v₁|` for the pair
of value laws `(buyerLaw x, sellerLaw y)`.

`integral_prior_eq_integral_integral` for `f θ = |θ 0 - θ 1|` (integrable by
`integrable_abs_sub_prior`); for fixed `v`, `integral_sellerMeasure y k` turns
`∫ s, |v - s| ∂sellerMeasure y k` into `∫ s, |v - (1 - s)| ∂buyerMeasure y k`, and
`v - (1 - s) = v + s - 1`. -/
theorem integral_integral_abs_buyerMeasure :
    ∫ v, ∫ s, |v + s - 1| ∂buyerMeasure y k ∂buyerMeasure x k =
      ∫ θ, |θ 0 - θ 1| ∂prior (buyerLaw hx hx1 hk) (sellerLaw hy hy1 hk) := by
  have hm : Measurable fun θ : Fin 2 → ℝ => |θ 0 - θ 1| :=
    continuous_abs.measurable.comp ((measurable_pi_apply 0).sub (measurable_pi_apply 1))
  rw [integral_prior_eq_integral_integral _ _ hm (integrable_abs_sub_prior _ _), buyerLaw_law,
    sellerLaw_law]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [integral_sellerMeasure y k fun s => |v - s|]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  show |v + s - 1| = |v - (1 - s)|
  congr 1
  ring

end

/-- For `0 < x < 1`, `0 < y < 1` and `0 < k < 1`:
`(1 - k) * E|V_x + V_y - 1| = Dxy x y k` for independent `V_x`, `V_y` with the laws
`buyerMeasure x k`, `buyerMeasure y k`.

By `integral_integral_abs_buyerMeasure`, `integral_abs_sub_prior`, `mean_buyerLaw` (for `x`) and
`mean_sellerLaw` (for `y`) the iterated integral is
`buyerMean x k - (1 - buyerMean y k) + 2 * firstBest 1 _ _`.  If `x + y < 1`:
`firstBest_one_pair`, `integral_revPair` and `Dxy_eq_means_of_lt`.  Otherwise `firstBest_one_pair_of_le`
and `Dxy_of_one_le`. -/
theorem integral_abs_buyerMeasure (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1)
    (hk : k ∈ Ioo (0 : ℝ) 1) :
    (1 - k) * ∫ v, ∫ s, |v + s - 1| ∂buyerMeasure y k ∂buyerMeasure x k = Dxy x y k := by
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  obtain ⟨hk0, hk1⟩ := hk
  rw [integral_integral_abs_buyerMeasure hx0 hx1 hy0 hy1 hk0, integral_abs_sub_prior,
    mean_buyerLaw hx0 hx1 hk0 hk1, mean_sellerLaw hy0 hy1 hk0 hk1]
  rcases lt_or_ge (x + y) 1 with h | h
  · rw [firstBest_one_pair hx0 hx1 hy0 hy1 hk0 h.le, integral_revPair hx0 hy0 h.le hk1,
      Dxy_eq_means_of_lt hx0 hy0 hk1 h]
    ring
  · rw [firstBest_one_pair_of_le hx0 hx1 hy0 hy1 hk0 h, Dxy_of_one_le hk1 h]
    ring

/-- Sanity check: on the diagonal the overlap form of `Dxy` is the one of the family,
`(1 - k) * (meanGap x k + 2 * revGains x k)`. -/
example (hx : 0 < x) (hk1 : k < 1) (hx2 : x + x < 1) :
    Dxy x x k = (1 - k) * (meanGap x k + 2 * revGains x k) := by
  rw [Dxy_eq_means_of_lt hx hx hk1 hx2, revPair_self, meanGap]
  ring

end Extremal

end Auctions
