/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Examples.AffiliatedExample

/-!
# Closed forms in the affiliated example with density `1 + x * y`

For the density `1 + x * y` on the unit square and the private value `v x y = x`
(`Auctions.Examples.AffiliatedExample`) the equilibrium objects have closed forms:

* the diagonal reverse hazard rate is `(1 + t ^ 2) / (t + t ^ 3 / 2)`, the logarithmic
  derivative of `t * √(2 + t ^ 2)`;
* so `L(y | x) = y * √(2 + y ^ 2) / (x * √(2 + x ^ 2))` for `0 < y ≤ x`;
* the first-price strategy is
  `b₁ x = x - ((2 + x ^ 2) * √(2 + x ^ 2) - 2 * √2) / (3 * x * √(2 + x ^ 2))` on `(0, 1]`;
* at the top signal a first-price bidder pays `b₁ 1 = 2 * √6 / 9`, about `0.5443`, against the
  second-price payment `5 / 9`, about `0.5556`;
* the expected payment of a bidder in the second-price auction is `14 / 75`.

The closed form of the first-price revenue (about `0.184`) is not stated.
-/

open Set Function MeasureTheory intervalIntegral

namespace Auctions

namespace SymmetricAuction

namespace Example

/-- The diagonal reverse hazard rate of the density `1 + x * y`.

Proof sketch. `SignalDensity.diagHazard`, `SignalDensity.revHazard`, `density_pdf`, `cum_eq`;
the two sides agree after `ring_nf` (also at `t = 0`, where both are a division by zero). -/
theorem diagHazard_eq (t : ℝ) : density.diagHazard t = (1 + t ^ 2) / (t + t ^ 3 / 2) := by
  simp only [SignalDensity.diagHazard, SignalDensity.revHazard, density_pdf, cum_eq]
  ring_nf

/-- The derivative of `t ↦ log (t * √(2 + t ^ 2))` at `t > 0` is the diagonal reverse hazard
rate `(1 + t ^ 2) / (t + t ^ 3 / 2)`. -/
private theorem hasDerivAt_log_mul_sqrt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => Real.log (t * √(2 + t ^ 2))) ((1 + t ^ 2) / (t + t ^ 3 / 2)) t := by
  have h2 : 0 < 2 + t ^ 2 := by positivity
  have hs : HasDerivAt (fun t : ℝ => 2 + t ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add 2
  have hr0 : 0 < √(2 + t ^ 2) := Real.sqrt_pos.2 h2
  have hl := ((hasDerivAt_id t).mul (hs.sqrt h2.ne')).log (mul_pos ht hr0).ne'
  convert hl using 1 <;> simp only [Pi.mul_apply, id]
  have hsq := Real.sq_sqrt h2.le
  field_simp
  rw [hsq]
  ring

/-- The derivative of the primitive behind the first-price strategy. -/
private theorem hasDerivAt_primitive (y : ℝ) : HasDerivAt
    (fun y : ℝ => 2 / 3 * (2 + y ^ 2) * √(2 + y ^ 2) - 2 * √(2 + y ^ 2))
    (2 * y * (1 + y ^ 2) / √(2 + y ^ 2)) y := by
  have h2 : 0 < 2 + y ^ 2 := by positivity
  have hs : HasDerivAt (fun y : ℝ => 2 + y ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add 2
  have hr := hs.sqrt h2.ne'
  have hr0 : 0 < √(2 + y ^ 2) := Real.sqrt_pos.2 h2
  convert ((hs.const_mul (2 / 3)).mul hr).sub (hr.const_mul 2) using 1
  have hsq := Real.sq_sqrt h2.le
  field_simp
  rw [hsq]
  ring

/-- The diagonal reverse hazard rate is the logarithmic derivative of `t * √(2 + t ^ 2)`.

Proof sketch. `intervalIntegral.integral_eq_sub_of_hasDerivAt` with the primitive
`t ↦ Real.log (t * √(2 + t ^ 2))` on `[y, x]`, where `t > 0`: `Real.hasDerivAt_log`,
`HasDerivAt.sqrt`, `HasDerivAt.mul`, and
`(√(2 + t²) + t² / √(2 + t²)) / (t √(2 + t²)) = (1 + t²) / (t + t³ / 2)` by `field_simp` and
`Real.sq_sqrt`; the derivative is continuous on `[y, x]`, hence interval integrable
(`diagHazard_eq`). -/
theorem integral_diagHazard {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    ∫ t in y..x, density.diagHazard t =
      Real.log (x * √(2 + x ^ 2)) - Real.log (y * √(2 + y ^ 2)) := by
  have hpos : ∀ t ∈ uIcc y x, 0 < t := fun t ht => by
    rw [uIcc_of_le hyx] at ht; exact hy.trans_le ht.1
  have hderiv : ∀ t ∈ uIcc y x,
      HasDerivAt (fun t => Real.log (t * √(2 + t ^ 2))) (density.diagHazard t) t := by
    intro t ht
    have ht0 := hpos t ht
    rw [diagHazard_eq]
    exact hasDerivAt_log_mul_sqrt ht0
  have hcont : ContinuousOn density.diagHazard (uIcc y x) := by
    have : ContinuousOn (fun t : ℝ => (1 + t ^ 2) / (t + t ^ 3 / 2)) (uIcc y x) :=
      ContinuousOn.div₀ (by fun_prop) (by fun_prop) fun t ht => by
        have := hpos t ht; positivity
    exact this.congr fun t _ => diagHazard_eq t
  rw [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]

/-- The integrating factor `L(y | x) = y * √(2 + y ^ 2) / (x * √(2 + x ^ 2))`.

Proof sketch. `integral_diagHazard`, `neg_sub`, `Real.exp_sub`, and `Real.exp_log` twice (both
arguments are positive). -/
theorem exp_neg_integral_diagHazard {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    Real.exp (-∫ t in y..x, density.diagHazard t) =
      y * √(2 + y ^ 2) / (x * √(2 + x ^ 2)) := by
  have hx : 0 < x := hy.trans_le hyx
  rw [integral_diagHazard hy hyx, neg_sub, Real.exp_sub, Real.exp_log (by positivity),
    Real.exp_log (by positivity)]

/-- The primitive behind the first-price strategy.

Proof sketch. `intervalIntegral.integral_eq_sub_of_hasDerivAt` with the primitive
`y ↦ 2 / 3 * (2 + y ^ 2) * √(2 + y ^ 2) - 2 * √(2 + y ^ 2)` (`HasDerivAt.sqrt`, valid
everywhere since `2 + y ^ 2 > 0`; `field_simp`, `Real.sq_sqrt`), whose value at `0` is
`4 / 3 * √2 - 2 * √2`; the integrand is continuous. -/
theorem integral_two_mul_div_sqrt (x : ℝ) :
    ∫ y in (0:ℝ)..x, 2 * y * (1 + y ^ 2) / √(2 + y ^ 2) =
      2 / 3 * (2 + x ^ 2) * √(2 + x ^ 2) - 2 * √(2 + x ^ 2) + 2 / 3 * √2 := by
  have hderiv : ∀ y ∈ uIcc (0:ℝ) x, HasDerivAt
      (fun y : ℝ => 2 / 3 * (2 + y ^ 2) * √(2 + y ^ 2) - 2 * √(2 + y ^ 2))
      (2 * y * (1 + y ^ 2) / √(2 + y ^ 2)) y := fun y _ => hasDerivAt_primitive y
  have hcont : Continuous fun y : ℝ => 2 * y * (1 + y ^ 2) / √(2 + y ^ 2) :=
    Continuous.div₀ (by fun_prop) (by fun_prop) fun y => by positivity
  rw [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  norm_num
  ring

/-- **The first-price strategy in closed form.**

Proof sketch. `SymmetricAuction.firstPriceBid_eq`.  For `y ∈ Ioc 0 x` the integrand
`y * (diagHazard y * exp (-∫ t in y..x, diagHazard t))` equals
`2 * y * (1 + y ^ 2) / √(2 + y ^ 2) / (x * √(2 + x ^ 2))` by `diagHazard_eq`,
`exp_neg_integral_diagHazard` and `Real.mul_self_sqrt` (`field_simp`); so the integrals agree
(`intervalIntegral.integral_congr_ae`, the endpoint `0` is null, or
`integral_congr` on `uIoc`).  Pull out the constant (`intervalIntegral.integral_div`), apply
`integral_two_mul_div_sqrt`, and simplify with `Real.mul_self_sqrt` and `field_simp`. -/
theorem firstPriceBid_eq {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    firstPriceBid density value x =
      x - ((2 + x ^ 2) * √(2 + x ^ 2) - 2 * √2) / (3 * x * √(2 + x ^ 2)) := by
  obtain ⟨hx0, -⟩ := hx
  have hrx : 0 < √(2 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hcongr : ∫ y in (0:ℝ)..x, value y y *
        (density.diagHazard y * Real.exp (-∫ t in y..x, density.diagHazard t)) =
      ∫ y in (0:ℝ)..x, 2 * y * (1 + y ^ 2) / √(2 + y ^ 2) / (x * √(2 + x ^ 2)) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun y hy => ?_)
    rw [uIoc_of_le hx0.le] at hy
    have hy0 := hy.1
    have hry : 0 < √(2 + y ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hsq := Real.sq_sqrt (show (0:ℝ) ≤ 2 + y ^ 2 by positivity)
    rw [exp_neg_integral_diagHazard hy.1 hy.2, diagHazard_eq, value_apply]
    field_simp
    rw [hsq]
  rw [SymmetricAuction.firstPriceBid_eq, hcongr, intervalIntegral.integral_div,
    integral_two_mul_div_sqrt]
  field_simp
  ring

/-- At the top signal the first-price bid is `2 * √6 / 9`.

Proof sketch. `firstPriceBid_eq` at `x = 1`: `1 - (3 * √3 - 2 * √2) / (3 * √3)` is
`2 * √2 / (3 * √3)`; `√6 = √2 * √3` (`Real.sqrt_mul`) and `√3 * √3 = 3`
(`Real.mul_self_sqrt`); `field_simp`, `nlinarith`. -/
theorem firstPriceBid_one : firstPriceBid density value 1 = 2 * √6 / 9 := by
  rw [firstPriceBid_eq ⟨one_pos, le_rfl⟩]
  have h6 : √6 = √2 * √3 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < √3 := by positivity
  norm_num
  rw [h6]
  field_simp
  rw [h3]
  ring

/-- At the top signal the second-price payment is `5 / 9`. -/
theorem secondPricePayment_one : secondPricePayment density value 1 = 5 / 9 := by
  rw [secondPricePayment_eq]
  norm_num

/-- At the top signal the first-price bid `2 * √6 / 9` is below the second-price payment
`5 / 9`: numerically `0.5443 < 0.5556`. -/
theorem firstPriceBid_one_lt : firstPriceBid density value 1 < 5 / 9 := by
  rw [firstPriceBid_one]
  have h : √6 < 5 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- The total mass of the density `1 + x * y` on the unit square.

Proof sketch. `SignalDensity.mass`, `marginal_eq`, `density.hi = 1`;
`intervalIntegral.integral_add`, `integral_const`, `intervalIntegral.integral_div`,
`integral_id`; `norm_num`. -/
theorem mass_eq : density.mass = 5 / 4 := by
  simp only [SignalDensity.mass, density_hi, marginal_eq]
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (intervalIntegrable_id.div_const 2), intervalIntegral.integral_div, integral_id]
  norm_num

/-- **The expected payment of a bidder in the second-price auction is `14 / 75`.**

Proof sketch. `secondPriceRevenue`; on `[0, 1]`, by `secondPricePayment_eq`,
`SignalDensity.marginalPdf`, `marginal_eq` and `mass_eq`, the integrand is
`(x ^ 2 / 2 + x ^ 4 / 3) / (5 / 4)` (`field_simp`; `1 + x / 2 ≠ 0`), so
`intervalIntegral.integral_congr`; then `integral_pow` and `norm_num`. -/
theorem secondPriceRevenue_eq : secondPriceRevenue density value = 14 / 75 := by
  have hcongr : ∫ x in (0:ℝ)..1, secondPricePayment density value x * density.marginalPdf x =
      ∫ x in (0:ℝ)..1, (4 / 5 * (x ^ 2 / 2) + 4 / 5 * (x ^ 4 / 3)) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    have : 0 < 1 + x / 2 := by linarith [hx.1]
    have : 2 + x ≠ 0 := by linarith [hx.1]
    simp only [secondPricePayment_eq, SignalDensity.marginalPdf, marginal_eq, mass_eq]
    field_simp
  have hi : ∀ n : ℕ, ∀ c d : ℝ, IntervalIntegrable (fun x : ℝ => c * (x ^ n / d)) volume 0 1 :=
    fun n c d => (by fun_prop : Continuous fun x : ℝ => c * (x ^ n / d)).intervalIntegrable _ _
  rw [secondPriceRevenue, density_hi, hcongr, intervalIntegral.integral_add (hi 2 _ _) (hi 4 _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div, intervalIntegral.integral_div, integral_pow, integral_pow]
  norm_num

end Example

end SymmetricAuction

end Auctions
