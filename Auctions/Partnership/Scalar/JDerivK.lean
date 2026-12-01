/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Scalar.JKBasic

/-!
# The derivative in `k` of the incomplete beta integral

This file proves that the integrals `Extremal.JK` and `Extremal.HintK` of
`Auctions.Partnership.Scalar.JKBasic` are derivatives in `k`:

* `Extremal.hasDerivAt_J_k`: for `z ∈ (0, 1)` and `k < 1`, the function `κ ↦ J z κ` has
  derivative `JK z k` at `k` (differentiation under the integral sign; the integrand is not
  bounded at `t = 0`, and the derivatives in `κ` are dominated near `k` by the integrand of
  `JK` at a parameter between `k` and `1`);
* `Extremal.hasDerivAt_Hint_k`: for `x, y ∈ (0, 1)` and `k < 1`, `κ ↦ Hint x y κ` has
  derivative `HintK x y k` at `k`;
* `Extremal.hasDerivAt_Hint_comp_k`: for endpoints that depend on the parameter, `u` and `v`
  differentiable at `k` with values in `(0, 1)`, `κ ↦ Hint (u κ) (v κ) κ` has derivative
  `HintK (u k) (v k) k - u k ^ (-k) * (1 - u k) ^ (-k) * u' - (1 - v k) ^ (-k) * v k ^ (-k) * v'`
  at `k`.

The last statement is obtained from the first two and from `Extremal.hasDerivAt_Hint_comp`
(the derivative in the endpoints at a fixed parameter) by the decomposition
`Extremal.Hint_eq_add_of_mem`; the two remaining terms are integrals of
`t ^ (-κ) * (1 - t) ^ (-κ) - t ^ (-k) * (1 - t) ^ (-k)` over intervals that shrink to a point,
and they have derivative `0` (`Extremal.hasDerivAt_integral_of_abs_le_mul` with the bound
`Extremal.exists_abs_betaIntegrand_sub_le`).
-/

open MeasureTheory Set Filter

open scoped Topology Interval

namespace Auctions

namespace Extremal

/-- For `0 < t < 1` the derivative in `k` of the integrand `t ^ (-k) * (1 - t) ^ (-k)` is
`-log (t * (1 - t)) * (t ^ (-k) * (1 - t) ^ (-k))`, the integrand of `JK` and `HintK`.

Proof sketch.  `HasDerivAt.const_rpow ht.1 ((hasDerivAt_id k).neg)` gives the derivative
`t ^ (-k) * log t * (-1)` of `κ ↦ t ^ (-κ)`, and the same with `1 - t` (positive by `ht.2`).
`HasDerivAt.mul`, then `convert … using 1`, `Real.log_mul ht.1.ne' (sub_pos.2 ht.2).ne'` and
`ring`. -/
theorem hasDerivAt_betaIntegrand_k {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (k : ℝ) :
    HasDerivAt (fun κ : ℝ => t ^ (-κ) * (1 - t) ^ (-κ))
      (-Real.log (t * (1 - t)) * (t ^ (-k) * (1 - t) ^ (-k))) k := by
  sorry

/-- For `0 < t < 1` the integrand of `JK` is nondecreasing in `k`.

Proof sketch.  `Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (neg_le_neg hk)` gives
`t ^ (-k₁) ≤ t ^ (-k₂)`, and the same for the base `1 - t ∈ (0, 1)`.  Multiply the two
(`mul_le_mul`, `Real.rpow_nonneg`), then multiply by the nonnegative factor
`-log (t * (1 - t))` (`mul_le_mul_of_nonneg_left`; `Real.log_nonpos`, as in
`logBetaIntegrand_nonneg`). -/
theorem logBetaIntegrand_mono_k {t k₁ k₂ : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hk : k₁ ≤ k₂) :
    -Real.log (t * (1 - t)) * (t ^ (-k₁) * (1 - t) ^ (-k₁)) ≤
      -Real.log (t * (1 - t)) * (t ^ (-k₂) * (1 - t) ^ (-k₂)) := by
  sorry

/-- **Headline.** The derivative in `k` of the incomplete beta integral: for `z ∈ (0, 1)` and
`k < 1`, the function `κ ↦ J z κ` has derivative
`JK z k = ∫ t in 0..z, -log (t * (1 - t)) * (t ^ (-k) * (1 - t) ^ (-k))` at `k`.

Proof sketch.  Put `k₁ = (k + 1) / 2`, so `k < k₁ < 1`, and apply
`intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le` with `s = Iio k₁`
(`Iio_mem_nhds`), `F κ t = t ^ (-κ) * (1 - t) ^ (-κ)`, `F' κ t` the integrand of `JK` at `κ`,
and `bound t = F' k₁ t`; take `.2` of the conclusion and unfold `J`, `JK`.  Here
`Ι 0 z = Ioc 0 z ⊆ Ioo 0 1` (`uIoc_of_le hz.1.le`).
* Measurability of `F κ` and of `F' k` on `Ioc 0 z`: `ContinuousOn.aestronglyMeasurable`
  applied to `continuousOn_hintIntegrand κ` and `continuousOn_logBetaIntegrand k` restricted to
  `Ioc 0 z` (`ContinuousOn.mono`, `measurableSet_Ioc`).
* `F k` is interval integrable: `intervalIntegrable_betaIntegrand_of_mem hk`.
* The bound: for `t ∈ Ioc 0 z` and `κ < k₁`, `‖F' κ t‖ = F' κ t ≤ F' k₁ t`
  (`Real.norm_of_nonneg`, `logBetaIntegrand_nonneg`, `logBetaIntegrand_mono_k`).
* `bound` is interval integrable: `intervalIntegrable_logBetaIntegrand_of_mem` at `k₁ < 1`.
* The pointwise derivative: `hasDerivAt_betaIntegrand_k`.
The three pointwise conditions hold for every `t`, so `Filter.Eventually.of_forall` serves. -/
theorem hasDerivAt_J_k {z k : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (hk : k < 1) :
    HasDerivAt (fun κ => J z κ) (JK z k) k := by
  sorry

/-- The derivative in `k` of `Hint` at fixed endpoints: for `x, y ∈ (0, 1)` and `k < 1`,
`κ ↦ Hint x y κ` has derivative `HintK x y k` at `k`.

Proof sketch.  For `κ < 1`, `Hint x y κ = J (1 - y) κ - J x κ` (`Hint_eq_J_sub_J`), so the two
functions agree near `k` (`Iio_mem_nhds hk`, `Filter.eventually_of_mem`).  By `hasDerivAt_J_k`
at `1 - y ∈ (0, 1)` and at `x`, and `HasDerivAt.sub`, the right side has derivative
`JK (1 - y) k - JK x k`, which is `HintK x y k` (`HintK_eq_JK_sub_JK`).  Conclude with
`HasDerivAt.congr_of_eventuallyEq`. -/
theorem hasDerivAt_Hint_k {x y k : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1)
    (hk : k < 1) : HasDerivAt (fun κ => Hint x y κ) (HintK x y k) k := by
  sorry

/-- An integral over an interval that shrinks to a point, of an integrand that is small with
the parameter, has derivative `0`: if `u` is continuous at `k` with `u k = a` and
`|g κ t| ≤ C * |κ - k|` for `|κ - k| < δ` and `|t - a| < δ`, then `κ ↦ ∫ t in a..u κ, g κ t` has
derivative `0` at `k`.

Proof sketch.  `hasDerivAt_iff_isLittleO` (the value at `k` is `0`: `hua`,
`intervalIntegral.integral_same`), then `Asymptotics.isLittleO_iff`: given `c > 0`, for `κ`
near `k` one has `|κ - k| < δ` and `|u κ - a| < min δ (c / (|C| + 1))` (continuity of `u`,
`Metric.tendsto_nhds`/`ContinuousAt.eventually`, `Real.dist_eq`).  For such `κ` every
`t ∈ Ι a (u κ)` satisfies `|t - a| ≤ |u κ - a| < δ`, hence
`‖∫ t in a..u κ, g κ t‖ ≤ C * |κ - k| * |u κ - a|` by
`intervalIntegral.norm_integral_le_of_norm_le_const`, and the right side is at most
`c * |κ - k|`.  No integrability or measurability of `g` is needed. -/
theorem hasDerivAt_integral_of_abs_le_mul {g : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {k a C δ : ℝ}
    (hδ : 0 < δ) (hu : ContinuousAt u k) (hua : u k = a)
    (hg : ∀ κ, |κ - k| < δ → ∀ t, |t - a| < δ → |g κ t| ≤ C * |κ - k|) :
    HasDerivAt (fun κ => ∫ t in a..u κ, g κ t) 0 k := by
  sorry

/-- Near a point `a ∈ (0, 1)` the integrand `t ^ (-κ) * (1 - t) ^ (-κ)` is Lipschitz in the
parameter at `k`, uniformly in `t`.

Proof sketch.  Take `δ = min (min a (1 - a) / 2) 1`, so that `|t - a| < δ` puts `t` in the
compact interval `K = Icc (a / 2) ((1 + a) / 2) ⊆ Ioo 0 1`.  The integrand of `JK` at the
parameter `k + 1` is continuous on `K` (`continuousOn_logBetaIntegrand`), hence bounded above
there by some `C` (`IsCompact.exists_isMaxOn isCompact_Icc`, or `IsCompact.bddAbove_image`).
For `t ∈ K` and `κ' ≤ k + 1` the derivative in the parameter is
`hasDerivAt_betaIntegrand_k`, of norm at most `C` (`logBetaIntegrand_nonneg`,
`logBetaIntegrand_mono_k`).  The mean value inequality
`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le` on the convex set `Iic (k + 1)`
(`convex_Iic`), which contains `k` and every `κ` with `|κ - k| < δ ≤ 1`, gives the claim. -/
theorem exists_abs_betaIntegrand_sub_le {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (k : ℝ) :
    ∃ δ > 0, ∃ C : ℝ, ∀ κ : ℝ, |κ - k| < δ → ∀ t : ℝ, |t - a| < δ →
      |t ^ (-κ) * (1 - t) ^ (-κ) - t ^ (-k) * (1 - t) ^ (-k)| ≤ C * |κ - k| := by
  sorry

/-- The decomposition behind `hasDerivAt_Hint_comp_k`: for endpoints `p, q, a, b ∈ (0, 1)` and
two parameters `κ`, `k`, the integral `Hint p q κ` is `Hint p q k`, plus the change of
`Hint a b` between the two parameters, plus two integrals of the difference of the integrands
over the intervals between corresponding endpoints.

Proof sketch.  Unfold `Hint`.  Both integrands are interval integrable between any two points
of `(0, 1)` (`intervalIntegrable_hintIntegrand_of_mem`; the points `1 - q`, `1 - b` lie in
`(0, 1)`).  With `d t` the difference of the integrands, `intervalIntegral.integral_sub` turns
the claim into
`∫ t in p..(1 - q), d t = ∫ t in a..(1 - b), d t + ∫ t in (1 - b)..(1 - q), d t - ∫ t in a..p, d t`,
which follows from `intervalIntegral.integral_add_adjacent_intervals` applied twice (split
`a..(1 - q)` at `p` and at `1 - b`) and `linarith`. -/
theorem Hint_eq_add_of_mem {p q a b : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) (κ k : ℝ) :
    Hint p q κ = Hint p q k + (Hint a b κ - Hint a b k)
      + (∫ t in (1 - b)..(1 - q), (t ^ (-κ) * (1 - t) ^ (-κ) - t ^ (-k) * (1 - t) ^ (-k)))
      - ∫ t in a..p, (t ^ (-κ) * (1 - t) ^ (-κ) - t ^ (-k) * (1 - t) ^ (-k)) := by
  sorry

/-- The derivative in the parameter of `Hint` with endpoints that depend on the parameter: for
`k < 1` and `u`, `v` differentiable at `k` with `u k, v k ∈ (0, 1)`, the function
`κ ↦ Hint (u κ) (v κ) κ` has derivative
`HintK (u k) (v k) k - u k ^ (-k) * (1 - u k) ^ (-k) * u' - (1 - v k) ^ (-k) * v k ^ (-k) * v'`
at `k`.

Proof sketch.  Write `a = u k`, `b = v k`.  For `κ` near `k` the endpoints `u κ`, `v κ` lie in
`(0, 1)` (`HasDerivAt.continuousAt`, `ContinuousAt.eventually` with `Ioo_mem_nhds`), so by
`Hint_eq_add_of_mem` the function agrees near `k` with the sum of
* `κ ↦ Hint (u κ) (v κ) k`, with derivative
  `-(a ^ (-k) * (1 - a) ^ (-k)) * u' - (1 - b) ^ (-k) * b ^ (-k) * v'` (`hasDerivAt_Hint_comp`);
* `κ ↦ Hint a b κ - Hint a b k`, with derivative `HintK a b k` (`hasDerivAt_Hint_k`,
  `HasDerivAt.sub_const`);
* `κ ↦ ∫ t in (1 - b)..(1 - v κ), d κ t` and `κ ↦ ∫ t in a..u κ, d κ t`, where
  `d κ t = t ^ (-κ) * (1 - t) ^ (-κ) - t ^ (-k) * (1 - t) ^ (-k)`, both with derivative `0`:
  `hasDerivAt_integral_of_abs_le_mul` with the constants of `exists_abs_betaIntegrand_sub_le`
  at `1 - b` and at `a`.
Add the four (`HasDerivAt.add`, `HasDerivAt.sub`), use `HasDerivAt.congr_of_eventuallyEq`, and
match the derivative with `convert … using 1; ring`. -/
theorem hasDerivAt_Hint_comp_k {k : ℝ} {u v : ℝ → ℝ} {u' v' : ℝ} (hk : k < 1)
    (hu : HasDerivAt u u' k) (hv : HasDerivAt v v' k)
    (hus : u k ∈ Ioo (0:ℝ) 1) (hvs : v k ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun κ => Hint (u κ) (v κ) κ)
      (HintK (u k) (v k) k - u k ^ (-k) * (1 - u k) ^ (-k) * u'
        - (1 - v k) ^ (-k) * v k ^ (-k) * v') k := by
  sorry

/-- Sanity check: with constant endpoints the statement for moving endpoints is
`hasDerivAt_Hint_k`. -/
example {x y k : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) (hk : k < 1) :
    HasDerivAt (fun κ => Hint x y κ) (HintK x y k) k := by
  simpa using hasDerivAt_Hint_comp_k hk (hasDerivAt_const k x) (hasDerivAt_const k y) hx hy

/-- Sanity check: the derivative in `k` of `betaInt x k = Hint x x k` is `HintK x x k`. -/
example {x k : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hk : k < 1) :
    HasDerivAt (fun κ => betaInt x κ) (HintK x x k) k :=
  hasDerivAt_Hint_k hx hx hk

end Extremal

end Auctions
