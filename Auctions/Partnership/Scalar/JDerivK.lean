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
and they have derivative `0` (`Extremal.hasDerivAt_integral_betaIntegrand_sub`, from
`Extremal.hasDerivAt_integral_of_abs_le_mul` with the bound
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
  have h0 : 0 < 1 - t := sub_pos.2 ht.2
  have h1 := (hasDerivAt_neg k).const_rpow ht.1
  have h2 := (hasDerivAt_neg k).const_rpow h0
  convert h1.mul h2 using 1
  rw [Real.log_mul ht.1.ne' h0.ne']
  ring

/-- For `0 < t < 1` the integrand of `JK` is nondecreasing in `k`.

Proof sketch.  `Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (neg_le_neg hk)` gives
`t ^ (-k₁) ≤ t ^ (-k₂)`, and the same for the base `1 - t ∈ (0, 1)`.  Multiply the two
(`mul_le_mul`, `Real.rpow_nonneg`), then multiply by the nonnegative factor
`-log (t * (1 - t))` (`mul_le_mul_of_nonneg_left`; `Real.log_nonpos`, as in
`logBetaIntegrand_nonneg`). -/
theorem logBetaIntegrand_mono_k {t k₁ k₂ : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hk : k₁ ≤ k₂) :
    -Real.log (t * (1 - t)) * (t ^ (-k₁) * (1 - t) ^ (-k₁)) ≤
      -Real.log (t * (1 - t)) * (t ^ (-k₂) * (1 - t) ^ (-k₂)) := by
  have h0 : 0 < 1 - t := sub_pos.2 ht.2
  apply mul_le_mul_of_nonneg_left
  · exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (neg_le_neg hk))
      (Real.rpow_le_rpow_of_exponent_ge h0 (by linarith [ht.1]) (neg_le_neg hk))
      (Real.rpow_nonneg h0.le _) (Real.rpow_nonneg ht.1.le _)
  · exact neg_nonneg.2 (Real.log_nonpos (mul_nonneg ht.1.le h0.le) (by nlinarith [ht.1, ht.2]))

/-- A function that is continuous on `(0, 1)` is almost everywhere strongly measurable for the
restriction of Lebesgue measure to `Ι 0 z = (0, z]`, for `z ∈ (0, 1)`. -/
theorem aestronglyMeasurable_restrict_uIoc_of_continuousOn {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ioo (0:ℝ) 1)) {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    AEStronglyMeasurable g (volume.restrict (Ι 0 z)) := by
  rw [uIoc_of_le hz.1.le]
  have hsub : Ioc (0:ℝ) z ⊆ Ioo 0 1 := fun t ht => ⟨ht.1, ht.2.trans_lt hz.2⟩
  exact (hg.mono hsub).aestronglyMeasurable measurableSet_Ioc

/-- **Headline.** The derivative in `k` of the incomplete beta integral: for `z ∈ (0, 1)` and
`k < 1`, the function `κ ↦ J z κ` has derivative
`JK z k = ∫ t in 0..z, -log (t * (1 - t)) * (t ^ (-k) * (1 - t) ^ (-k))` at `k`.

Proof sketch.  Put `k₁ = (k + 1) / 2`, so `k < k₁ < 1`, and apply
`intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le` with `s = Iio k₁`
(`Iio_mem_nhds`), `F κ t = t ^ (-κ) * (1 - t) ^ (-κ)`, `F' κ t` the integrand of `JK` at `κ`,
and `bound t = F' k₁ t`; take `.2` of the conclusion and unfold `J`, `JK`.  Here
`Ι 0 z = Ioc 0 z ⊆ Ioo 0 1` (`uIoc_of_le hz.1.le`).
* Measurability of `F κ` and of `F' k` for the restriction of the measure to `Ι 0 z`:
  `aestronglyMeasurable_restrict_uIoc_of_continuousOn` applied to
  `continuousOn_hintIntegrand κ` and to `continuousOn_logBetaIntegrand k`.
* `F k` is interval integrable: `intervalIntegrable_betaIntegrand_of_mem hk`.
* The bound: for `t ∈ Ioc 0 z` and `κ < k₁`, `‖F' κ t‖ = F' κ t ≤ F' k₁ t`
  (`Real.norm_of_nonneg`, `logBetaIntegrand_nonneg`, `logBetaIntegrand_mono_k`).
* `bound` is interval integrable: `intervalIntegrable_logBetaIntegrand_of_mem` at `k₁ < 1`.
* The pointwise derivative: `hasDerivAt_betaIntegrand_k`.
The three pointwise conditions hold for every `t`, so `Filter.Eventually.of_forall` serves. -/
theorem hasDerivAt_J_k {z k : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (hk : k < 1) :
    HasDerivAt (fun κ => J z κ) (JK z k) k := by
  have hkk₁ : k < (k + 1) / 2 := by linarith
  have hk₁1 : (k + 1) / 2 < 1 := by linarith
  have hsub : ∀ t ∈ Ι (0:ℝ) z, t ∈ Ioo (0:ℝ) 1 := by
    intro t ht
    rw [uIoc_of_le hz.1.le] at ht
    exact ⟨ht.1, ht.2.trans_lt hz.2⟩
  have hz' : z ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self hz
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun κ t => t ^ (-κ) * (1 - t) ^ (-κ))
    (F' := fun κ t => -Real.log (t * (1 - t)) * (t ^ (-κ) * (1 - t) ^ (-κ)))
    (bound := fun t => -Real.log (t * (1 - t)) * (t ^ (-((k + 1) / 2)) * (1 - t) ^ (-((k + 1) / 2))))
    (Iio_mem_nhds hkk₁)
    (Eventually.of_forall fun κ =>
      aestronglyMeasurable_restrict_uIoc_of_continuousOn (continuousOn_hintIntegrand κ) hz)
    (intervalIntegrable_betaIntegrand_of_mem hk h0 hz')
    (aestronglyMeasurable_restrict_uIoc_of_continuousOn (continuousOn_logBetaIntegrand k) hz)
    (Eventually.of_forall fun t ht κ hκ => by
      have ht' := hsub t ht
      rw [Real.norm_of_nonneg (logBetaIntegrand_nonneg (Ioo_subset_Icc_self ht') κ)]
      exact logBetaIntegrand_mono_k ht' (le_of_lt hκ))
    (intervalIntegrable_logBetaIntegrand_of_mem hk₁1 h0 hz')
    (Eventually.of_forall fun t ht κ _ => hasDerivAt_betaIntegrand_k (hsub t ht) κ)
  exact h.2

/-- The derivative in `k` of `Hint` at fixed endpoints: for `x, y ∈ (0, 1)` and `k < 1`,
`κ ↦ Hint x y κ` has derivative `HintK x y k` at `k`.

Proof sketch.  For `κ < 1`, `Hint x y κ = J (1 - y) κ - J x κ` (`Hint_eq_J_sub_J`), so the two
functions agree near `k` (`Iio_mem_nhds hk`, `Filter.eventually_of_mem`).  By `hasDerivAt_J_k`
at `1 - y ∈ (0, 1)` and at `x`, and `HasDerivAt.sub`, the right side has derivative
`JK (1 - y) k - JK x k`, which is `HintK x y k` (`HintK_eq_JK_sub_JK`).  Conclude with
`HasDerivAt.congr_of_eventuallyEq`. -/
theorem hasDerivAt_Hint_k {x y k : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1)
    (hk : k < 1) : HasDerivAt (fun κ => Hint x y κ) (HintK x y k) k := by
  have hy' : 1 - y ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have h := (hasDerivAt_J_k hy' hk).sub (hasDerivAt_J_k hx hk)
  rw [HintK_eq_JK_sub_JK (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hk]
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hk] with κ hκ
  exact Hint_eq_J_sub_J (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hκ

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
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hC1 : 0 < |C| + 1 := by positivity
  have hε : 0 < min δ (c / (|C| + 1)) := lt_min hδ (div_pos hc hC1)
  have hu' : ∀ᶠ κ in 𝓝 k, |u κ - a| < min δ (c / (|C| + 1)) := by
    have := Metric.tendsto_nhds.1 hu _ hε
    simpa [Real.dist_eq, hua] using this
  have hκ' : ∀ᶠ κ in 𝓝 k, |κ - k| < δ := by
    filter_upwards [Metric.ball_mem_nhds k hδ] with κ hκ
    simpa [Real.dist_eq] using hκ
  filter_upwards [hu', hκ'] with κ h1 h2
  have hbound : ∀ t ∈ Ι a (u κ), ‖g κ t‖ ≤ C * |κ - k| := by
    intro t ht
    rw [Real.norm_eq_abs]
    apply hg κ h2 t
    have : |t - a| ≤ |u κ - a| := by
      rcases le_total a (u κ) with h | h
      · rw [uIoc_of_le h] at ht
        rw [abs_of_nonneg (by linarith [ht.1]), abs_of_nonneg (by linarith)]
        linarith [ht.2]
      · rw [uIoc_of_ge h] at ht
        rw [abs_of_nonpos (by linarith [ht.2]), abs_of_nonpos (by linarith)]
        linarith [ht.1]
    exact this.trans_lt (h1.trans_le (min_le_left _ _))
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs] at hI
  have e1 : C * |κ - k| * |u κ - a| ≤ |C| * |κ - k| * |u κ - a| :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg _))
      (abs_nonneg _)
  have e2 : |u κ - a| * (|C| + 1) ≤ c :=
    ((lt_div_iff₀ hC1).1 (h1.trans_le (min_le_right _ _))).le
  have e3 : |C| * |κ - k| * |u κ - a| ≤ c * |κ - k| := by
    have := mul_le_mul_of_nonneg_left e2 (abs_nonneg (κ - k))
    nlinarith [abs_nonneg (κ - k), abs_nonneg (u κ - a), abs_nonneg C]
  simp only [hua, intervalIntegral.integral_same, sub_zero, smul_zero, Real.norm_eq_abs]
  linarith

/-- On a compact subinterval `[a, b]` of `(0, 1)` the integrand of `JK` is bounded above,
uniformly in the parameter `κ ≤ k₁`.

Proof sketch.  The integrand at the parameter `k₁` is continuous on `Icc a b ⊆ Ioo 0 1`
(`(continuousOn_logBetaIntegrand k₁).mono`), hence bounded above there by some `C`
(`isCompact_Icc.bddAbove_image`, then `mem_upperBounds` with `mem_image_of_mem`).  For
`κ ≤ k₁` and `t ∈ Icc a b ⊆ Ioo 0 1` the value at `κ` is at most the value at `k₁`
(`logBetaIntegrand_mono_k`). -/
theorem exists_logBetaIntegrand_le_of_mem_Icc {a b : ℝ} (ha : 0 < a) (hb : b < 1) (k₁ : ℝ) :
    ∃ C : ℝ, ∀ κ ≤ k₁, ∀ t ∈ Icc a b,
      -Real.log (t * (1 - t)) * (t ^ (-κ) * (1 - t) ^ (-κ)) ≤ C := by
  have hsub : Icc a b ⊆ Ioo (0:ℝ) 1 := fun t ht => ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image ((continuousOn_logBetaIntegrand k₁).mono hsub)
  exact ⟨C, fun κ hκ t ht =>
    (logBetaIntegrand_mono_k (hsub ht) hκ).trans (hC (mem_image_of_mem _ ht))⟩

/-- The mean value inequality in the parameter at a fixed `t ∈ (0, 1)`: if the integrand of
`JK` at `t` is at most `C` for every parameter `κ' ≤ k₁`, then for `κ, k ≤ k₁`,
`|t ^ (-κ) * (1 - t) ^ (-κ) - t ^ (-k) * (1 - t) ^ (-k)| ≤ C * |κ - k|`.

Proof sketch.  `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le` on the convex set
`Iic k₁` (`convex_Iic`) for the function `κ' ↦ t ^ (-κ') * (1 - t) ^ (-κ')`, with the derivative
`(hasDerivAt_betaIntegrand_k ht κ').hasDerivWithinAt` and the bound
`‖F' κ'‖ = F' κ' ≤ C` (`Real.norm_of_nonneg`, `logBetaIntegrand_nonneg` with
`Ioo_subset_Icc_self ht`).  Its conclusion is `‖f κ - f k‖ ≤ C * ‖κ - k‖`; `Real.norm_eq_abs`. -/
theorem abs_betaIntegrand_sub_le {t k₁ C : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hC : ∀ κ ≤ k₁, -Real.log (t * (1 - t)) * (t ^ (-κ) * (1 - t) ^ (-κ)) ≤ C) {κ k : ℝ}
    (hκ : κ ≤ k₁) (hk : k ≤ k₁) :
    |t ^ (-κ) * (1 - t) ^ (-κ) - t ^ (-k) * (1 - t) ^ (-k)| ≤ C * |κ - k| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun κ' : ℝ => t ^ (-κ') * (1 - t) ^ (-κ'))
    (f' := fun κ' => -Real.log (t * (1 - t)) * (t ^ (-κ') * (1 - t) ^ (-κ')))
    (s := Iic k₁) (fun κ' _ => (hasDerivAt_betaIntegrand_k ht κ').hasDerivWithinAt)
    (fun κ' hκ' => by
      rw [Real.norm_of_nonneg (logBetaIntegrand_nonneg (Ioo_subset_Icc_self ht) κ')]
      exact hC κ' hκ') (convex_Iic k₁) hk hκ
  simp only [Real.norm_eq_abs] at h
  exact h

/-- Near a point `a ∈ (0, 1)` the integrand `t ^ (-κ) * (1 - t) ^ (-κ)` is Lipschitz in the
parameter at `k`, uniformly in `t`.

Proof.  Take `δ = min (min a (1 - a) / 2) 1`, so that `|t - a| < δ` puts `t` in the compact
interval `Icc (a / 2) ((1 + a) / 2) ⊆ Ioo 0 1` and `|κ - k| < δ` gives `κ ≤ k + 1`.  The
constant is that of `exists_logBetaIntegrand_le_of_mem_Icc` on this interval at `k₁ = k + 1`,
and the inequality is `abs_betaIntegrand_sub_le`. -/
theorem exists_abs_betaIntegrand_sub_le {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (k : ℝ) :
    ∃ δ > 0, ∃ C : ℝ, ∀ κ : ℝ, |κ - k| < δ → ∀ t : ℝ, |t - a| < δ →
      |t ^ (-κ) * (1 - t) ^ (-κ) - t ^ (-k) * (1 - t) ^ (-k)| ≤ C * |κ - k| := by
  obtain ⟨C, hC⟩ := exists_logBetaIntegrand_le_of_mem_Icc (a := a / 2) (b := (1 + a) / 2)
    (by linarith [ha.1]) (by linarith [ha.2]) (k + 1)
  have hm : 0 < min a (1 - a) := lt_min ha.1 (sub_pos.2 ha.2)
  refine ⟨min (min a (1 - a) / 2) 1, lt_min (by linarith) one_pos, C, fun κ hκ t ht => ?_⟩
  have h1 := abs_lt.1 (hκ.trans_le (min_le_right _ _))
  have h2 := abs_lt.1 (ht.trans_le (min_le_left _ _))
  have h3 : min a (1 - a) ≤ a := min_le_left _ _
  have h4 : min a (1 - a) ≤ 1 - a := min_le_right _ _
  have htK : t ∈ Icc (a / 2) ((1 + a) / 2) := ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have ht01 : t ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ha.1, htK.1], by linarith [ha.2, htK.2]⟩
  exact abs_betaIntegrand_sub_le ht01 (fun κ' hκ' => hC κ' hκ' t htK) (by linarith [h1.2])
    (by linarith)

/-- The integral of `t ^ (-κ) * (1 - t) ^ (-κ) - t ^ (-k) * (1 - t) ^ (-k)` from a point
`a ∈ (0, 1)` to `w κ`, where `w` is continuous at `k` with `w k = a`, has derivative `0` in `κ`
at `k`: `hasDerivAt_integral_of_abs_le_mul` with the constants of
`exists_abs_betaIntegrand_sub_le`. -/
theorem hasDerivAt_integral_betaIntegrand_sub {w : ℝ → ℝ} {k a : ℝ} (hw : ContinuousAt w k)
    (hwa : w k = a) (ha : a ∈ Ioo (0:ℝ) 1) :
    HasDerivAt
      (fun κ => ∫ t in a..w κ, (t ^ (-κ) * (1 - t) ^ (-κ) - t ^ (-k) * (1 - t) ^ (-k))) 0 k := by
  obtain ⟨δ, hδ, C, hC⟩ := exists_abs_betaIntegrand_sub_le ha k
  exact hasDerivAt_integral_of_abs_le_mul hδ hw hwa hC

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
  have hq' : 1 - q ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hq.2], by linarith [hq.1]⟩
  have hb' : 1 - b ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have I : ∀ (c x y : ℝ), x ∈ Ioo (0:ℝ) 1 → y ∈ Ioo (0:ℝ) 1 →
      IntervalIntegrable (fun t : ℝ => t ^ (-c) * (1 - t) ^ (-c)) volume x y :=
    fun c x y hx hy => intervalIntegrable_hintIntegrand_of_mem hx hy c
  simp only [Hint]
  rw [intervalIntegral.integral_sub (I κ _ _ hb' hq') (I k _ _ hb' hq'),
    intervalIntegral.integral_sub (I κ _ _ ha hp) (I k _ _ ha hp)]
  have e1 := fun c => intervalIntegral.integral_add_adjacent_intervals (I c a p ha hp)
    (I c p (1 - q) hp hq')
  have e2 := fun c => intervalIntegral.integral_add_adjacent_intervals (I c a (1 - b) ha hb')
    (I c (1 - b) (1 - q) hb' hq')
  linarith [e1 κ, e1 k, e2 κ, e2 k]

/-- For `u`, `v` continuous at `k` with `u k, v k ∈ (0, 1)`, the decomposition
`Hint_eq_add_of_mem` with `p = u κ`, `q = v κ`, `a = u k`, `b = v k` holds for `κ` near `k`
(the endpoints `u κ`, `v κ` stay in `(0, 1)`). -/
theorem eventually_Hint_comp_eq {k : ℝ} {u v : ℝ → ℝ} (hu : ContinuousAt u k)
    (hv : ContinuousAt v k) (hus : u k ∈ Ioo (0:ℝ) 1) (hvs : v k ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ κ in 𝓝 k, Hint (u κ) (v κ) κ =
      Hint (u κ) (v κ) k + (Hint (u k) (v k) κ - Hint (u k) (v k) k)
        + (∫ t in (1 - v k)..(1 - v κ),
            (t ^ (-κ) * (1 - t) ^ (-κ) - t ^ (-k) * (1 - t) ^ (-k)))
        - ∫ t in (u k)..(u κ), (t ^ (-κ) * (1 - t) ^ (-κ) - t ^ (-k) * (1 - t) ^ (-k)) := by
  filter_upwards [hu.eventually (Ioo_mem_nhds hus.1 hus.2),
    hv.eventually (Ioo_mem_nhds hvs.1 hvs.2)] with κ h1 h2
  exact Hint_eq_add_of_mem h1 h2 hus hvs κ k

/-- The derivative in the parameter of `Hint` with endpoints that depend on the parameter: for
`k < 1` and `u`, `v` differentiable at `k` with `u k, v k ∈ (0, 1)`, the function
`κ ↦ Hint (u κ) (v κ) κ` has derivative
`HintK (u k) (v k) k - u k ^ (-k) * (1 - u k) ^ (-k) * u' - (1 - v k) ^ (-k) * v k ^ (-k) * v'`
at `k`.

Proof.  Write `a = u k`, `b = v k`.  By `eventually_Hint_comp_eq` the function agrees near `k`
with the sum of
* `κ ↦ Hint (u κ) (v κ) k`, with derivative
  `-(a ^ (-k) * (1 - a) ^ (-k)) * u' - (1 - b) ^ (-k) * b ^ (-k) * v'` (`hasDerivAt_Hint_comp`);
* `κ ↦ Hint a b κ - Hint a b k`, with derivative `HintK a b k` (`hasDerivAt_Hint_k`);
* `κ ↦ ∫ t in (1 - b)..(1 - v κ), d κ t` and `κ ↦ ∫ t in a..u κ, d κ t`, where
  `d κ t = t ^ (-κ) * (1 - t) ^ (-κ) - t ^ (-k) * (1 - t) ^ (-k)`, both with derivative `0`
  (`hasDerivAt_integral_betaIntegrand_sub` at `1 - b` and at `a`). -/
theorem hasDerivAt_Hint_comp_k {k : ℝ} {u v : ℝ → ℝ} {u' v' : ℝ} (hk : k < 1)
    (hu : HasDerivAt u u' k) (hv : HasDerivAt v v' k)
    (hus : u k ∈ Ioo (0:ℝ) 1) (hvs : v k ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun κ => Hint (u κ) (v κ) κ)
      (HintK (u k) (v k) k - u k ^ (-k) * (1 - u k) ^ (-k) * u'
        - (1 - v k) ^ (-k) * v k ^ (-k) * v') k := by
  have hA := hasDerivAt_Hint_comp (k := k) hu hv hus hvs
  have hB := (hasDerivAt_Hint_k hus hvs hk).sub_const (Hint (u k) (v k) k)
  have hC : HasDerivAt (fun κ => ∫ t in (1 - v k)..(1 - v κ),
      (t ^ (-κ) * (1 - t) ^ (-κ) - t ^ (-k) * (1 - t) ^ (-k))) 0 k :=
    hasDerivAt_integral_betaIntegrand_sub (w := fun κ => 1 - v κ)
      (continuousAt_const.sub hv.continuousAt) rfl ⟨sub_pos.2 hvs.2, by linarith [hvs.1]⟩
  have hD : HasDerivAt (fun κ => ∫ t in (u k)..(u κ),
      (t ^ (-κ) * (1 - t) ^ (-κ) - t ^ (-k) * (1 - t) ^ (-k))) 0 k :=
    hasDerivAt_integral_betaIntegrand_sub hu.continuousAt rfl hus
  have hsum := (((hA.add hB).add hC).sub hD).congr_of_eventuallyEq
    (eventually_Hint_comp_eq hu.continuousAt hv.continuousAt hus hvs)
  convert hsum using 1
  ring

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
