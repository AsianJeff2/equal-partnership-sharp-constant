/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Scalar.HintCalculus
import Auctions.Partnership.Scalar.JBasic

/-!
# The integrals of the derivative in `k` of the beta integrand

For `0 < t < 1` the derivative in `k` of the integrand `t ^ (-k) * (1 - t) ^ (-k)` of
`Extremal.Hint` and `Extremal.J` is `-log (t * (1 - t)) * (t ^ (-k) * (1 - t) ^ (-k))`.  This
file defines the integrals of that function,

* `Extremal.HintK x y k = ∫ t in x..(1 - y), -log (t * (1 - t)) * (t ^ (-k) * (1 - t) ^ (-k))`,
* `Extremal.JK z k = ∫ t in 0..z, -log (t * (1 - t)) * (t ^ (-k) * (1 - t) ^ (-k))`,

and proves, for `k < 1`, the statements that `Auctions.Partnership.Scalar.JBasic` proves for
`Hint` and `J`:

* the integrand is interval integrable between any two points of `[0, 1]`
  (`Extremal.intervalIntegrable_logBetaIntegrand_of_mem`), so that
  `JK b k - JK a k` is the integral from `a` to `b` (`Extremal.JK_sub_JK`);
* the reflection rule `JK (1 - z) k = JK 1 k - JK z k` with `JK 1 k = 2 * JK (1 / 2) k`
  (`Extremal.JK_one_sub`, `Extremal.JK_one`);
* `HintK x y k = 2 * JK (1 / 2) k - JK x k - JK y k` for `x, y ∈ [0, 1 / 2]`
  (`Extremal.HintK_eq_of_le_half`), `HintK x y k = JK (1 - x) k - JK y k` for `1 / 2 ≤ x`
  (`Extremal.HintK_eq_of_half_le`) and the mirror image (`Extremal.HintK_eq_of_half_le'`).

That `HintK` and `JK` are the derivatives in `k` of `Hint` and `J` is proved in
`Auctions.Partnership.Scalar.JDerivK`; nothing in this file uses a derivative.  The
integrability at the endpoint `0` rests on the integrability of `t ↦ log t * t ^ (-k)` on
`[0, b]` (`Extremal.intervalIntegrable_log_mul_rpow_neg`).
-/

open MeasureTheory Set

open scoped Interval

namespace Auctions

namespace Extremal

variable {x y z k : ℝ}

/-- The integral from `x` to `1 - y` of the derivative in `k` of the integrand of `Hint`:
`∫ t in x..(1 - y), -log (t * (1 - t)) * (t ^ (-k) * (1 - t) ^ (-k))`.  For `x, y ∈ (0, 1)` and
`k < 1` it is the derivative in `k` of `Hint x y k` at fixed endpoints
(`hasDerivAt_Hint_k` in `Auctions.Partnership.Scalar.JDerivK`). -/
noncomputable def HintK (x y k : ℝ) : ℝ :=
  ∫ t in x..(1 - y), -Real.log (t * (1 - t)) * (t ^ (-k) * (1 - t) ^ (-k))

/-- The integral from `0` to `z` of the derivative in `k` of the integrand of `J`:
`∫ t in 0..z, -log (t * (1 - t)) * (t ^ (-k) * (1 - t) ^ (-k))`.  For `z ∈ (0, 1)` and `k < 1`
it is the derivative in `k` of `J z k` (`hasDerivAt_J_k` in
`Auctions.Partnership.Scalar.JDerivK`). -/
noncomputable def JK (z k : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..z, -Real.log (t * (1 - t)) * (t ^ (-k) * (1 - t) ^ (-k))

@[simp] theorem JK_zero (k : ℝ) : JK 0 k = 0 := by
  simp [JK]

/-- The integrand of `JK` is nonnegative on `[0, 1]`: there `0 ≤ t * (1 - t) ≤ 1`, so the
logarithm is nonpositive. -/
theorem logBetaIntegrand_nonneg {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (k : ℝ) :
    0 ≤ -Real.log (t * (1 - t)) * (t ^ (-k) * (1 - t) ^ (-k)) :=
  mul_nonneg (neg_nonneg.2 (Real.log_nonpos (mul_nonneg ht.1 (sub_nonneg.2 ht.2))
    (by nlinarith [sq_nonneg t, ht.2]))) (betaIntegrand_nonneg ht k)

/-- For `0 < t < 1` the integrand of `JK` splits into the part with `-log t` and the part with
`-log (1 - t)`, each written as `t ^ (-k)` times a factor. -/
theorem logBetaIntegrand_eq_add {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (k : ℝ) :
    -Real.log (t * (1 - t)) * (t ^ (-k) * (1 - t) ^ (-k)) =
      t ^ (-k) * (-Real.log t * (1 - t) ^ (-k))
        + t ^ (-k) * (-Real.log (1 - t) * (1 - t) ^ (-k)) := by
  rw [Real.log_mul ht.1.ne' (sub_pos.2 ht.2).ne']
  ring

/-- The integrand of `JK` is continuous on `(0, 1)`. -/
theorem continuousOn_logBetaIntegrand (k : ℝ) :
    ContinuousOn (fun t : ℝ => -Real.log (t * (1 - t)) * (t ^ (-k) * (1 - t) ^ (-k)))
      (Ioo (0:ℝ) 1) := by
  refine ContinuousOn.mul (ContinuousOn.neg (ContinuousOn.log (by fun_prop) fun t ht => ?_))
    (continuousOn_hintIntegrand k)
  exact (mul_pos ht.1 (sub_pos.2 ht.2)).ne'

/-- For `k < 1` and `b ∈ [0, 1]` the function `t ↦ log t * t ^ (-k)` is interval integrable from
`0` to `b`.

Proof sketch.  Put `δ = (1 - k) / 2 > 0`, so that `-1 < -(k + δ)`.  The function
`t ↦ t ^ (-(k + δ)) / δ` is interval integrable (`intervalIntegral.intervalIntegrable_rpow'`,
`IntervalIntegrable.div_const`); rewrite both statements with `intervalIntegrable_iff` and
`uIoc_of_le hb.1` and use `Integrable.mono'`.  Measurability:
`(Real.measurable_log.mul (measurable_id.pow_const _)).aestronglyMeasurable`.  The bound holds
on `Ioc 0 b` (`ae_restrict_of_forall_mem measurableSet_Ioc`): for `0 < t ≤ 1`,
`|log t * t ^ (-k)| = -log t * t ^ (-k)` (`Real.log_nonpos`, `Real.rpow_nonneg`), and
`-log t ≤ t ^ (-δ) / δ` by `Real.neg_rpow_div_le_log ht.le hδ` (which states
`-t ^ (-δ) / δ ≤ log t`); multiply by `t ^ (-k)` and combine the powers with `Real.rpow_add ht`
(`-δ + -k = -(k + δ)`). -/
theorem intervalIntegrable_log_mul_rpow_neg (hk : k < 1) {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (fun t : ℝ => Real.log t * t ^ (-k)) volume 0 b := by
  set δ := (1 - k) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hint : IntervalIntegrable (fun t : ℝ => t ^ (-(k + δ)) / δ) volume 0 b :=
    (intervalIntegral.intervalIntegrable_rpow' (by rw [hδdef]; linarith)).div_const _
  rw [intervalIntegrable_iff, uIoc_of_le hb.1] at hint ⊢
  refine hint.mono' (Real.measurable_log.mul (measurable_id.pow_const _)).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
  have ht0 : 0 < t := ht.1
  have hlog : Real.log t ≤ 0 := Real.log_nonpos ht0.le (ht.2.trans hb.2)
  have hp : 0 ≤ t ^ (-k) := Real.rpow_nonneg ht0.le _
  have hprod : Real.log t * t ^ (-k) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlog hp
  rw [Real.norm_eq_abs, abs_of_nonpos hprod]
  have h1 := Real.neg_rpow_div_le_log ht0.le hδ
  rw [neg_div] at h1
  have h2 : t ^ (-(k + δ)) = t ^ (-δ) * t ^ (-k) := by
    rw [← Real.rpow_add ht0]; ring_nf
  rw [h2]
  calc -(Real.log t * t ^ (-k)) = (-Real.log t) * t ^ (-k) := by ring
    _ ≤ (t ^ (-δ) / δ) * t ^ (-k) := mul_le_mul_of_nonneg_right (by linarith) hp
    _ = t ^ (-δ) * t ^ (-k) / δ := by ring

/-- For `k < 1` the integrand of `JK` is interval integrable from `0` to `1`.

Proof sketch.  As for `intervalIntegrable_betaIntegrand_zero_one`.  From `0` to `1 / 2`: by
`logBetaIntegrand_eq_add` the integrand agrees on `Ioc 0 (1 / 2)` with
`-(log t * t ^ (-k)) * (1 - t) ^ (-k) + t ^ (-k) * (-log (1 - t) * (1 - t) ^ (-k))`
(`IntervalIntegrable.congr` with an almost-everywhere equality on `Ι 0 (1 / 2)`, or
`intervalIntegrable_congr`-style rewriting through `intervalIntegrable_iff` and
`integrableOn_congr_fun`).  The first summand is
`(intervalIntegrable_log_mul_rpow_neg hk _).neg.mul_continuousOn` with the continuity of
`t ↦ (1 - t) ^ (-k)` on `Icc 0 (1 / 2)` (`ContinuousOn.rpow_const`, `1 - t ≠ 0`); the second is
`intervalIntegrable_rpow_neg_mul hk` applied to the function
`t ↦ -log (1 - t) * (1 - t) ^ (-k)`, continuous on `Icc 0 (1 / 2)` (`ContinuousOn.log`,
`ContinuousOn.rpow_const`).  From `1 / 2` to `1`: `IntervalIntegrable.comp_sub_left` with
`c = 1` applied to the first part; the integrand is invariant under `t ↦ 1 - t`
(`sub_sub_cancel`, `mul_comm`); then `.symm`, and `IntervalIntegrable.trans`. -/
theorem intervalIntegrable_logBetaIntegrand_zero_one (hk : k < 1) :
    IntervalIntegrable
      (fun t : ℝ => -Real.log (t * (1 - t)) * (t ^ (-k) * (1 - t) ^ (-k))) volume 0 1 := by
  have hc : ContinuousOn (fun t : ℝ => (1 - t) ^ (-k)) (Icc (0:ℝ) (1 / 2)) :=
    ContinuousOn.rpow_const (f := fun t : ℝ => 1 - t) (by fun_prop) fun t ht =>
      Or.inl (sub_pos.2 (by linarith [ht.2])).ne'
  have hc2 : ContinuousOn (fun t : ℝ => -Real.log (1 - t) * (1 - t) ^ (-k))
      (Icc (0:ℝ) (1 / 2)) :=
    ((ContinuousOn.log (by fun_prop) fun t ht => (sub_pos.2 (by linarith [ht.2])).ne').neg).mul
      hc
  have hA : IntervalIntegrable (fun t : ℝ => -(Real.log t * t ^ (-k)) * (1 - t) ^ (-k))
      volume 0 (1 / 2) :=
    (intervalIntegrable_log_mul_rpow_neg hk ⟨by norm_num, by norm_num⟩).neg.mul_continuousOn
      (by rw [uIcc_of_le (by norm_num)]; exact hc)
  have hB : IntervalIntegrable (fun t : ℝ => t ^ (-k) * (-Real.log (1 - t) * (1 - t) ^ (-k)))
      volume 0 (1 / 2) :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn
      (by rw [uIcc_of_le (by norm_num)]; exact hc2)
  have h1 : IntervalIntegrable
      (fun t : ℝ => -Real.log (t * (1 - t)) * (t ^ (-k) * (1 - t) ^ (-k))) volume 0 (1 / 2) := by
    refine (hA.add hB).congr_uIoo fun t ht => ?_
    rw [uIoo_of_le (by norm_num)] at ht
    have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
    rw [logBetaIntegrand_eq_add ht' k]
    ring
  have h2 : IntervalIntegrable
      (fun t : ℝ => -Real.log (t * (1 - t)) * (t ^ (-k) * (1 - t) ^ (-k))) volume (1 / 2) 1 := by
    have h3 := h1.comp_sub_left 1
    have h4 : (fun t : ℝ => -Real.log ((1 - t) * (1 - (1 - t))) *
        ((1 - t) ^ (-k) * (1 - (1 - t)) ^ (-k))) =
        fun t : ℝ => -Real.log (t * (1 - t)) * (t ^ (-k) * (1 - t) ^ (-k)) := by
      funext t
      rw [sub_sub_cancel, mul_comm (1 - t) t, mul_comm ((1 - t) ^ (-k))]
    rw [h4, show (1:ℝ) - 0 = 1 by norm_num, show (1:ℝ) - 1 / 2 = 1 / 2 by norm_num] at h3
    exact h3.symm
  exact h1.trans h2

/-- For `k < 1` the integrand of `JK` is interval integrable between any two points of
`[0, 1]`. -/
theorem intervalIntegrable_logBetaIntegrand_of_mem {a b : ℝ} (hk : k < 1) (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable
      (fun t : ℝ => -Real.log (t * (1 - t)) * (t ^ (-k) * (1 - t) ^ (-k))) volume a b :=
  (intervalIntegrable_logBetaIntegrand_zero_one hk).mono_set (by
    rw [uIcc_of_le zero_le_one]
    exact uIcc_subset_Icc ha hb)

/-- For `k < 1` and `a, b ∈ [0, 1]`,
`JK b k - JK a k = ∫ t in a..b, -log (t * (1 - t)) * (t ^ (-k) * (1 - t) ^ (-k))`. -/
theorem JK_sub_JK {a b : ℝ} (hk : k < 1) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    JK b k - JK a k = ∫ t in a..b, -Real.log (t * (1 - t)) * (t ^ (-k) * (1 - t) ^ (-k)) :=
  intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_logBetaIntegrand_of_mem hk ⟨le_rfl, zero_le_one⟩ hb)
    (intervalIntegrable_logBetaIntegrand_of_mem hk ⟨le_rfl, zero_le_one⟩ ha)

/-- `JK z k` is nonnegative for `z ∈ [0, 1]`. -/
theorem JK_nonneg (hz : z ∈ Icc (0:ℝ) 1) (k : ℝ) : 0 ≤ JK z k :=
  intervalIntegral.integral_nonneg hz.1 fun _ ht =>
    logBetaIntegrand_nonneg ⟨ht.1, ht.2.trans hz.2⟩ k

/-- The reflection rule: for `k < 1` and `z ∈ [0, 1]`, `JK (1 - z) k = JK 1 k - JK z k`.  The
integrand is invariant under `t ↦ 1 - t`. -/
theorem JK_one_sub (hk : k < 1) (hz : z ∈ Icc (0:ℝ) 1) : JK (1 - z) k = JK 1 k - JK z k := by
  rw [JK_sub_JK hk hz ⟨zero_le_one, le_rfl⟩, JK]
  have h := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ => -Real.log (t * (1 - t)) * (t ^ (-k) * (1 - t) ^ (-k))) (a := z) (b := 1) 1
  simp only [sub_self, sub_sub_cancel] at h
  rw [← h]
  exact intervalIntegral.integral_congr fun t _ => by simp only [mul_comm]

/-- For `k < 1`, `JK 1 k = 2 * JK (1 / 2) k`. -/
theorem JK_one (hk : k < 1) : JK 1 k = 2 * JK (1 / 2) k := by
  have h := JK_one_sub hk (z := 1 / 2) ⟨by norm_num, by norm_num⟩
  norm_num at h
  linarith

/-- For `k < 1` and `x, y ∈ [0, 1]`, `HintK x y k = JK (1 - y) k - JK x k`. -/
theorem HintK_eq_JK_sub_JK (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hk : k < 1) :
    HintK x y k = JK (1 - y) k - JK x k :=
  (JK_sub_JK hk hx ⟨by linarith [hy.2], by linarith [hy.1]⟩).symm

/-- **Headline.** The integral `HintK` in terms of `JK` at arguments in `[0, 1 / 2]`, when both
endpoints are at most `1 / 2`: for `x, y ∈ [0, 1 / 2]` and `k < 1`,
`HintK x y k = 2 * JK (1 / 2) k - JK x k - JK y k`. -/
theorem HintK_eq_of_le_half (hx : x ∈ Icc (0:ℝ) (1 / 2)) (hy : y ∈ Icc (0:ℝ) (1 / 2))
    (hk : k < 1) : HintK x y k = 2 * JK (1 / 2) k - JK x k - JK y k := by
  have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
  have hy' : y ∈ Icc (0:ℝ) 1 := ⟨hy.1, by linarith [hy.2]⟩
  rw [HintK_eq_JK_sub_JK hx' hy' hk, JK_one_sub hk hy', JK_one hk]
  ring

/-- **Headline.** The integral `HintK` in terms of `JK` at arguments in `[0, 1 / 2]`, when the
lower endpoint is at least `1 / 2`: for `x ∈ [1 / 2, 1]`, `0 ≤ y`, `x + y ≤ 1` and `k < 1`,
`HintK x y k = JK (1 - x) k - JK y k`. -/
theorem HintK_eq_of_half_le (hx : x ∈ Icc (1 / 2 : ℝ) 1) (hy : 0 ≤ y) (hxy : x + y ≤ 1)
    (hk : k < 1) : HintK x y k = JK (1 - x) k - JK y k := by
  have hx' : x ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
  have hy' : y ∈ Icc (0:ℝ) 1 := ⟨hy, by linarith [hx.1]⟩
  rw [HintK_eq_JK_sub_JK hx' hy' hk, JK_one_sub hk hy', JK_one_sub hk hx']
  ring

/-- The mirror image of `HintK_eq_of_half_le`: for `y ∈ [1 / 2, 1]`, `0 ≤ x`, `x + y ≤ 1` and
`k < 1`, `HintK x y k = JK (1 - y) k - JK x k`. -/
theorem HintK_eq_of_half_le' (hy : y ∈ Icc (1 / 2 : ℝ) 1) (hx : 0 ≤ x) (hxy : x + y ≤ 1)
    (hk : k < 1) : HintK x y k = JK (1 - y) k - JK x k :=
  HintK_eq_JK_sub_JK ⟨hx, by linarith [hy.1]⟩ ⟨by linarith [hy.1], hy.2⟩ hk

/-- Sanity check: `HintK x (1 - x) k` is an integral over a degenerate interval. -/
example (x k : ℝ) : HintK x (1 - x) k = 0 := by
  simp [HintK]

/-- Sanity check: `HintK` and `JK` have the same integrand, so `HintK 0 (1 - z) k = JK z k`. -/
example (z k : ℝ) : HintK 0 (1 - z) k = JK z k := by
  simp [HintK, JK]

/-- Sanity check: at `k = 0` the weight `t ^ (-k) * (1 - t) ^ (-k)` is `1`. -/
example (z : ℝ) : JK z 0 = ∫ t in (0:ℝ)..z, -Real.log (t * (1 - t)) := by
  simp [JK]

end Extremal

end Auctions
