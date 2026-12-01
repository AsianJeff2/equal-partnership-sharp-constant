/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Scalar.Defs

/-!
# The incomplete beta integral from zero

`Extremal.J z k = ∫ t in 0..z, t ^ (-k) * (1 - t) ^ (-k)`.  For `k < 1` the integrand is
interval integrable between any two points of `[0, 1]`
(`Extremal.intervalIntegrable_betaIntegrand_of_mem`), so that
`J b k - J a k = ∫ t in a..b, t ^ (-k) * (1 - t) ^ (-k)` (`Extremal.J_sub_J`).  Consequences:

* `J` is nonnegative, monotone in `z` on `[0, 1]` (`Extremal.J_mono_z`) and monotone in `k`
  on `k < 1` (`Extremal.J_mono_k`: for `0 < t < 1` the integrand increases with `k`);
* the reflection rule `J (1 - z) k = J 1 k - J z k` with `J 1 k = 2 * J (1 / 2) k`
  (`Extremal.J_one_sub`, `Extremal.J_one`), from the symmetry of the integrand about `1 / 2`;
* the integral `Hint x y k = ∫ t in x..(1 - y), t ^ (-k) * (1 - t) ^ (-k)` of
  `Auctions.Partnership.Scalar.Defs` in terms of `J` at arguments in `[0, 1 / 2]`:
  `Hint x y k = 2 * J (1 / 2) k - J x k - J y k` (`Extremal.Hint_eq_of_le_half`),
  `Hint x y k = J (1 - x) k - J y k` for `1 / 2 ≤ x` (`Extremal.Hint_eq_of_half_le`) and
  `Hint x y k = J (1 - y) k - J x k` for `1 / 2 ≤ y` (`Extremal.Hint_eq_of_half_le'`);
* `betaInt x k = 2 * (J (1 / 2) k - J x k)` (`Extremal.betaInt_eq_two_mul`).

The hypothesis `k < 1` is assumed throughout; it is needed for the rules for `Hint` and
`betaInt`: for `1 ≤ k` the integrand is not integrable at `0`, and the integral from `0` is `0`
by convention.
-/

open MeasureTheory Set
open scoped Interval

namespace Auctions

namespace Extremal

variable {x y z k : ℝ}

/-- The incomplete beta integral from zero, `∫ t in 0..z, t ^ (-k) * (1 - t) ^ (-k)`. -/
noncomputable def J (z k : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..z, t ^ (-k) * (1 - t) ^ (-k)

@[simp] theorem J_zero (k : ℝ) : J 0 k = 0 := by
  simp [J]

/-- The integrand of `J` is nonnegative on `[0, 1]`. -/
theorem betaIntegrand_nonneg {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (k : ℝ) :
    0 ≤ t ^ (-k) * (1 - t) ^ (-k) :=
  mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.rpow_nonneg (sub_nonneg.2 ht.2) _)

/-- For `k < 1` the integrand of `J` is interval integrable from `0` to `1`.

Proof sketch.  From `0` to `1 / 2`: `t ↦ t ^ (-k)` is interval integrable
(`intervalIntegral.intervalIntegrable_rpow'` with `-1 < -k`) and `t ↦ (1 - t) ^ (-k)` is
continuous on `[[0, 1 / 2]] = Icc 0 (1 / 2)` (`ContinuousOn.rpow_const` with `1 - t ≠ 0`,
`uIcc_of_le`), so `IntervalIntegrable.mul_continuousOn` applies.  From `1 / 2` to `1`: apply
`IntervalIntegrable.comp_sub_left` with `c = 1` to the first part; this gives the interval
integrability of `t ↦ (1 - t) ^ (-k) * (1 - (1 - t)) ^ (-k)` from `1 - 0` to `1 - 1 / 2`, which
is the integrand itself (`sub_sub_cancel`, `mul_comm`; `IntervalIntegrable.congr` or `convert`),
then `.symm` and `norm_num` for the endpoints.  Conclude with `IntervalIntegrable.trans`. -/
theorem intervalIntegrable_betaIntegrand_zero_one (hk : k < 1) :
    IntervalIntegrable (fun t : ℝ => t ^ (-k) * (1 - t) ^ (-k)) volume 0 1 := by
  have h1 : IntervalIntegrable (fun t : ℝ => t ^ (-k) * (1 - t) ^ (-k)) volume 0 (1 / 2) := by
    refine (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn ?_
    rw [uIcc_of_le (by norm_num)]
    exact ContinuousOn.rpow_const (f := fun t : ℝ => 1 - t) (by fun_prop) fun t ht =>
      Or.inl (sub_pos.2 (by linarith [ht.2])).ne'
  have h2 : IntervalIntegrable (fun t : ℝ => t ^ (-k) * (1 - t) ^ (-k)) volume (1 / 2) 1 := by
    have h3 := h1.comp_sub_left 1
    have h4 : (fun t : ℝ => (1 - t) ^ (-k) * (1 - (1 - t)) ^ (-k)) =
        fun t : ℝ => t ^ (-k) * (1 - t) ^ (-k) := by
      funext t
      rw [sub_sub_cancel, mul_comm]
    rw [h4] at h3
    norm_num at h3
    exact h3.symm
  exact h1.trans h2

/-- For `k < 1` the integrand of `J` is interval integrable between any two points of
`[0, 1]`. -/
theorem intervalIntegrable_betaIntegrand_of_mem {a b : ℝ} (hk : k < 1) (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (fun t : ℝ => t ^ (-k) * (1 - t) ^ (-k)) volume a b :=
  (intervalIntegrable_betaIntegrand_zero_one hk).mono_set (by
    rw [uIcc_of_le zero_le_one]
    exact uIcc_subset_Icc ha hb)

/-- For `k < 1` and `a, b ∈ [0, 1]`,
`J b k - J a k = ∫ t in a..b, t ^ (-k) * (1 - t) ^ (-k)`. -/
theorem J_sub_J {a b : ℝ} (hk : k < 1) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    J b k - J a k = ∫ t in a..b, t ^ (-k) * (1 - t) ^ (-k) :=
  intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_betaIntegrand_of_mem hk ⟨le_rfl, zero_le_one⟩ hb)
    (intervalIntegrable_betaIntegrand_of_mem hk ⟨le_rfl, zero_le_one⟩ ha)

/-- `J z k` is nonnegative for `z ∈ [0, 1]`. -/
theorem J_nonneg (hz : z ∈ Icc (0:ℝ) 1) (k : ℝ) : 0 ≤ J z k :=
  intervalIntegral.integral_nonneg hz.1 fun _ ht => betaIntegrand_nonneg ⟨ht.1, ht.2.trans hz.2⟩ k

/-- `J` is monotone in its first argument on `[0, 1]`, for `k < 1`. -/
theorem J_mono_z {z₁ z₂ : ℝ} (hk : k < 1) (hz₁ : 0 ≤ z₁) (hz : z₁ ≤ z₂) (hz₂ : z₂ ≤ 1) :
    J z₁ k ≤ J z₂ k := by
  rw [← sub_nonneg, J_sub_J hk ⟨hz₁, hz.trans hz₂⟩ ⟨hz₁.trans hz, hz₂⟩]
  exact intervalIntegral.integral_nonneg hz fun _ ht =>
    betaIntegrand_nonneg ⟨hz₁.trans ht.1, ht.2.trans hz₂⟩ k

/-- `J` is monotone in its second argument: for `z ∈ [0, 1]` and `k₁ ≤ k₂ < 1`,
`J z k₁ ≤ J z k₂`.

Proof sketch.  `intervalIntegral.integral_mono_on_of_le_Ioo hz.1` with the two integrability
statements from `intervalIntegrable_betaIntegrand_of_mem` (for `k₁` and for `k₂`).  For
`t ∈ Ioo 0 z` both bases `t` and `1 - t` lie in `(0, 1]`, so
`Real.rpow_le_rpow_of_exponent_ge` with `-k₂ ≤ -k₁` gives `t ^ (-k₁) ≤ t ^ (-k₂)` and
`(1 - t) ^ (-k₁) ≤ (1 - t) ^ (-k₂)`; multiply with `mul_le_mul` and `Real.rpow_nonneg`.  The
open interval is needed: at `t = 0` the inequality `0 ^ (-k₁) ≤ 0 ^ (-k₂)` fails for
`k₁ = 0 < k₂`. -/
theorem J_mono_k {k₁ k₂ : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (hk : k₁ ≤ k₂) (hk₂ : k₂ < 1) :
    J z k₁ ≤ J z k₂ := by
  refine intervalIntegral.integral_mono_on_of_le_Ioo hz.1
    (intervalIntegrable_betaIntegrand_of_mem (hk.trans_lt hk₂) ⟨le_rfl, zero_le_one⟩ hz)
    (intervalIntegrable_betaIntegrand_of_mem hk₂ ⟨le_rfl, zero_le_one⟩ hz) fun t ht => ?_
  have ht1 : t < 1 := ht.2.trans_le hz.2
  exact mul_le_mul
    (Real.rpow_le_rpow_of_exponent_ge ht.1 ht1.le (neg_le_neg hk))
    (Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith [ht.1]) (neg_le_neg hk))
    (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg ht.1.le _)

/-- The reflection rule: for `k < 1` and `z ∈ [0, 1]`, `J (1 - z) k = J 1 k - J z k`.

Proof sketch.  `J_sub_J hk hz ⟨zero_le_one, le_rfl⟩` rewrites the right side as
`∫ t in z..1, t ^ (-k) * (1 - t) ^ (-k)`.  Unfold `J` on the left;
`intervalIntegral.integral_comp_sub_left (fun t => t ^ (-k) * (1 - t) ^ (-k)) 1` (with
`a = z`, `b = 1`) gives that `∫ t in z..1, (1 - t) ^ (-k) * (1 - (1 - t)) ^ (-k)` equals
`∫ t in (1 - 1)..(1 - z), t ^ (-k) * (1 - t) ^ (-k)`; simplify with `sub_self`,
`sub_sub_cancel` and `mul_comm` (`intervalIntegral.integral_congr` or `simp only`). -/
theorem J_one_sub (hk : k < 1) (hz : z ∈ Icc (0:ℝ) 1) : J (1 - z) k = J 1 k - J z k := by
  rw [J_sub_J hk hz ⟨zero_le_one, le_rfl⟩, J]
  have h := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ => t ^ (-k) * (1 - t) ^ (-k)) (a := z) (b := 1) 1
  simp only [sub_self, sub_sub_cancel] at h
  rw [← h]
  exact intervalIntegral.integral_congr fun t _ => by simp only [mul_comm]

/-- For `k < 1`, `J 1 k = 2 * J (1 / 2) k`. -/
theorem J_one (hk : k < 1) : J 1 k = 2 * J (1 / 2) k := by
  have h := J_one_sub hk (z := 1 / 2) ⟨by norm_num, by norm_num⟩
  norm_num at h
  linarith

/-- For `k < 1` and `x, y ∈ [0, 1]`, `Hint x y k = J (1 - y) k - J x k`. -/
theorem Hint_eq_J_sub_J (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hk : k < 1) :
    Hint x y k = J (1 - y) k - J x k :=
  (J_sub_J hk hx ⟨by linarith [hy.2], by linarith [hy.1]⟩).symm

/-- For `k < 1` and `x, y ∈ [0, 1]`, `Hint x y k = 2 * J (1 / 2) k - J x k - J y k`. -/
theorem Hint_eq_two_mul_J_half_sub (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hk : k < 1) :
    Hint x y k = 2 * J (1 / 2) k - J x k - J y k := by
  rw [Hint_eq_J_sub_J hx hy hk, J_one_sub hk hy, J_one hk]
  ring

/-- **Headline.** The integral `Hint` in terms of `J` at arguments in `[0, 1 / 2]`, when both
endpoints are at most `1 / 2`: for `x, y ∈ [0, 1 / 2]` and `k < 1`,
`Hint x y k = 2 * J (1 / 2) k - J x k - J y k`. -/
theorem Hint_eq_of_le_half (hx : x ∈ Icc (0:ℝ) (1 / 2)) (hy : y ∈ Icc (0:ℝ) (1 / 2))
    (hk : k < 1) : Hint x y k = 2 * J (1 / 2) k - J x k - J y k :=
  Hint_eq_two_mul_J_half_sub ⟨hx.1, by linarith [hx.2]⟩ ⟨hy.1, by linarith [hy.2]⟩ hk

/-- **Headline.** The integral `Hint` in terms of `J` at arguments in `[0, 1 / 2]`, when the
lower endpoint is at least `1 / 2`: for `x ∈ [1 / 2, 1]`, `0 ≤ y`, `x + y ≤ 1` and `k < 1`,
`Hint x y k = J (1 - x) k - J y k`. -/
theorem Hint_eq_of_half_le (hx : x ∈ Icc (1 / 2 : ℝ) 1) (hy : 0 ≤ y) (hxy : x + y ≤ 1)
    (hk : k < 1) : Hint x y k = J (1 - x) k - J y k := by
  have hx' : x ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
  have hy' : y ∈ Icc (0:ℝ) 1 := ⟨hy, by linarith [hx.1]⟩
  rw [Hint_eq_J_sub_J hx' hy' hk, J_one_sub hk hy', J_one_sub hk hx']
  ring

/-- The mirror image of `Hint_eq_of_half_le`: for `y ∈ [1 / 2, 1]`, `0 ≤ x`, `x + y ≤ 1` and
`k < 1`, `Hint x y k = J (1 - y) k - J x k`. -/
theorem Hint_eq_of_half_le' (hy : y ∈ Icc (1 / 2 : ℝ) 1) (hx : 0 ≤ x) (hxy : x + y ≤ 1)
    (hk : k < 1) : Hint x y k = J (1 - y) k - J x k :=
  Hint_eq_J_sub_J ⟨hx, by linarith [hy.1]⟩ ⟨by linarith [hy.1], hy.2⟩ hk

/-- The integral `betaInt` of `Auctions.Partnership.Extremal.Closed` in terms of `J`: for
`x ∈ [0, 1 / 2]` and `k < 1`, `betaInt x k = 2 * (J (1 / 2) k - J x k)`. -/
theorem betaInt_eq_two_mul (hx : x ∈ Icc (0:ℝ) (1 / 2)) (hk : k < 1) :
    betaInt x k = 2 * (J (1 / 2) k - J x k) := by
  rw [← Hint_self, Hint_eq_of_le_half hx hx hk]
  ring

/-- Sanity check: the hypothesis `k < 1` of `betaInt_eq_two_mul` cannot be dropped.  For
`k = 1` the integrand `t⁻¹ * (1 - t)⁻¹` is not interval integrable from `0` to any `z ∈ (0, 1)`,
so `J z 1 = 0`, while `betaInt (1 / 4) 1 > 0`. -/
example : betaInt (1 / 4) 1 ≠ 2 * (J (1 / 2) 1 - J (1 / 4) 1) := by
  have hJ : ∀ z : ℝ, 0 < z → z < 1 → J z 1 = 0 := fun z hz0 hz1 => by
    refine intervalIntegral.integral_undef fun h => ?_
    have h2 : IntervalIntegrable
        (fun t : ℝ => t ^ (-(1:ℝ)) * (1 - t) ^ (-(1:ℝ)) * (1 - t)) volume 0 z :=
      h.mul_continuousOn (by fun_prop)
    have h3 : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 0 z := by
      refine h2.congr_ae ?_
      rw [uIoc_of_le hz0.le]
      refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht => ?_)
      have h1t : (1 - t) ≠ 0 := by linarith [ht.2]
      simp only [Real.rpow_neg_one]
      field_simp
    rcases intervalIntegrable_inv_iff.1 h3 with h0 | h0
    · exact hz0.ne h0
    · exact h0 left_mem_uIcc
  rw [hJ _ (by norm_num) (by norm_num), hJ _ (by norm_num) (by norm_num)]
  have hpos : 0 < betaInt (1 / 4) 1 := by
    unfold betaInt
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (intervalIntegrable_betaIntegrand (by norm_num) (by norm_num) 1) (fun t ht => ?_)
      (by norm_num)
    exact mul_pos (Real.rpow_pos_of_pos (by linarith [ht.1]) _)
      (Real.rpow_pos_of_pos (by linarith [ht.2]) _)
  simpa using hpos.ne'

/-- Sanity check: for `k = 0` the integrand is `1` and `J z 0 = z`. -/
example (z : ℝ) : J z 0 = z := by
  simp [J]

/-- Sanity check: `Hint x y 0 = 1 - y - x`, in agreement with
`2 * J (1 / 2) 0 - J x 0 - J y 0`. -/
example (x y : ℝ) : Hint x y 0 = 1 - y - x ∧ 2 * J (1 / 2) 0 - J x 0 - J y 0 = 1 - y - x := by
  constructor
  · simp [Hint]
  · simp [J]
    ring

end Extremal

end Auctions
