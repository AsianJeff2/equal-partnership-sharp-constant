/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib

/-!
# Termwise integration against `t ^ (-k)`

For `k < 1` and `0 ≤ z`, and for an arbitrary coefficient sequence `a : ℕ → ℝ`:

* `Extremal.integral_rpow_neg_mul_pow`:
  `∫ t in 0..z, t ^ (-k) * t ^ n = z ^ (1 - k) * z ^ n / (n + 1 - k)`;
* `Extremal.integral_rpow_neg_mul_sum`:
  `∫ t in 0..z, t ^ (-k) * ∑ n < N, a n * t ^ n = z ^ (1 - k) * ∑ n < N, a n * z ^ n / (n + 1 - k)`;
* `Extremal.sum_le_integral_rpow_neg_mul` and `Extremal.integral_rpow_neg_mul_le_sum_add`: if
  `∑ n < N, a n * t ^ n ≤ g t` on `[0, z]`, respectively
  `g t ≤ ∑ n < N, a n * t ^ n + C * t ^ N` on `[0, z]`, then the integral of `t ^ (-k) * g t`
  over `[0, z]` is at least, respectively at most, the termwise integral of the bound;
* `Extremal.sum_Ico_mul_pow_le` and `Extremal.sum_Ico_mul_pow_div_le`: geometric bounds for a
  block `∑ n ∈ [N, M), a n * u ^ n` and for the block `∑ n ∈ [N, M), a n * z ^ n / (n + 1 - k)`
  of the integrated series, for coefficients `a n ≤ 1`.

Nothing here refers to a particular series; the file imports mathlib only.
-/

open MeasureTheory Set
open scoped Interval

namespace Auctions

namespace Extremal

variable {z k u : ℝ}

/-- For `k < 1`, the product of `t ↦ t ^ (-k)` and a function that is continuous on the
interval between `a` and `b` is interval integrable from `a` to `b`. -/
theorem intervalIntegrable_rpow_neg_mul {g : ℝ → ℝ} {a b : ℝ} (hk : k < 1)
    (hg : ContinuousOn g [[a, b]]) :
    IntervalIntegrable (fun t : ℝ => t ^ (-k) * g t) volume a b :=
  (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn hg

/-- For `k < 1` and `0 ≤ z`,
`∫ t in 0..z, t ^ (-k) * t ^ n = z ^ (1 - k) * z ^ n / (n + 1 - k)`.

Proof sketch.  On `Ι 0 z = Ioc 0 z` (`uIoc_of_le hz`) one has `t > 0`, hence
`t ^ (-k) * t ^ n = t ^ (-k + n)` (`Real.rpow_add_natCast` with `t ≠ 0`); rewrite the integrand
with `intervalIntegral.integral_congr_ae` (`Filter.Eventually.of_forall`).  Then
`integral_rpow (Or.inl _)` with `-1 < -k + n` gives
`(z ^ (-k + n + 1) - 0 ^ (-k + n + 1)) / (-k + n + 1)`; `Real.zero_rpow` with
`-k + n + 1 ≠ 0`, and `z ^ (-k + n + 1) = z ^ (1 - k) * z ^ n` by `Real.rpow_add_natCast' hz`
(the exponent is `(1 - k) + n ≠ 0`; this form also covers `z = 0`).  The denominators agree by
`ring`. -/
theorem integral_rpow_neg_mul_pow (hk : k < 1) (hz : 0 ≤ z) (n : ℕ) :
    ∫ t in (0:ℝ)..z, t ^ (-k) * t ^ n = z ^ (1 - k) * z ^ n / (n + 1 - k) := by
  have hcongr : ∀ t ∈ Ι (0:ℝ) z, t ^ (-k) * t ^ n = t ^ (-k + n) := by
    intro t ht
    rw [uIoc_of_le hz] at ht
    rw [Real.rpow_add_natCast ht.1.ne']
  rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hcongr)]
  have hne : -k + (n:ℝ) + 1 ≠ 0 := by
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  rw [integral_rpow (Or.inl (by have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith)),
    Real.zero_rpow hne, sub_zero]
  have h1 : z ^ (-k + (n:ℝ) + 1) = z ^ (1 - k) * z ^ n := by
    rw [show -k + (n:ℝ) + 1 = (1 - k) + n by ring]
    exact Real.rpow_add_natCast' hz (by have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  rw [h1, show -k + (n:ℝ) + 1 = n + 1 - k by ring]

/-- Termwise integration against `t ^ (-k)` for an arbitrary coefficient sequence: for `k < 1`
and `0 ≤ z`,
`∫ t in 0..z, t ^ (-k) * ∑ n < N, a n * t ^ n = z ^ (1 - k) * ∑ n < N, a n * z ^ n / (n + 1 - k)`.

Proof sketch.  Rewrite the integrand as `∑ n < N, a n * (t ^ (-k) * t ^ n)`
(`Finset.mul_sum`, `mul_left_comm`).  Each term is interval integrable
(`(intervalIntegrable_rpow_neg_mul hk (continuous_pow n).continuousOn).const_mul (a n)`), so
`intervalIntegral.integral_finsetSum` and `intervalIntegral.integral_const_mul` reduce the claim
to `integral_rpow_neg_mul_pow hk hz n`; finish with `Finset.mul_sum`, `Finset.sum_congr` and
`ring`. -/
theorem integral_rpow_neg_mul_sum (a : ℕ → ℝ) (hk : k < 1) (hz : 0 ≤ z) (N : ℕ) :
    ∫ t in (0:ℝ)..z, t ^ (-k) * ∑ n ∈ Finset.range N, a n * t ^ n =
      z ^ (1 - k) * ∑ n ∈ Finset.range N, a n * z ^ n / (n + 1 - k) := by
  have hint : ∀ n ∈ Finset.range N, IntervalIntegrable
      (fun t : ℝ => a n * (t ^ (-k) * t ^ n)) volume 0 z := fun n _ =>
    (intervalIntegrable_rpow_neg_mul hk (continuous_pow n).continuousOn).const_mul (a n)
  have hfun : (fun t : ℝ => t ^ (-k) * ∑ n ∈ Finset.range N, a n * t ^ n) =
      fun t => ∑ n ∈ Finset.range N, a n * (t ^ (-k) * t ^ n) := by
    funext t
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [hfun, intervalIntegral.integral_finsetSum hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_rpow_neg_mul_pow hk hz n]
  ring

/-- Integration of a lower bound: for `k < 1` and `0 ≤ z`, if `t ↦ t ^ (-k) * g t` is interval
integrable on `[0, z]` and `∑ n < N, a n * t ^ n ≤ g t` for `t ∈ [0, z]`, then
`z ^ (1 - k) * ∑ n < N, a n * z ^ n / (n + 1 - k) ≤ ∫ t in 0..z, t ^ (-k) * g t`.

Proof sketch.  Rewrite the left side with `← integral_rpow_neg_mul_sum a hk hz N` and apply
`intervalIntegral.integral_mono_on hz` (the polynomial side is interval integrable by
`intervalIntegrable_rpow_neg_mul hk` and `fun_prop`/`Continuous.continuousOn`); pointwise use
`mul_le_mul_of_nonneg_left (h t ht) (Real.rpow_nonneg ht.1 _)`. -/
theorem sum_le_integral_rpow_neg_mul {a : ℕ → ℝ} {g : ℝ → ℝ} (hk : k < 1) (hz : 0 ≤ z) (N : ℕ)
    (hg : IntervalIntegrable (fun t : ℝ => t ^ (-k) * g t) volume 0 z)
    (h : ∀ t ∈ Icc (0:ℝ) z, ∑ n ∈ Finset.range N, a n * t ^ n ≤ g t) :
    z ^ (1 - k) * ∑ n ∈ Finset.range N, a n * z ^ n / (n + 1 - k) ≤
      ∫ t in (0:ℝ)..z, t ^ (-k) * g t := by
  rw [← integral_rpow_neg_mul_sum a hk hz N]
  have h1 : IntervalIntegrable
      (fun t : ℝ => t ^ (-k) * ∑ n ∈ Finset.range N, a n * t ^ n) volume 0 z :=
    intervalIntegrable_rpow_neg_mul hk
      (by fun_prop : Continuous fun t : ℝ => ∑ n ∈ Finset.range N, a n * t ^ n).continuousOn
  exact intervalIntegral.integral_mono_on hz h1 hg fun t ht =>
    mul_le_mul_of_nonneg_left (h t ht) (Real.rpow_nonneg ht.1 (-k))

/-- Integration of an upper bound with a remainder of order `t ^ N`: for `k < 1` and `0 ≤ z`,
if `t ↦ t ^ (-k) * g t` is interval integrable on `[0, z]` and
`g t ≤ ∑ n < N, a n * t ^ n + C * t ^ N` for `t ∈ [0, z]`, then
`∫ t in 0..z, t ^ (-k) * g t ≤
z ^ (1 - k) * (∑ n < N, a n * z ^ n / (n + 1 - k) + C * z ^ N / (N + 1 - k))`.

Proof.  By `integral_rpow_neg_mul_sum`, `integral_rpow_neg_mul_pow` and the linearity of the
integral (`intervalIntegral.integral_add`, `intervalIntegral.integral_const_mul`) the right side
is `∫ t in 0..z, (t ^ (-k) * ∑ n < N, a n * t ^ n + C * (t ^ (-k) * t ^ N))`; the claim follows
from `intervalIntegral.integral_mono_on`, the hypothesis multiplied by `t ^ (-k) ≥ 0`. -/
theorem integral_rpow_neg_mul_le_sum_add {a : ℕ → ℝ} {g : ℝ → ℝ} (hk : k < 1) (hz : 0 ≤ z)
    (N : ℕ) (C : ℝ) (hg : IntervalIntegrable (fun t : ℝ => t ^ (-k) * g t) volume 0 z)
    (h : ∀ t ∈ Icc (0:ℝ) z, g t ≤ ∑ n ∈ Finset.range N, a n * t ^ n + C * t ^ N) :
    ∫ t in (0:ℝ)..z, t ^ (-k) * g t ≤
      z ^ (1 - k) *
        (∑ n ∈ Finset.range N, a n * z ^ n / (n + 1 - k) + C * z ^ N / (N + 1 - k)) := by
  have h1 : IntervalIntegrable
      (fun t : ℝ => t ^ (-k) * ∑ n ∈ Finset.range N, a n * t ^ n) volume 0 z :=
    intervalIntegrable_rpow_neg_mul hk
      (by fun_prop : Continuous fun t : ℝ => ∑ n ∈ Finset.range N, a n * t ^ n).continuousOn
  have h2 : IntervalIntegrable (fun t : ℝ => C * (t ^ (-k) * t ^ N)) volume 0 z :=
    (intervalIntegrable_rpow_neg_mul hk (continuous_pow N).continuousOn).const_mul C
  have hR : z ^ (1 - k) *
      (∑ n ∈ Finset.range N, a n * z ^ n / (n + 1 - k) + C * z ^ N / (N + 1 - k)) =
      ∫ t in (0:ℝ)..z, (t ^ (-k) * ∑ n ∈ Finset.range N, a n * t ^ n + C * (t ^ (-k) * t ^ N)) := by
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
      integral_rpow_neg_mul_sum a hk hz N, integral_rpow_neg_mul_pow hk hz N]
    ring
  rw [hR]
  refine intervalIntegral.integral_mono_on hz hg (h1.add h2) fun t ht => ?_
  exact (mul_le_mul_of_nonneg_left (h t ht) (Real.rpow_nonneg ht.1 (-k))).trans_eq (by ring)

/-- A geometric bound for a block of a power series whose coefficients are at most `1`: for
`0 ≤ u < 1`, `∑ n ∈ [N, M), a n * u ^ n ≤ u ^ N / (1 - u)`.

Proof sketch.  Termwise `a n * u ^ n ≤ u ^ n` (`mul_le_of_le_one_left (pow_nonneg hu0 n)`), so
`Finset.sum_le_sum` reduces the claim to `geom_sum_Ico_le_of_lt_one hu0 hu1`. -/
theorem sum_Ico_mul_pow_le {a : ℕ → ℝ} (ha : ∀ n, a n ≤ 1) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (N M : ℕ) :
    ∑ n ∈ Finset.Ico N M, a n * u ^ n ≤ u ^ N / (1 - u) := by
  calc ∑ n ∈ Finset.Ico N M, a n * u ^ n ≤ ∑ n ∈ Finset.Ico N M, u ^ n :=
        Finset.sum_le_sum fun n _ => mul_le_of_le_one_left (pow_nonneg hu0 n) (ha n)
    _ ≤ u ^ N / (1 - u) := geom_sum_Ico_le_of_lt_one hu0 hu1

/-- The same bound for a block of the integrated series: for coefficients `a n ≤ 1`, `k < 1`
and `0 ≤ z ≤ 1 / 2`,
`∑ n ∈ [N, M), a n * z ^ n / (n + 1 - k) ≤ 2 * z ^ N / (N + 1 - k)`.

Proof sketch.  If `M ≤ N` the block is empty (`Finset.Ico_eq_empty`) and the right side is
nonnegative.  Otherwise, for `n ∈ Finset.Ico N M` one has `0 < N + 1 - k ≤ n + 1 - k`
(`Finset.mem_Ico`, `Nat.cast_le`) and `a n * z ^ n ≤ z ^ n`, so
`a n * z ^ n / (n + 1 - k) ≤ z ^ n / (n + 1 - k) ≤ z ^ n / (N + 1 - k)`
(`div_le_div_of_nonneg_right`, `div_le_div_of_nonneg_left` with `pow_nonneg hz0 n`).  Sum
(`Finset.sum_le_sum`, `← Finset.sum_div`), bound the geometric block by
`z ^ N / (1 - z) ≤ 2 * z ^ N` (`geom_sum_Ico_le_of_lt_one`, `div_le_iff₀`, `1 / 2 ≤ 1 - z`) and
divide by `N + 1 - k > 0` (`div_le_div_of_nonneg_right`). -/
theorem sum_Ico_mul_pow_div_le {a : ℕ → ℝ} (ha : ∀ n, a n ≤ 1) (hk : k < 1) (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1 / 2) (N M : ℕ) :
    ∑ n ∈ Finset.Ico N M, a n * z ^ n / (n + 1 - k) ≤ 2 * z ^ N / (N + 1 - k) := by
  have hN : (0:ℝ) < N + 1 - k := by
    have : (0:ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have hz1' : z < 1 := by linarith
  calc ∑ n ∈ Finset.Ico N M, a n * z ^ n / (n + 1 - k)
      ≤ ∑ n ∈ Finset.Ico N M, z ^ n / (N + 1 - k) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hNn : (N:ℝ) ≤ n := Nat.cast_le.mpr (Finset.mem_Ico.mp hn).1
        have hn' : (0:ℝ) < n + 1 - k := by linarith
        calc a n * z ^ n / (n + 1 - k) ≤ z ^ n / (n + 1 - k) :=
              div_le_div_of_nonneg_right (mul_le_of_le_one_left (pow_nonneg hz0 n) (ha n))
                hn'.le
          _ ≤ z ^ n / (N + 1 - k) :=
              div_le_div_of_nonneg_left (pow_nonneg hz0 n) hN (by linarith)
    _ = (∑ n ∈ Finset.Ico N M, z ^ n) / (N + 1 - k) := (Finset.sum_div _ _ _).symm
    _ ≤ 2 * z ^ N / (N + 1 - k) := by
        refine div_le_div_of_nonneg_right ?_ hN.le
        refine (geom_sum_Ico_le_of_lt_one hz0 hz1').trans ?_
        rw [div_le_iff₀ (by linarith)]
        have := pow_nonneg hz0 N
        nlinarith

/-- Sanity check: for `k = 0` and the coefficients `1, 1` the termwise formula is
`∫ t in 0..z, (1 + t) = z * (1 + z / 2)`. -/
example (hz : 0 ≤ z) :
    ∫ t in (0:ℝ)..z, t ^ (-(0:ℝ)) * ∑ n ∈ Finset.range 2, (fun _ : ℕ => (1:ℝ)) n * t ^ n =
      z * (1 + z / 2) := by
  rw [integral_rpow_neg_mul_sum _ zero_lt_one hz 2]
  simp [Finset.sum_range_succ]
  exact Or.inl (by norm_num)

end Extremal

end Auctions
