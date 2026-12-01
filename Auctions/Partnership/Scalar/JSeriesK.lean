/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Scalar.HarmBounds
import Auctions.Partnership.Scalar.JKBasic
import Auctions.Partnership.Scalar.JSeries

/-!
# Series bounds for the derivative in `k` of the incomplete beta integral

For `0 < k < 1` and `0 ≤ z ≤ 1 / 2` this file bounds the integral
`Extremal.JK z k = ∫ t in 0..z, -log (t * (1 - t)) * (t ^ (-k) * (1 - t) ^ (-k))` (the
derivative in `k` of `Extremal.J z k`, see `Extremal.hasDerivAt_J_k`) from both sides by finite
sums, with `c n = Extremal.binomCoeff k n` and `h n = Extremal.harm k n`:

* `Extremal.JK_lower`:
  `z ^ (1 - k) * ∑ n < N, c n * z ^ n / (n + 1 - k) * (h n + 1 / (n + 1 - k) - log z) ≤ JK z k`;
* `Extremal.JK_upper`: `JK z k` is at most the same sum plus the remainder
  `z ^ (1 - k) * (2 * z ^ N / (N + 1 - k) * (1 / k + N + 1 + 1 / (N + 1 - k) - log z))`.

The finite sums are the truncations of the series
`z ^ (1 - k) * ∑ n, c n * z ^ n / (n + 1 - k) * (h n + 1 / (n + 1 - k) - log z)`, the termwise
derivative in `k` of the series of `J`.  The series itself and its convergence to `JK z k` are
not formalized; only the two bounds above are proved.

Method, as for `Auctions.Partnership.Scalar.JSeries`, without an infinite series.  For
`0 < t < 1` the integrand is `t ^ (-k)` times
`-log t * (1 - t) ^ (-k) + -log (1 - t) * (1 - t) ^ (-k)`
(`Extremal.logBetaIntegrand_eq_add`).  The first factor `(1 - t) ^ (-k)` is bounded by the
partial sums of the binomial series (`Auctions.Partnership.Scalar.BinomBounds`), and
`-log (1 - t) * (1 - t) ^ (-k)` by the polynomials with coefficients `c n * h n`
(`Auctions.Partnership.Scalar.HarmBounds`).  The resulting comparison functions
`Extremal.logCompare` are integrated termwise, with
`∫ t in 0..z, t ^ (-k) * (-log t * t ^ n) = z ^ (1 - k) * z ^ n / (n + 1 - k) *
  (1 / (n + 1 - k) - log z)` (`Extremal.integral_rpow_neg_mul_neg_log_mul_pow`).
-/

open MeasureTheory Set

open scoped Interval

namespace Auctions

namespace Extremal

variable {z k : ℝ}

/-- The comparison integrand of this file: `t ^ (-k)` times
`-log t * (∑ n < N, a n * t ^ n + α * t ^ N) + (∑ n < N, b n * t ^ n + β * t ^ N)`. -/
noncomputable def logCompare (k : ℝ) (a b : ℕ → ℝ) (α β : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  t ^ (-k) * (-Real.log t * (∑ n ∈ Finset.range N, a n * t ^ n + α * t ^ N))
    + t ^ (-k) * (∑ n ∈ Finset.range N, b n * t ^ n + β * t ^ N)

/-- For `k < 1` and `z ∈ [0, 1]`, the product of `t ↦ t ^ (-k) * -log t` and a function that is
continuous on `[0, z]` is interval integrable from `0` to `z`.

Proof.  `(intervalIntegrable_log_mul_rpow_neg hk hz).neg.mul_continuousOn hg` is the statement
for `t ↦ -(log t * t ^ (-k)) * g t`, and the two functions are equal. -/
theorem intervalIntegrable_rpow_neg_mul_neg_log_mul {g : ℝ → ℝ} (hk : k < 1)
    (hz : z ∈ Icc (0:ℝ) 1) (hg : ContinuousOn g [[0, z]]) :
    IntervalIntegrable (fun t : ℝ => t ^ (-k) * (-Real.log t * g t)) volume 0 z := by
  have h := (intervalIntegrable_log_mul_rpow_neg hk hz).neg.mul_continuousOn hg
  have e : (fun t : ℝ => t ^ (-k) * (-Real.log t * g t)) =
      fun t : ℝ => (-fun t : ℝ => Real.log t * t ^ (-k)) t * g t := by
    funext t
    simp only [Pi.neg_apply]
    ring
  rw [e]
  exact h

/-- For `0 < p` and `0 < t` the function `G s = s ^ p / p * (1 / p - log s)` has the derivative
`-log t * t ^ (p - 1)` at `t`.

Proof.  `(Real.hasDerivAt_rpow_const (Or.inl ht.ne')).div_const p` gives the derivative
`p * t ^ (p - 1) / p` of `s ↦ s ^ p / p`, and `(Real.hasDerivAt_log ht.ne').const_sub (1 / p)`
the derivative `-t⁻¹` of the second factor.  `HasDerivAt.mul`, `convert … using 1`; then
`t ^ p = t ^ (p - 1) * t` (`Real.rpow_sub_one ht.ne'`), `field_simp` and `ring`:
`t ^ (p - 1) * (1 / p - log t) - t ^ (p - 1) / p = -log t * t ^ (p - 1)`. -/
theorem hasDerivAt_logPowAntideriv {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => s ^ p / p * (1 / p - Real.log s))
      (-Real.log t * t ^ (p - 1)) t := by
  have h1 := ((Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')).div_const p).mul
    ((Real.hasDerivAt_log ht.ne').const_sub (1 / p))
  convert h1 using 1
  rw [Real.rpow_sub_one ht.ne']
  field_simp
  ring

/-- For `0 < p` the function `G s = s ^ p / p * (1 / p - log s)` is continuous on `[0, ∞)`.

Proof.  At `s > 0`: `(hasDerivAt_logPowAntideriv hp hs).continuousAt.continuousWithinAt`.
At `0`: by `continuousWithinAt_Ioi_iff_Ici` it is enough that `G s → G 0 = 0`
(`Real.zero_rpow hp.ne'`) as `s → 0` in `𝓝[>] 0`.  Write
`G s = s ^ p * (1 / p ^ 2) - Real.log s * s ^ p * (1 / p)`; `s ^ p → 0`
(`(Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto` restricted by
`tendsto_nhdsWithin_of_tendsto_nhds`, with `Real.zero_rpow`) and `log s * s ^ p → 0`
(`tendsto_log_mul_rpow_nhdsGT_zero hp`); `Filter.Tendsto.mul_const`, `Filter.Tendsto.sub`,
`Filter.Tendsto.congr`. -/
theorem continuousOn_logPowAntideriv {p : ℝ} (hp : 0 < p) :
    ContinuousOn (fun s : ℝ => s ^ p / p * (1 / p - Real.log s)) (Ici 0) := by
  intro s hs
  rcases (mem_Ici.1 hs).eq_or_lt with rfl | hs0
  · have h1 : Filter.Tendsto (fun s : ℝ => s ^ p) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have := (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto
      rw [Real.zero_rpow hp.ne'] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    have h3 := (h1.mul_const (1 / p ^ 2)).sub ((tendsto_log_mul_rpow_nhdsGT_zero hp).mul_const
      (1 / p))
    simp only [zero_mul, sub_zero] at h3
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
    have h0 : (0:ℝ) ^ p / p * (1 / p - Real.log 0) = 0 := by simp [Real.zero_rpow hp.ne']
    rw [h0]
    refine h3.congr fun s => ?_
    field_simp
  · exact (hasDerivAt_logPowAntideriv hp hs0).continuousAt.continuousWithinAt

/-- For `k < 1` and `z ∈ [0, 1]`,
`∫ t in 0..z, t ^ (-k) * (-log t * t ^ n) =
  z ^ (1 - k) * z ^ n / (n + 1 - k) * (1 / (n + 1 - k) - log z)`.

Proof.  Put `p = n + 1 - k > 0` and `G t = t ^ p / p * (1 / p - log t)`.  On `Ioo 0 z`, `G` has
the derivative `-log t * t ^ (p - 1) = t ^ (-k) * (-log t * t ^ n)`
(`hasDerivAt_logPowAntideriv`, `Real.rpow_add_natCast`), `G` is continuous on `Icc 0 z`
(`continuousOn_logPowAntideriv`), and the integrand is interval integrable
(`intervalIntegrable_rpow_neg_mul_neg_log_mul` with `g = (· ^ n)`).  By
`intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le` the integral is `G z - G 0 = G z`, and
`z ^ p = z ^ (1 - k) * z ^ n` (`Real.rpow_add_natCast` for `0 < z`; both sides vanish for
`z = 0`). -/
theorem integral_rpow_neg_mul_neg_log_mul_pow (hk : k < 1) (hz : z ∈ Icc (0:ℝ) 1) (n : ℕ) :
    ∫ t in (0:ℝ)..z, t ^ (-k) * (-Real.log t * t ^ n) =
      z ^ (1 - k) * z ^ n / (n + 1 - k) * (1 / (n + 1 - k) - Real.log z) := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hp : (0:ℝ) < n + 1 - k := by linarith
  have hint := intervalIntegrable_rpow_neg_mul_neg_log_mul (g := fun t : ℝ => t ^ n) hk hz
    (by fun_prop)
  have key : ∀ t ∈ Ioo (0:ℝ) z,
      HasDerivAt (fun s : ℝ => s ^ ((n:ℝ) + 1 - k) / (n + 1 - k) * (1 / (n + 1 - k) - Real.log s))
        (t ^ (-k) * (-Real.log t * t ^ n)) t := by
    intro t ht
    convert hasDerivAt_logPowAntideriv hp ht.1 using 1
    rw [show (n:ℝ) + 1 - k - 1 = -k + n by ring, Real.rpow_add_natCast ht.1.ne']
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.1
    ((continuousOn_logPowAntideriv hp).mono Icc_subset_Ici_self) key hint]
  rw [Real.zero_rpow hp.ne', zero_div, zero_mul, sub_zero]
  rcases hz.1.eq_or_lt with rfl | hz0
  · simp [Real.zero_rpow hp.ne', Real.zero_rpow (sub_pos.2 hk).ne']
  · rw [show (n:ℝ) + 1 - k = 1 - k + n by ring, Real.rpow_add_natCast hz0.ne']

/-- Termwise integration against `t ^ (-k) * -log t` for an arbitrary coefficient sequence: for
`k < 1` and `z ∈ [0, 1]`,
`∫ t in 0..z, t ^ (-k) * (-log t * ∑ n < N, a n * t ^ n) =
  z ^ (1 - k) * ∑ n < N, a n * z ^ n / (n + 1 - k) * (1 / (n + 1 - k) - log z)`.

Proof.  As for `integral_rpow_neg_mul_sum`: rewrite the integrand as
`∑ n < N, a n * (t ^ (-k) * (-log t * t ^ n))` (`Finset.mul_sum`, `ring`); each term is interval
integrable (`intervalIntegrable_rpow_neg_mul_neg_log_mul` with a power, `.const_mul`), so
`intervalIntegral.integral_finsetSum` and `intervalIntegral.integral_const_mul` reduce the
claim to `integral_rpow_neg_mul_neg_log_mul_pow`; `Finset.mul_sum`, `Finset.sum_congr`,
`ring`. -/
theorem integral_rpow_neg_mul_neg_log_mul_sum (a : ℕ → ℝ) (hk : k < 1) (hz : z ∈ Icc (0:ℝ) 1)
    (N : ℕ) :
    ∫ t in (0:ℝ)..z, t ^ (-k) * (-Real.log t * ∑ n ∈ Finset.range N, a n * t ^ n) =
      z ^ (1 - k) * ∑ n ∈ Finset.range N,
        a n * z ^ n / (n + 1 - k) * (1 / (n + 1 - k) - Real.log z) := by
  have hint : ∀ n ∈ Finset.range N, IntervalIntegrable
      (fun t : ℝ => a n * (t ^ (-k) * (-Real.log t * t ^ n))) volume 0 z := fun n _ =>
    (intervalIntegrable_rpow_neg_mul_neg_log_mul (g := fun t : ℝ => t ^ n) hk hz
      (by fun_prop)).const_mul (a n)
  have e : (fun t : ℝ => t ^ (-k) * (-Real.log t * ∑ n ∈ Finset.range N, a n * t ^ n)) =
      fun t => ∑ n ∈ Finset.range N, a n * (t ^ (-k) * (-Real.log t * t ^ n)) := by
    funext t
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [e, intervalIntegral.integral_finsetSum hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_rpow_neg_mul_neg_log_mul_pow hk hz n]
  ring

/-- For `k < 1` and `z ∈ [0, 1]` the comparison integrand is interval integrable from `0` to
`z`.

Proof.  The first summand is `intervalIntegrable_rpow_neg_mul_neg_log_mul hk hz` and the
second is `intervalIntegrable_rpow_neg_mul hk`, each with a polynomial, which is continuous
(`fun_prop`, `Continuous.continuousOn`); `IntervalIntegrable.add`. -/
theorem intervalIntegrable_logCompare (a b : ℕ → ℝ) (α β : ℝ) (hk : k < 1) (hz : z ∈ Icc (0:ℝ) 1)
    (N : ℕ) : IntervalIntegrable (logCompare k a b α β N) volume 0 z := by
  have ca : Continuous fun t : ℝ => ∑ n ∈ Finset.range N, a n * t ^ n + α * t ^ N :=
    ((continuous_finsetSum (f := fun n (t : ℝ) => a n * t ^ n) _ fun n _ => by fun_prop)).add
      (by fun_prop)
  have cb : Continuous fun t : ℝ => ∑ n ∈ Finset.range N, b n * t ^ n + β * t ^ N :=
    ((continuous_finsetSum (f := fun n (t : ℝ) => b n * t ^ n) _ fun n _ => by fun_prop)).add
      (by fun_prop)
  have h1 := intervalIntegrable_rpow_neg_mul_neg_log_mul hk hz ca.continuousOn
  have h2 := intervalIntegrable_rpow_neg_mul (a := 0) (b := z) hk cb.continuousOn
  exact h1.add h2

/-- The integral of the comparison integrand: for `k < 1` and `z ∈ [0, 1]`,
`∫ t in 0..z, logCompare k a b α β N t = z ^ (1 - k) *
  (∑ n < N, z ^ n / (n + 1 - k) * (a n * (1 / (n + 1 - k) - log z) + b n)
    + z ^ N / (N + 1 - k) * (α * (1 / (N + 1 - k) - log z) + β))`.

Proof.  Split the integrand into four pieces (`mul_add`, `intervalIntegral.integral_add`
with the integrability statements of the proof of `intervalIntegrable_logCompare`):
`integral_rpow_neg_mul_neg_log_mul_sum a`, `integral_rpow_neg_mul_neg_log_mul_pow` (times `α`,
`intervalIntegral.integral_const_mul` after `mul_left_comm`), `integral_rpow_neg_mul_sum b` and
`integral_rpow_neg_mul_pow` (times `β`).  Collect the two sums with `Finset.sum_add_distrib`
and `Finset.mul_sum`; `ring`. -/
theorem integral_logCompare (a b : ℕ → ℝ) (α β : ℝ) (hk : k < 1) (hz : z ∈ Icc (0:ℝ) 1) (N : ℕ) :
    ∫ t in (0:ℝ)..z, logCompare k a b α β N t =
      z ^ (1 - k) * (∑ n ∈ Finset.range N,
          z ^ n / (n + 1 - k) * (a n * (1 / (n + 1 - k) - Real.log z) + b n)
        + z ^ N / (N + 1 - k) * (α * (1 / (N + 1 - k) - Real.log z) + β)) := by
  have h1 : IntervalIntegrable
      (fun t : ℝ => t ^ (-k) * (-Real.log t * ∑ n ∈ Finset.range N, a n * t ^ n)) volume 0 z :=
    intervalIntegrable_rpow_neg_mul_neg_log_mul
      (g := fun t : ℝ => ∑ n ∈ Finset.range N, a n * t ^ n) hk hz
      (continuous_finsetSum _ fun n _ => by fun_prop).continuousOn
  have h2 : IntervalIntegrable (fun t : ℝ => α * (t ^ (-k) * (-Real.log t * t ^ N))) volume 0 z :=
    (intervalIntegrable_rpow_neg_mul_neg_log_mul (g := fun t : ℝ => t ^ N) hk hz
      (by fun_prop)).const_mul α
  have h3 : IntervalIntegrable
      (fun t : ℝ => t ^ (-k) * ∑ n ∈ Finset.range N, b n * t ^ n) volume 0 z :=
    intervalIntegrable_rpow_neg_mul (a := 0) (b := z)
      (g := fun t : ℝ => ∑ n ∈ Finset.range N, b n * t ^ n) hk
      (continuous_finsetSum _ fun n _ => by fun_prop).continuousOn
  have h4 : IntervalIntegrable (fun t : ℝ => β * (t ^ (-k) * t ^ N)) volume 0 z :=
    (intervalIntegrable_rpow_neg_mul (a := 0) (b := z) (g := fun t : ℝ => t ^ N) hk
      (by fun_prop)).const_mul β
  have h12 : IntervalIntegrable (fun t : ℝ => t ^ (-k) * (-Real.log t *
      ∑ n ∈ Finset.range N, a n * t ^ n) + α * (t ^ (-k) * (-Real.log t * t ^ N))) volume 0 z :=
    h1.add h2
  have h34 : IntervalIntegrable (fun t : ℝ => t ^ (-k) * ∑ n ∈ Finset.range N, b n * t ^ n +
      β * (t ^ (-k) * t ^ N)) volume 0 z :=
    h3.add h4
  have e : logCompare k a b α β N = fun t : ℝ =>
      (t ^ (-k) * (-Real.log t * ∑ n ∈ Finset.range N, a n * t ^ n)
        + α * (t ^ (-k) * (-Real.log t * t ^ N)))
      + (t ^ (-k) * ∑ n ∈ Finset.range N, b n * t ^ n + β * (t ^ (-k) * t ^ N)) := by
    funext t
    simp only [logCompare]
    ring
  rw [e, intervalIntegral.integral_add h12 h34, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_add h3 h4, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_rpow_neg_mul_neg_log_mul_sum a hk hz N,
    integral_rpow_neg_mul_neg_log_mul_pow hk hz N, integral_rpow_neg_mul_sum b hk hz.1 N,
    integral_rpow_neg_mul_pow hk hz.1 N]
  have hs : ∑ n ∈ Finset.range N,
      z ^ n / (n + 1 - k) * (a n * (1 / (n + 1 - k) - Real.log z) + b n) =
      ∑ n ∈ Finset.range N, a n * z ^ n / (n + 1 - k) * (1 / (n + 1 - k) - Real.log z)
        + ∑ n ∈ Finset.range N, b n * z ^ n / (n + 1 - k) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [hs]
  ring

/-- The comparison integrand with the partial sums and no remainder is a lower bound for the
integrand of `JK`: for `0 < k` and `0 < t < 1`.

Proof.  Unfold `logCompare` (`zero_mul`, `add_zero`) and rewrite the right side with
`logBetaIntegrand_eq_add`.  First summand: `∑ n < N, c n * t ^ n ≤ (1 - t) ^ (-k)`
(`sum_range_binomCoeff_le hk.le`), multiplied by `-log t ≥ 0` (`Real.log_nonpos`) and by
`t ^ (-k) ≥ 0`.  Second summand: `sum_harmCoeff_le hk`, multiplied by `t ^ (-k) ≥ 0`.
`add_le_add`. -/
theorem logCompare_le_logBetaIntegrand (hk : 0 < k) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (N : ℕ) :
    logCompare k (binomCoeff k) (harmCoeff k) 0 0 N t ≤
      -Real.log (t * (1 - t)) * (t ^ (-k) * (1 - t) ^ (-k)) := by
  rw [logBetaIntegrand_eq_add ⟨ht0, ht1⟩ k]
  simp only [logCompare, zero_mul, add_zero]
  have hpow : 0 ≤ t ^ (-k) := Real.rpow_nonneg ht0.le _
  have hlog : 0 ≤ -Real.log t := neg_nonneg.2 (Real.log_nonpos ht0.le ht1.le)
  have hA := sum_range_binomCoeff_le hk.le ht0.le ht1 N
  have hB := sum_harmCoeff_le hk ht0.le ht1 N
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA hlog) hpow)
    (mul_le_mul_of_nonneg_left hB hpow)

/-- The comparison integrand with the remainders `2 * t ^ N` and `2 * (1 / k + N + 1) * t ^ N`
is an upper bound for the integrand of `JK`: for `0 < k < 1` and `0 < t ≤ 1 / 2`.

Proof.  Rewrite the left side with `logBetaIntegrand_eq_add`.  First summand:
`(1 - t) ^ (-k) ≤ ∑ n < N, c n * t ^ n + 2 * t ^ N` (`rpow_neg_le_sum_add_two_mul`), multiplied
by `-log t ≥ 0` and by `t ^ (-k) ≥ 0`.  Second summand: `le_sum_harmCoeff_add_two_mul`,
multiplied by `t ^ (-k) ≥ 0`.  `add_le_add`. -/
theorem logBetaIntegrand_le_logCompare (hk : k ∈ Ioo (0:ℝ) 1) {t : ℝ} (ht0 : 0 < t)
    (ht2 : t ≤ 1 / 2) (N : ℕ) :
    -Real.log (t * (1 - t)) * (t ^ (-k) * (1 - t) ^ (-k)) ≤
      logCompare k (binomCoeff k) (harmCoeff k) 2 (2 * (1 / k + N + 1)) N t := by
  have ht1 : t < 1 := by linarith
  rw [logBetaIntegrand_eq_add ⟨ht0, ht1⟩ k]
  simp only [logCompare]
  have hpow : 0 ≤ t ^ (-k) := Real.rpow_nonneg ht0.le _
  have hlog : 0 ≤ -Real.log t := neg_nonneg.2 (Real.log_nonpos ht0.le ht1.le)
  have hA := rpow_neg_le_sum_add_two_mul hk.1.le hk.2.le ht0.le ht2 N
  have hB := le_sum_harmCoeff_add_two_mul hk.1 hk.2.le ht0.le ht2 N
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA hlog) hpow)
    (mul_le_mul_of_nonneg_left hB hpow)

/-- **Headline.** The lower series bound for the derivative in `k` of the incomplete beta
integral: for `z ∈ [0, 1 / 2]`, `0 < k < 1` and every `N`,
`z ^ (1 - k) * ∑ n < N, c n * z ^ n / (n + 1 - k) * (h n + 1 / (n + 1 - k) - log z) ≤ JK z k`,
where `c n = binomCoeff k n` and `h n = harm k n`.

Proof.  The left side is the integral of the comparison integrand `logCompare` with the partial
sums and no remainder (`integral_logCompare`), which is at most the integrand of `JK` on
`(0, z)` (`logCompare_le_logBetaIntegrand`). -/
theorem JK_lower {z k : ℝ} (hz : z ∈ Icc (0:ℝ) (1 / 2)) (hk : k ∈ Ioo (0:ℝ) 1) (N : ℕ) :
    z ^ (1 - k) * ∑ n ∈ Finset.range N, binomCoeff k n * z ^ n / (n + 1 - k) *
      (harm k n + 1 / (n + 1 - k) - Real.log z) ≤ JK z k := by
  have hz1 : z ∈ Icc (0:ℝ) 1 := ⟨hz.1, by linarith [hz.2]⟩
  have hI := integral_logCompare (binomCoeff k) (harmCoeff k) 0 0 hk.2 hz1 N
  have hmono : ∫ t in (0:ℝ)..z, logCompare k (binomCoeff k) (harmCoeff k) 0 0 N t ≤ JK z k :=
    intervalIntegral.integral_mono_on_of_le_Ioo hz.1
      (intervalIntegrable_logCompare _ _ 0 0 hk.2 hz1 N)
      (intervalIntegrable_logBetaIntegrand_of_mem hk.2 ⟨le_rfl, zero_le_one⟩ hz1)
      fun t ht => logCompare_le_logBetaIntegrand hk.1 ht.1 (by linarith [ht.2, hz.2]) N
  rw [hI] at hmono
  refine le_trans (le_of_eq ?_) hmono
  simp only [zero_mul, add_zero, mul_zero, harmCoeff]
  congr 1
  exact Finset.sum_congr rfl fun n _ => by ring

/-- **Headline.** The upper series bound for the derivative in `k` of the incomplete beta
integral: for `z ∈ [0, 1 / 2]`, `0 < k < 1` and every `N`,
`JK z k ≤ z ^ (1 - k) * (∑ n < N, c n * z ^ n / (n + 1 - k) * (h n + 1 / (n + 1 - k) - log z)
  + 2 * z ^ N / (N + 1 - k) * (1 / k + N + 1 + 1 / (N + 1 - k) - log z))`,
where `c n = binomCoeff k n` and `h n = harm k n`.

Proof.  The right side is the integral of the comparison integrand `logCompare` with the
remainders `2 * t ^ N` and `2 * (1 / k + N + 1) * t ^ N` (`integral_logCompare`), which is at
least the integrand of `JK` on `(0, z)` (`logBetaIntegrand_le_logCompare`). -/
theorem JK_upper {z k : ℝ} (hz : z ∈ Icc (0:ℝ) (1 / 2)) (hk : k ∈ Ioo (0:ℝ) 1) (N : ℕ) :
    JK z k ≤ z ^ (1 - k) * (∑ n ∈ Finset.range N, binomCoeff k n * z ^ n / (n + 1 - k) *
        (harm k n + 1 / (n + 1 - k) - Real.log z)
      + 2 * z ^ N / (N + 1 - k) * (1 / k + N + 1 + 1 / (N + 1 - k) - Real.log z)) := by
  have hz1 : z ∈ Icc (0:ℝ) 1 := ⟨hz.1, by linarith [hz.2]⟩
  have hI := integral_logCompare (binomCoeff k) (harmCoeff k) 2 (2 * (1 / k + N + 1)) hk.2 hz1 N
  have hmono : JK z k ≤
      ∫ t in (0:ℝ)..z, logCompare k (binomCoeff k) (harmCoeff k) 2 (2 * (1 / k + N + 1)) N t :=
    intervalIntegral.integral_mono_on_of_le_Ioo hz.1
      (intervalIntegrable_logBetaIntegrand_of_mem hk.2 ⟨le_rfl, zero_le_one⟩ hz1)
      (intervalIntegrable_logCompare _ _ _ _ hk.2 hz1 N)
      fun t ht => logBetaIntegrand_le_logCompare hk ht.1 (by linarith [ht.2, hz.2]) N
  rw [hI] at hmono
  refine le_trans hmono (le_of_eq ?_)
  simp only [harmCoeff]
  congr 1
  rw [show (2 * z ^ N / (N + 1 - k) * (1 / k + N + 1 + 1 / (N + 1 - k) - Real.log z) : ℝ) =
    z ^ N / (N + 1 - k) * (2 * (1 / (N + 1 - k) - Real.log z) + 2 * (1 / k + N + 1)) by ring]
  congr 1
  exact Finset.sum_congr rfl fun n _ => by ring

/-- Sanity check: for `N = 0` the lower bound is `0 ≤ JK z k`. -/
example {z k : ℝ} (hz : z ∈ Icc (0:ℝ) (1 / 2)) (hk : k ∈ Ioo (0:ℝ) 1) : 0 ≤ JK z k := by
  simpa using JK_lower hz hk 0

/-- Sanity check: for `N = 0` the upper bound is
`JK z k ≤ z ^ (1 - k) * (2 / (1 - k) * (1 / k + 1 + 1 / (1 - k) - log z))`. -/
example {z k : ℝ} (hz : z ∈ Icc (0:ℝ) (1 / 2)) (hk : k ∈ Ioo (0:ℝ) 1) :
    JK z k ≤ z ^ (1 - k) * (2 / (1 - k) * (1 / k + 1 + 1 / (1 - k) - Real.log z)) := by
  simpa using JK_upper hz hk 0

/-- Sanity check: the comparison integrand at `N = 0`. -/
example (k α β t : ℝ) (a b : ℕ → ℝ) :
    logCompare k a b α β 0 t = t ^ (-k) * (-Real.log t * α) + t ^ (-k) * β := by
  simp [logCompare]

end Extremal

end Auctions
