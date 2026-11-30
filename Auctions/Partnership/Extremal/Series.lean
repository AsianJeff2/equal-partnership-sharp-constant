/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Extremal.Closed

/-!
# A lower bound for the incomplete beta integral

For `0 ≤ k` and `0 ≤ u < 1`, the partial sums of the binomial series of `(1 - u) ^ (-k)` are
lower bounds: `∑ j ≤ N, c j * u ^ j ≤ (1 - u) ^ (-k)` with
`c j = ∏ i < j, (k + i) / (i + 1)` (`Extremal.sum_binomCoeff_le`).  Since
`τ * (1 - τ) = (1 - (1 - 2 * τ) ^ 2) / 4`, this gives a polynomial lower bound for the integrand
of `betaInt x k`, and after integration

`4 ^ k * ∑ j ≤ N, c j * (1 - 2 * x) ^ (2 * j + 1) / (2 * j + 1) ≤ betaInt x k`
(`Extremal.betaInt_ge`).
The truncated series is monotone in `1 - 2 * x` (`Extremal.sum_binomCoeff_odd_mono`), so it
can be evaluated at a rational lower bound of `1 - 2 * x`.
-/

open MeasureTheory Set

namespace Auctions

namespace Extremal

/-- The coefficient of `u ^ j` in the binomial series of `(1 - u) ^ (-k)`:
`k * (k + 1) * ⋯ * (k + j - 1) / j!`. -/
noncomputable def binomCoeff (k : ℝ) (j : ℕ) : ℝ :=
  ∏ i ∈ Finset.range j, (k + i) / (i + 1)

@[simp] theorem binomCoeff_zero (k : ℝ) : binomCoeff k 0 = 1 := by
  simp [binomCoeff]

theorem binomCoeff_succ (k : ℝ) (j : ℕ) :
    binomCoeff k (j + 1) = binomCoeff k j * ((k + j) / (j + 1)) := by
  unfold binomCoeff
  rw [Finset.prod_range_succ]

theorem binomCoeff_nonneg {k : ℝ} (hk : 0 ≤ k) (j : ℕ) : 0 ≤ binomCoeff k j :=
  Finset.prod_nonneg fun i _ => div_nonneg (add_nonneg hk (Nat.cast_nonneg i)) (by positivity)

/-- The partial sums `S` of the binomial series satisfy `(1 - u) * S' - k * S =
-(N + k) * c N * u ^ N`, where `S'` is the termwise derivative.

Proof sketch.  Induction on `N` with `Finset.sum_range_succ`.  For `N = 0` both sides are `-k`
(`simp`).  In the step, the new term contributes
`(1 - u) * (c (N + 1) * (N + 1) * u ^ N) - k * (c (N + 1) * u ^ (N + 1))`; rewrite
`c (N + 1) * (N + 1) = c N * (k + N)` (`binomCoeff_succ`, `field_simp`), `pow_succ`, and close
with `ring`/`linear_combination`. -/
theorem one_sub_mul_sum_deriv (k u : ℝ) (N : ℕ) :
    (1 - u) * ∑ j ∈ Finset.range (N + 1), binomCoeff k j * (j * u ^ (j - 1)) -
        k * ∑ j ∈ Finset.range (N + 1), binomCoeff k j * u ^ j =
      -((N + k) * binomCoeff k N * u ^ N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun j => binomCoeff k j * u ^ j)]
    have hc : binomCoeff k (N + 1) * ((N : ℝ) + 1) = binomCoeff k N * (k + N) := by
      rw [binomCoeff_succ]; field_simp
    have e : N + 1 - 1 = N := by omega
    rw [e]
    push_cast
    linear_combination ih + u ^ N * hc

/-- The derivative of `v ↦ (1 - v) ^ k * S v`, where `S` is a partial sum of the binomial
series, at a point `v < 1`: it is `-(1 - v) ^ (k - 1) * (N + k) * c N * v ^ N`.

Proof sketch.  `HasDerivAt.rpow_const` for `w ↦ 1 - w` (derivative `-1`, value `1 - v > 0`)
gives the derivative `-1 * k * (1 - v) ^ (k - 1)` of the first factor; the sum has the termwise
derivative `∑ j, c j * (j * v ^ (j - 1))` (`HasDerivAt.fun_sum`/`HasDerivAt.sum` with
`(hasDerivAt_pow j v).const_mul (binomCoeff k j)`).  `HasDerivAt.mul`, then convert
(`HasDerivAt.congr_deriv`/`convert ... using 1`): with
`(1 - v) ^ k = (1 - v) ^ (k - 1) * (1 - v)` (`Real.rpow_sub_one`, or `Real.rpow_add` with
`Real.rpow_one`, as `1 - v ≠ 0`), the derivative is
`(1 - v) ^ (k - 1) * ((1 - v) * S' - k * S)`, and the bracket is given by
`one_sub_mul_sum_deriv k v N`. -/
theorem hasDerivAt_rpow_mul_sum (k : ℝ) (N : ℕ) {v : ℝ} (hv : v < 1) :
    HasDerivAt
      (fun w : ℝ => (1 - w) ^ k * ∑ j ∈ Finset.range (N + 1), binomCoeff k j * w ^ j)
      (-((1 - v) ^ (k - 1) * ((N + k) * binomCoeff k N * v ^ N))) v := by
  have h1 : HasDerivAt (fun w : ℝ => 1 - w) (-1) v := by
    simpa using (hasDerivAt_id v).const_sub 1
  have h2 := h1.rpow_const (p := k) (Or.inl (by linarith))
  have h3 : HasDerivAt (fun w : ℝ => ∑ j ∈ Finset.range (N + 1), binomCoeff k j * w ^ j)
      (∑ j ∈ Finset.range (N + 1), binomCoeff k j * (j * v ^ (j - 1))) v := by
    have := HasDerivAt.fun_sum (u := Finset.range (N + 1))
      (fun j _ => (hasDerivAt_pow j v).const_mul (binomCoeff k j))
    simpa using this
  convert h2.mul h3 using 1
  have hpos : 0 < 1 - v := by linarith
  have hk : (1 - v) ^ k = (1 - v) ^ (k - 1) * (1 - v) := by
    rw [← Real.rpow_add_one hpos.ne']; ring_nf
  rw [hk]; linear_combination (-(1 - v) ^ (k - 1)) * one_sub_mul_sum_deriv k v N

/-- For `0 ≤ k` and `0 ≤ u < 1`, `(1 - u) ^ k * ∑ j ≤ N, c j * u ^ j ≤ 1`.

Proof sketch.  Let `F w = (1 - w) ^ k * ∑ j ∈ Finset.range (N + 1), binomCoeff k j * w ^ j`.  By
`hasDerivAt_rpow_mul_sum`, `F` is differentiable at every point of `Ico 0 1` (hence continuous
on it, `HasDerivAt.continuousAt.continuousWithinAt`), and its derivative there is nonpositive
(`HasDerivAt.deriv`; `Real.rpow_nonneg`, `binomCoeff_nonneg`, `pow_nonneg`).  So `F` is antitone
on `Ico 0 1` (`antitoneOn_of_deriv_nonpos (convex_Ico 0 1)`, interior `Ioo 0 1` by
`interior_Ico`), and `F u ≤ F 0 = 1` (`Finset.sum_range_succ'`, `binomCoeff_zero`, `simp`). -/
theorem rpow_mul_sum_le_one {k u : ℝ} (hk : 0 ≤ k) (hu0 : 0 ≤ u) (hu1 : u < 1) (N : ℕ) :
    (1 - u) ^ k * ∑ j ∈ Finset.range (N + 1), binomCoeff k j * u ^ j ≤ 1 := by
  set F : ℝ → ℝ := fun w => (1 - w) ^ k * ∑ j ∈ Finset.range (N + 1), binomCoeff k j * w ^ j
    with hF
  have hd : ∀ w ∈ Ico (0 : ℝ) 1, HasDerivAt F
      (-((1 - w) ^ (k - 1) * ((N + k) * binomCoeff k N * w ^ N))) w :=
    fun w hw => hasDerivAt_rpow_mul_sum k N hw.2
  have hanti : AntitoneOn F (Ico 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico 0 1)
      (fun w hw => (hd w hw).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ico]
      exact fun w hw => (hd w (Ioo_subset_Ico_self hw)).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro w hw
      rw [(hd w (Ioo_subset_Ico_self hw)).deriv, neg_nonpos]
      have h1 : 0 ≤ (1 - w) ^ (k - 1) := Real.rpow_nonneg (by linarith [hw.2]) _
      have h2 : 0 ≤ (N + k) * binomCoeff k N * w ^ N :=
        mul_nonneg (mul_nonneg (by positivity) (binomCoeff_nonneg hk N)) (pow_nonneg hw.1.le _)
      positivity
  have h0 : F 0 = 1 := by
    simp only [hF, sub_zero, Real.one_rpow, one_mul]
    rw [Finset.sum_range_succ']
    simp
  have := hanti ⟨le_refl 0, zero_lt_one⟩ ⟨hu0, hu1⟩ hu0
  rw [h0] at this
  exact this

/-- The partial sums of the binomial series of `(1 - u) ^ (-k)` are lower bounds on `[0, 1)`.

Proof sketch.  `rpow_mul_sum_le_one` and division by `(1 - u) ^ k > 0`
(`Real.rpow_pos_of_pos`): `Real.rpow_neg (sub_nonneg.2 hu1.le)`, then `le_inv_iff₀`-type
rewriting, or `le_of_mul_le_mul_left` after `mul_inv_cancel₀`. -/
theorem sum_binomCoeff_le {k u : ℝ} (hk : 0 ≤ k) (hu0 : 0 ≤ u) (hu1 : u < 1) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), binomCoeff k j * u ^ j ≤ (1 - u) ^ (-k) := by
  have hp : 0 < (1 - u) ^ k := Real.rpow_pos_of_pos (by linarith) k
  rw [Real.rpow_neg (by linarith), inv_eq_one_div, le_div_iff₀ hp, mul_comm]
  exact rpow_mul_sum_le_one hk hu0 hu1 N

/-- A polynomial lower bound for the integrand of the incomplete beta integral: for
`0 < τ < 1`,
`4 ^ k * ∑ j ≤ N, c j * (1 - 2 * τ) ^ (2 * j) ≤ τ ^ (-k) * (1 - τ) ^ (-k)`.

Proof sketch.  `τ ^ (-k) * (1 - τ) ^ (-k) = (τ * (1 - τ)) ^ (-k)` (`Real.mul_rpow`), and
`τ * (1 - τ) = (1 - (1 - 2 * τ) ^ 2) / 4` (`ring`), so the right side is
`4 ^ k * (1 - (1 - 2 * τ) ^ 2) ^ (-k)` (`Real.div_rpow`, `Real.rpow_neg`, `inv_inv`).  Apply
`sum_binomCoeff_le` with `u = (1 - 2 * τ) ^ 2 ∈ [0, 1)` (`nlinarith`), rewriting
`((1 - 2 * τ) ^ 2) ^ j = (1 - 2 * τ) ^ (2 * j)` with `pow_mul`, and multiply by
`4 ^ k ≥ 0`. -/
theorem sum_le_betaIntegrand {k τ : ℝ} (hk : 0 ≤ k) (hτ0 : 0 < τ) (hτ1 : τ < 1) (N : ℕ) :
    4 ^ k * ∑ j ∈ Finset.range (N + 1), binomCoeff k j * (1 - 2 * τ) ^ (2 * j) ≤
      τ ^ (-k) * (1 - τ) ^ (-k) := by
  set u := (1 - 2 * τ) ^ 2 with hu
  have hu0 : 0 ≤ u := sq_nonneg _
  have hu1 : u < 1 := by rw [hu]; nlinarith
  have e : τ ^ (-k) * (1 - τ) ^ (-k) = 4 ^ k * (1 - u) ^ (-k) := by
    rw [← Real.mul_rpow hτ0.le (by linarith)]
    have : τ * (1 - τ) = (1 - u) / 4 := by rw [hu]; ring
    rw [this, Real.div_rpow (by linarith) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4),
      div_inv_eq_mul, mul_comm]
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := sum_binomCoeff_le hk hu0 hu1 N
  simpa only [hu, ← pow_mul] using this

/-- `∫ τ in x..(1 - x), (1 - 2 * τ) ^ (2 * j) = (1 - 2 * x) ^ (2 * j + 1) / (2 * j + 1)`. -/
theorem integral_one_sub_two_mul_pow (x : ℝ) (j : ℕ) :
    ∫ τ in x..(1 - x), (1 - 2 * τ) ^ (2 * j) =
      (1 - 2 * x) ^ (2 * j + 1) / (2 * (j : ℝ) + 1) := by
  have h := intervalIntegral.integral_comp_sub_mul (a := x) (b := 1 - x)
    (fun τ : ℝ => τ ^ (2 * j)) (c := 2) (by norm_num) 1
  have e : (1 : ℝ) - 2 * (1 - x) = -(1 - 2 * x) := by ring
  rw [h, integral_pow, e, Odd.neg_pow ⟨j, rfl⟩, smul_eq_mul]
  have hj : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- A lower bound for the incomplete beta integral by a truncated series: for `0 < x < 1 / 2`
and `0 ≤ k`,
`4 ^ k * ∑ j ≤ N, c j * (1 - 2 * x) ^ (2 * j + 1) / (2 * j + 1) ≤ betaInt x k`.

Proof sketch.  `intervalIntegral.integral_mono_on` on `[x, 1 - x]` with `sum_le_betaIntegrand`
(the polynomial is continuous, hence interval integrable; the integrand of `betaInt` is interval
integrable by `intervalIntegrable_betaIntegrand`).  The integral of the polynomial:
`intervalIntegral.integral_const_mul`, `intervalIntegral.integral_finsetSum`, and for each `j`
`integral_one_sub_two_mul_pow x j`; `mul_div_assoc`. -/
theorem betaInt_ge {x k : ℝ} (hx : 0 < x) (hx2 : x < 1 / 2) (hk : 0 ≤ k) (N : ℕ) :
    4 ^ k * ∑ j ∈ Finset.range (N + 1),
        binomCoeff k j * (1 - 2 * x) ^ (2 * j + 1) / (2 * j + 1) ≤ betaInt x k := by
  have hint : ∫ τ in x..(1 - x),
      4 ^ k * ∑ j ∈ Finset.range (N + 1), binomCoeff k j * (1 - 2 * τ) ^ (2 * j) =
      4 ^ k * ∑ j ∈ Finset.range (N + 1),
        binomCoeff k j * (1 - 2 * x) ^ (2 * j + 1) / (2 * j + 1) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_one_sub_two_mul_pow, mul_div_assoc]
    · intro j _
      exact (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [← hint, betaInt]
  refine intervalIntegral.integral_mono_on (by linarith)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (intervalIntegrable_betaIntegrand hx hx2.le k) fun τ hτ => ?_
  exact sum_le_betaIntegrand hk (hx.trans_le hτ.1) (by linarith [hτ.2]) N

/-- The truncated series of `betaInt_ge` is monotone in `1 - 2 * x`: for `0 ≤ k` and
`0 ≤ u ≤ v`, `∑ j ≤ N, c j * u ^ (2 * j + 1) / (2 * j + 1) ≤
∑ j ≤ N, c j * v ^ (2 * j + 1) / (2 * j + 1)`. -/
theorem sum_binomCoeff_odd_mono {k u v : ℝ} (hk : 0 ≤ k) (hu : 0 ≤ u) (huv : u ≤ v) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), binomCoeff k j * u ^ (2 * j + 1) / (2 * j + 1) ≤
      ∑ j ∈ Finset.range (N + 1), binomCoeff k j * v ^ (2 * j + 1) / (2 * j + 1) :=
  Finset.sum_le_sum fun j _ =>
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu huv _) (binomCoeff_nonneg hk j))
      (by positivity)

/-- Sanity check: the first coefficients are `1`, `k` and `k * (k + 1) / 2`. -/
example (k : ℝ) :
    binomCoeff k 0 = 1 ∧ binomCoeff k 1 = k ∧ binomCoeff k 2 = k * (k + 1) / 2 := by
  refine ⟨by simp, by simp [binomCoeff], ?_⟩
  simp [binomCoeff, Finset.prod_range_succ]
  ring

end Extremal

end Auctions
