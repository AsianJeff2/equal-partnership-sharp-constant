/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Scalar.BinomBounds

/-!
# Pointwise bounds for the derivative in `k` of the binomial series

Let `c n = Extremal.binomCoeff k n`, `h n = Extremal.harm k n = ∑ i < n, 1 / (k + i)` and
`L u = -log (1 - u) * (1 - u) ^ (-k)`, the derivative in `k` of `(1 - u) ^ (-k)`.  This file
proves two-sided bounds for `L` by the polynomials `∑ n < N, c n * h n * u ^ n`.  (These are the
partial sums of the power series of `L`, obtained by differentiating the binomial series
termwise in `k`; that series and the termwise differentiation are motivation only and are not
formalized here.)

* `Extremal.sum_harmCoeff_le`: for `0 < k` and `0 ≤ u < 1`,
  `∑ n < N, c n * h n * u ^ n ≤ L u`;
* `Extremal.le_sum_harmCoeff_add`: for `0 < k ≤ 1` and `0 ≤ u < 1`,
  `L u ≤ ∑ n < N, c n * h n * u ^ n + u ^ N * ((1 / k + N) / (1 - u) + u / (1 - u) ^ 2)`;
* `Extremal.le_sum_harmCoeff_add_two_mul`: for `u ≤ 1 / 2` the remainder is at most
  `2 * (1 / k + N + 1) * u ^ N`.

Method.  The polynomial `P u = ∑ n < N, c n * h n * u ^ n` satisfies
`(1 - u) * P' - k * P = ∑ n < N, c n * u ^ n - N * (c N * h N) * u ^ (N - 1)`
(`Extremal.one_sub_mul_sum_harmCoeff_deriv`, from the recursion
`Extremal.harmCoeff_succ_mul`).  Hence `-log (1 - u) - (1 - u) ^ k * P u` has a nonnegative
derivative on `[0, 1)` (`Extremal.hasDerivAt_harmLower`, `Extremal.harmLower_deriv_nonneg`) and
vanishes at `0`, which gives the lower bound; and with the remainder `R` of the second
statement, `(1 - u) ^ k * (P u + R u) + log (1 - u)` has a nonnegative derivative
(`Extremal.hasDerivAt_harmUpper`, `Extremal.harmUpper_deriv_nonneg`) and is nonnegative at `0`,
which gives the upper bound.  Both use `Extremal.le_of_hasDerivAt_nonneg_Ico`.  The choice of
`R` is motivated by `c n * h n ≤ 1 / k + n` (`Extremal.harmCoeff_le`): `R u` is the closed form
of `∑ n ≥ N, (1 / k + n) * u ^ n`.  The proofs use the closed form only, not this series.
-/

open Set Filter Topology

namespace Auctions

namespace Extremal

variable {k u : ℝ}

/-- The sums `harm k n = ∑ i < n, 1 / (k + i)`.  (For `0 < k` this is the logarithmic
derivative in `k` of `binomCoeff k n`; that fact is motivation and is not used or proved
here.) -/
noncomputable def harm (k : ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, 1 / (k + i)

@[simp] theorem harm_zero (k : ℝ) : harm k 0 = 0 := by
  simp [harm]

theorem harm_succ (k : ℝ) (n : ℕ) : harm k (n + 1) = harm k n + 1 / (k + n) := by
  simp [harm, Finset.sum_range_succ]

theorem harm_nonneg (hk : 0 < k) (n : ℕ) : 0 ≤ harm k n :=
  Finset.sum_nonneg fun i _ => div_nonneg zero_le_one (add_nonneg hk.le (Nat.cast_nonneg i))

/-- For `0 < k`, `harm k (n + 1) ≤ 1 / k + n`: the first term is `1 / k` and the others are at
most `1`. -/
theorem harm_succ_le (hk : 0 < k) (n : ℕ) : harm k (n + 1) ≤ 1 / k + n := by
  induction n with
  | zero => simp [harm_succ]
  | succ n ih =>
    rw [harm_succ]
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : 1 / (k + ((n + 1 : ℕ) : ℝ)) ≤ 1 := by
      rw [div_le_one (by push_cast; linarith)]
      push_cast
      linarith
    push_cast at h1 ⊢
    linarith

/-- For `0 < k`, `harm k n ≤ 1 / k + n`. -/
theorem harm_le (hk : 0 < k) (n : ℕ) : harm k n ≤ 1 / k + n := by
  cases n with
  | zero =>
    have : 0 ≤ 1 / k := by positivity
    simpa using this
  | succ n =>
    have h := harm_succ_le hk n
    push_cast
    linarith

/-- The products `harmCoeff k n = binomCoeff k n * harm k n`, the coefficients of the
polynomials that bound `-log (1 - u) * (1 - u) ^ (-k)` in this file. -/
noncomputable def harmCoeff (k : ℝ) (n : ℕ) : ℝ := binomCoeff k n * harm k n

@[simp] theorem harmCoeff_zero (k : ℝ) : harmCoeff k 0 = 0 := by
  simp [harmCoeff]

theorem harmCoeff_nonneg (hk : 0 < k) (n : ℕ) : 0 ≤ harmCoeff k n :=
  mul_nonneg (binomCoeff_nonneg hk.le n) (harm_nonneg hk n)

/-- For `0 < k ≤ 1`, `harmCoeff k n ≤ 1 / k + n`, from `binomCoeff k n ≤ 1` and `harm_le`. -/
theorem harmCoeff_le (hk0 : 0 < k) (hk1 : k ≤ 1) (n : ℕ) : harmCoeff k n ≤ 1 / k + n :=
  (mul_le_of_le_one_left (harm_nonneg hk0 n) (binomCoeff_le_one hk0.le hk1 n)).trans
    (harm_le hk0 n)

/-- The recursion of the coefficients: for `0 < k`,
`harmCoeff k (n + 1) * (n + 1) = (k + n) * harmCoeff k n + binomCoeff k n`.

Proof sketch.  Unfold `harmCoeff`; `binomCoeff_succ` and `harm_succ`; then `field_simp` (the
denominators `k + n` and `n + 1` are positive) and `ring`. -/
theorem harmCoeff_succ_mul (hk : 0 < k) (n : ℕ) :
    harmCoeff k (n + 1) * (n + 1) = (k + n) * harmCoeff k n + binomCoeff k n := by
  unfold harmCoeff
  rw [binomCoeff_succ, harm_succ]
  have h1 : k + (n : ℝ) ≠ 0 := by positivity
  have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- The polynomials `P w = ∑ n < N, harmCoeff k n * w ^ n` satisfy
`(1 - u) * P' - k * P = ∑ n < N, c n * u ^ n - N * harmCoeff k N * u ^ (N - 1)`, where `P'` is
the termwise derivative (`N - 1` is a subtraction of natural numbers; for `N = 0` the last term
is `0`).

Proof sketch.  Induction on `N` with `Finset.sum_range_succ`, as for `one_sub_mul_sum_deriv`.
For `N = 0` both sides are `0` (`simp`).  In the step the new terms contribute
`(1 - u) * (a N * (N * u ^ (N - 1))) - k * (a N * u ^ N)` on the left and
`c N * u ^ N - (N + 1) * a (N + 1) * u ^ N + N * a N * u ^ (N - 1)` on the right, with
`a = harmCoeff k`.  Use `harmCoeff_succ_mul hk N` and `N * u ^ (N - 1) * u = N * u ^ N` (cases
on `N`; `pow_succ`), `push_cast`, and close with `linear_combination`. -/
theorem one_sub_mul_sum_harmCoeff_deriv (hk : 0 < k) (u : ℝ) (N : ℕ) :
    (1 - u) * ∑ n ∈ Finset.range N, harmCoeff k n * (n * u ^ (n - 1))
        - k * ∑ n ∈ Finset.range N, harmCoeff k n * u ^ n =
      ∑ n ∈ Finset.range N, binomCoeff k n * u ^ n - N * harmCoeff k N * u ^ (N - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun n => harmCoeff k n * u ^ n),
      Finset.sum_range_succ (fun n => binomCoeff k n * u ^ n)]
    have hrec := harmCoeff_succ_mul hk N
    have hp : (N : ℝ) * u ^ (N - 1) * u = N * u ^ N := by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
        simp [pow_succ]
        ring
    have e : N + 1 - 1 = N := by omega
    rw [e]
    push_cast
    linear_combination ih + u ^ N * hrec - harmCoeff k N * hp

/-- The derivative of `w ↦ (1 - w) ^ k * P w`, where `P w = ∑ n < N, harmCoeff k n * w ^ n`, at
a point `v < 1`: `(1 - v) ^ (k - 1) * (∑ n < N, c n * v ^ n - N * harmCoeff k N * v ^ (N - 1))`.

Proof sketch.  As for `hasDerivAt_rpow_mul_sum`: `HasDerivAt.rpow_const` for `w ↦ 1 - w`
(derivative `-1`, value `1 - v > 0`), the termwise derivative of the sum (`HasDerivAt.fun_sum`
with `(hasDerivAt_pow n v).const_mul _`), `HasDerivAt.mul`, `convert … using 1`,
`(1 - v) ^ k = (1 - v) ^ (k - 1) * (1 - v)` (`Real.rpow_add_one`), and
`linear_combination (1 - v) ^ (k - 1) * one_sub_mul_sum_harmCoeff_deriv hk v N`. -/
theorem hasDerivAt_rpow_mul_sum_harmCoeff (hk : 0 < k) (N : ℕ) {v : ℝ} (hv : v < 1) :
    HasDerivAt
      (fun w : ℝ => (1 - w) ^ k * ∑ n ∈ Finset.range N, harmCoeff k n * w ^ n)
      ((1 - v) ^ (k - 1) *
        (∑ n ∈ Finset.range N, binomCoeff k n * v ^ n - N * harmCoeff k N * v ^ (N - 1))) v := by
  have h1 : HasDerivAt (fun w : ℝ => 1 - w) (-1) v := by
    simpa using (hasDerivAt_id v).const_sub 1
  have h2 := h1.rpow_const (p := k) (Or.inl (by linarith))
  have h3 : HasDerivAt (fun w : ℝ => ∑ n ∈ Finset.range N, harmCoeff k n * w ^ n)
      (∑ n ∈ Finset.range N, harmCoeff k n * (n * v ^ (n - 1))) v := by
    have := HasDerivAt.fun_sum (u := Finset.range N)
      (fun n _ => (hasDerivAt_pow n v).const_mul (harmCoeff k n))
    simpa using this
  convert h2.mul h3 using 1
  have hpos : 0 < 1 - v := by linarith
  have hk' : (1 - v) ^ k = (1 - v) ^ (k - 1) * (1 - v) := by
    rw [← Real.rpow_add_one hpos.ne']; ring_nf
  rw [hk']
  linear_combination (-(1 - v) ^ (k - 1)) * one_sub_mul_sum_harmCoeff_deriv hk v N

/-- A function with a nonnegative derivative on `[0, 1)` is at least its value at `0`: if `W`
has the derivative `W' v` at every `v ∈ [0, 1)` and `0 ≤ W' v` there, then `W 0 ≤ W u` for
`0 ≤ u < 1`. -/
theorem le_of_hasDerivAt_nonneg_Ico {W W' : ℝ → ℝ}
    (hW : ∀ v ∈ Ico (0:ℝ) 1, HasDerivAt W (W' v) v) (hW' : ∀ v ∈ Ico (0:ℝ) 1, 0 ≤ W' v)
    (hu0 : 0 ≤ u) (hu1 : u < 1) : W 0 ≤ W u := by
  have hmono : MonotoneOn W (Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      (fun w hw => (hW w hw).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ico]
      exact fun w hw => (hW w (Ioo_subset_Ico_self hw)).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro w hw
      rw [(hW w (Ioo_subset_Ico_self hw)).deriv]
      exact hW' w (Ioo_subset_Ico_self hw)
  exact hmono ⟨le_refl 0, zero_lt_one⟩ ⟨hu0, hu1⟩ hu0

/-- For `0 < x`, `x ^ (k - 1) * x ^ (-k) = x⁻¹`. -/
theorem rpow_sub_one_mul_rpow_neg {x : ℝ} (hx : 0 < x) (k : ℝ) :
    x ^ (k - 1) * x ^ (-k) = x⁻¹ := by
  rw [← Real.rpow_add hx, show k - 1 + -k = -1 by ring, Real.rpow_neg_one]

/-- Division by `x ^ k > 0`: for `0 < x`, if `0 ≤ x ^ k * a + log x` then
`-log x * x ^ (-k) ≤ a`. -/
theorem neg_log_mul_rpow_neg_le_of_nonneg {x a : ℝ} (hx : 0 < x) (k : ℝ)
    (h : 0 ≤ x ^ k * a + Real.log x) : -Real.log x * x ^ (-k) ≤ a := by
  have hpos : 0 < x ^ k := Real.rpow_pos_of_pos hx k
  rw [Real.rpow_neg hx.le, ← div_eq_mul_inv, div_le_iff₀ hpos]
  linarith [mul_comm a (x ^ k)]

/-- The derivative at `v < 1` of the function
`W w = -log (1 - w) - (1 - w) ^ k * ∑ n < N, harmCoeff k n * w ^ n` of the lower bound:
`(1 - v)⁻¹ - (1 - v) ^ (k - 1) * (∑ n < N, c n * v ^ n - N * harmCoeff k N * v ^ (N - 1))`.

Proof.  `HasDerivAt.log` for `w ↦ 1 - w` (derivative `-1`, value `1 - v ≠ 0`), negated, minus
`hasDerivAt_rpow_mul_sum_harmCoeff`. -/
theorem hasDerivAt_harmLower (hk : 0 < k) (N : ℕ) {v : ℝ} (hv : v < 1) :
    HasDerivAt
      (fun w : ℝ =>
        -Real.log (1 - w) - (1 - w) ^ k * ∑ n ∈ Finset.range N, harmCoeff k n * w ^ n)
      ((1 - v)⁻¹ - (1 - v) ^ (k - 1) *
        (∑ n ∈ Finset.range N, binomCoeff k n * v ^ n - N * harmCoeff k N * v ^ (N - 1))) v := by
  have h1 : HasDerivAt (fun w : ℝ => 1 - w) (-1) v := by
    simpa using (hasDerivAt_id v).const_sub 1
  have h2 := (h1.log (sub_pos.2 hv).ne').neg
  convert h2.sub (hasDerivAt_rpow_mul_sum_harmCoeff hk N hv) using 1
  rw [neg_div, neg_neg, one_div]

/-- The derivative of `hasDerivAt_harmLower` is nonnegative for `0 < k` and `0 ≤ v < 1`.

Proof.  `(1 - v)⁻¹ = (1 - v) ^ (k - 1) * (1 - v) ^ (-k)` (`rpow_sub_one_mul_rpow_neg`), so the
expression is `(1 - v) ^ (k - 1)` times
`(1 - v) ^ (-k) - ∑ n < N, c n * v ^ n + N * harmCoeff k N * v ^ (N - 1)`, which is nonnegative
by `sum_range_binomCoeff_le` and `harmCoeff_nonneg`. -/
theorem harmLower_deriv_nonneg (hk : 0 < k) (N : ℕ) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    0 ≤ (1 - v)⁻¹ - (1 - v) ^ (k - 1) *
        (∑ n ∈ Finset.range N, binomCoeff k n * v ^ n - N * harmCoeff k N * v ^ (N - 1)) := by
  have hpos : 0 < 1 - v := sub_pos.2 hv1
  have hs := sum_range_binomCoeff_le hk.le hv0 hv1 N
  have ht : 0 ≤ N * harmCoeff k N * v ^ (N - 1) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (harmCoeff_nonneg hk N)) (pow_nonneg hv0 _)
  rw [← rpow_sub_one_mul_rpow_neg hpos k, ← mul_sub]
  exact mul_nonneg (Real.rpow_nonneg hpos.le _) (by linarith)

/-- The polynomials `∑ n < N, harmCoeff k n * u ^ n` are lower bounds: for `0 < k` and
`0 ≤ u < 1`, `∑ n < N, harmCoeff k n * u ^ n ≤ -log (1 - u) * (1 - u) ^ (-k)`.

Proof.  The function `W` of `hasDerivAt_harmLower` has a nonnegative derivative on `[0, 1)`
(`harmLower_deriv_nonneg`), so `W 0 ≤ W u` (`le_of_hasDerivAt_nonneg_Ico`), and `W 0 = 0`
(every term of the sum at `0` vanishes: `harmCoeff_zero`, `zero_pow`).  From `0 ≤ W u` divide
by `(1 - u) ^ k > 0`. -/
theorem sum_harmCoeff_le (hk : 0 < k) (hu0 : 0 ≤ u) (hu1 : u < 1) (N : ℕ) :
    ∑ n ∈ Finset.range N, harmCoeff k n * u ^ n ≤ -Real.log (1 - u) * (1 - u) ^ (-k) := by
  have h := le_of_hasDerivAt_nonneg_Ico (fun v hv => hasDerivAt_harmLower hk N hv.2)
    (fun v hv => harmLower_deriv_nonneg hk N hv.1 hv.2) hu0 hu1
  have h0 : ∑ n ∈ Finset.range N, harmCoeff k n * (0:ℝ) ^ n = 0 := by
    refine Finset.sum_eq_zero fun n _ => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp [zero_pow hn.ne']
  simp only [h0, sub_zero, Real.log_one, neg_zero, mul_zero] at h
  have hpos : 0 < (1 - u) ^ k := Real.rpow_pos_of_pos (sub_pos.2 hu1) k
  rw [Real.rpow_neg (sub_pos.2 hu1).le, ← div_eq_mul_inv, le_div_iff₀ hpos]
  linarith [mul_comm ((1 - u) ^ k) (∑ n ∈ Finset.range N, harmCoeff k n * u ^ n)]

/-- For `w < 1`, the remainder `R w = w ^ N * ((1 / k + N) / (1 - w) + w / (1 - w) ^ 2)` of
`le_sum_harmCoeff_add` times `(1 - w) ^ k` is
`(1 / k + N) * (w ^ N * (1 - w) ^ (k - 1)) + w ^ (N + 1) * (1 - w) ^ (k - 2)`.

Proof sketch.  With `x = 1 - w > 0`: `x ^ (k - 1) = x ^ k / x` (`Real.rpow_sub_one hx.ne'`) and
`x ^ (k - 2) = x ^ k / x ^ 2` (`Real.rpow_sub hx` and `Real.rpow_two`, or `Real.rpow_sub_one`
twice with `k - 2 = k - 1 - 1`); then `pow_succ`, `field_simp`, `ring`. -/
theorem rpow_mul_harmRemainder_eq (k : ℝ) (N : ℕ) {w : ℝ} (hw : w < 1) :
    (1 - w) ^ k * (w ^ N * ((1 / k + N) / (1 - w) + w / (1 - w) ^ 2)) =
      (1 / k + N) * (w ^ N * (1 - w) ^ (k - 1)) + w ^ (N + 1) * (1 - w) ^ (k - 2) := by
  have hx : 0 < 1 - w := sub_pos.2 hw
  rw [Real.rpow_sub hx, Real.rpow_sub hx, Real.rpow_one, Real.rpow_two]
  have : (1 - w) ≠ 0 := hx.ne'
  field_simp
  ring

/-- The derivative at `v < 1` of the right side of `rpow_mul_harmRemainder_eq`, as the product
and chain rules give it.

Proof sketch.  `h1 : HasDerivAt (fun w => 1 - w) (-1) v` (`(hasDerivAt_id v).const_sub 1`).
`h1.rpow_const (Or.inl (sub_pos.2 hv).ne')` at the exponents `k - 1` and `k - 2` gives the
derivatives `(1 - k) * (1 - v) ^ (k - 2)` and `(2 - k) * (1 - v) ^ (k - 3)` (after
`k - 1 - 1 = k - 2`, `k - 2 - 1 = k - 3` and `ring`); `hasDerivAt_pow N v` and
`hasDerivAt_pow (N + 1) v` (derivative `(N + 1) * v ^ N`, `Nat.add_sub_cancel`, `push_cast`);
`HasDerivAt.mul`, `HasDerivAt.const_mul`, `HasDerivAt.add`; `convert … using 1` and `ring`. -/
theorem hasDerivAt_harmRemainder_expanded (k : ℝ) (N : ℕ) {v : ℝ} (hv : v < 1) :
    HasDerivAt
      (fun w : ℝ =>
        (1 / k + N) * (w ^ N * (1 - w) ^ (k - 1)) + w ^ (N + 1) * (1 - w) ^ (k - 2))
      ((1 / k + N) *
          (N * v ^ (N - 1) * (1 - v) ^ (k - 1) + v ^ N * ((1 - k) * (1 - v) ^ (k - 2)))
        + ((N + 1) * v ^ N * (1 - v) ^ (k - 2)
          + v ^ (N + 1) * ((2 - k) * (1 - v) ^ (k - 3)))) v := by
  have h1 : HasDerivAt (fun w : ℝ => 1 - w) (-1) v := by
    simpa using (hasDerivAt_id v).const_sub 1
  have hne : 1 - v ≠ 0 := (sub_pos.2 hv).ne'
  have h2 := h1.rpow_const (p := k - 1) (Or.inl hne)
  have h3 := h1.rpow_const (p := k - 2) (Or.inl hne)
  rw [show k - 1 - 1 = k - 2 by ring] at h2
  rw [show k - 2 - 1 = k - 3 by ring] at h3
  have hp := hasDerivAt_pow N v
  have hq := hasDerivAt_pow (N + 1) v
  simp only [Nat.add_sub_cancel] at hq
  convert ((hp.mul h2).const_mul (1 / k + N)).add (hq.mul h3) using 1
  push_cast
  ring

/-- For `v < 1` the derivative of `hasDerivAt_harmRemainder_expanded` is `(1 - v) ^ (k - 1)`
times
`(1 / k + N) * (N * v ^ (N - 1)) + ((1 / k + N) * (1 - k) + N + 1) * v ^ N / (1 - v)
  + (2 - k) * v ^ (N + 1) / (1 - v) ^ 2`.

Proof sketch.  With `x = 1 - v > 0`: `x ^ (k - 2) = x ^ (k - 1) / x` and
`x ^ (k - 3) = x ^ (k - 1) / x ^ 2` (`Real.rpow_sub_one hx.ne'` with `k - 2 = k - 1 - 1` and
`k - 3 = k - 2 - 1`); then `field_simp` and `ring`. -/
theorem harmRemainder_deriv_eq (k : ℝ) (N : ℕ) {v : ℝ} (hv : v < 1) :
    (1 / k + N) *
          (N * v ^ (N - 1) * (1 - v) ^ (k - 1) + v ^ N * ((1 - k) * (1 - v) ^ (k - 2)))
        + ((N + 1) * v ^ N * (1 - v) ^ (k - 2)
          + v ^ (N + 1) * ((2 - k) * (1 - v) ^ (k - 3))) =
      (1 - v) ^ (k - 1) *
        ((1 / k + N) * (N * v ^ (N - 1)) + ((1 / k + N) * (1 - k) + N + 1) * v ^ N / (1 - v)
          + (2 - k) * v ^ (N + 1) / (1 - v) ^ 2) := by
  have hx : 0 < 1 - v := sub_pos.2 hv
  have e2 : (1 - v) ^ (k - 2) = (1 - v) ^ (k - 1) / (1 - v) := by
    rw [show k - 2 = k - 1 - 1 by ring, Real.rpow_sub_one hx.ne']
  have e3 : (1 - v) ^ (k - 3) = (1 - v) ^ (k - 1) / (1 - v) ^ 2 := by
    rw [show k - 3 = k - 1 - 2 by ring, Real.rpow_sub hx, Real.rpow_two]
  rw [e2, e3]
  have : (1 - v) ≠ 0 := hx.ne'
  field_simp
  ring

/-- The derivative of `w ↦ (1 - w) ^ k * R w` at `v < 1`, where
`R w = w ^ N * ((1 / k + N) / (1 - w) + w / (1 - w) ^ 2)` is the remainder of
`le_sum_harmCoeff_add`.

Proof.  Near `v` the function equals the expression of `rpow_mul_harmRemainder_eq`, whose
derivative is `hasDerivAt_harmRemainder_expanded`, rewritten by `harmRemainder_deriv_eq`. -/
theorem hasDerivAt_rpow_mul_harmRemainder (k : ℝ) (N : ℕ) {v : ℝ} (hv : v < 1) :
    HasDerivAt
      (fun w : ℝ => (1 - w) ^ k * (w ^ N * ((1 / k + N) / (1 - w) + w / (1 - w) ^ 2)))
      ((1 - v) ^ (k - 1) *
        ((1 / k + N) * (N * v ^ (N - 1)) + ((1 / k + N) * (1 - k) + N + 1) * v ^ N / (1 - v)
          + (2 - k) * v ^ (N + 1) / (1 - v) ^ 2)) v := by
  have h := hasDerivAt_harmRemainder_expanded k N hv
  rw [harmRemainder_deriv_eq k N hv] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hv] with w hw
  exact rpow_mul_harmRemainder_eq k N hw

/-- The inequality between the derivative of the remainder and the defect of the partial sum:
for `0 < k ≤ 1` and `0 ≤ v < 1`,
`N * harmCoeff k N * v ^ (N - 1) + c N * v ^ N / (1 - v)` is at most the bracket of
`hasDerivAt_rpow_mul_harmRemainder`.

Proof sketch.  Termwise.  `N * harmCoeff k N * v ^ (N - 1) ≤ (1 / k + N) * (N * v ^ (N - 1))`
by `harmCoeff_le` (`mul_le_mul_of_nonneg_right`, `pow_nonneg`, `Nat.cast_nonneg`).
`c N * v ^ N / (1 - v) ≤ ((1 / k + N) * (1 - k) + N + 1) * v ^ N / (1 - v)` because
`c N ≤ 1 ≤ (1 / k + N) * (1 - k) + N + 1` (`binomCoeff_le_one`; the product is nonnegative as
`k ≤ 1`) and `0 ≤ v ^ N / (1 - v)`.  The third term of the bracket is nonnegative
(`2 - k > 0`, `div_nonneg`, `pow_nonneg`). -/
theorem harmRemainder_bracket_ge (hk0 : 0 < k) (hk1 : k ≤ 1) (N : ℕ) {v : ℝ} (hv0 : 0 ≤ v)
    (hv1 : v < 1) :
    N * harmCoeff k N * v ^ (N - 1) + binomCoeff k N * v ^ N / (1 - v) ≤
      (1 / k + N) * (N * v ^ (N - 1)) + ((1 / k + N) * (1 - k) + N + 1) * v ^ N / (1 - v)
        + (2 - k) * v ^ (N + 1) / (1 - v) ^ 2 := by
  have hx : 0 < 1 - v := sub_pos.2 hv1
  have hNv : (0:ℝ) ≤ N * v ^ (N - 1) := mul_nonneg (Nat.cast_nonneg N) (pow_nonneg hv0 _)
  have t1 : N * harmCoeff k N * v ^ (N - 1) ≤ (1 / k + N) * (N * v ^ (N - 1)) := by
    have := mul_le_mul_of_nonneg_right (harmCoeff_le hk0 hk1 N) hNv
    linarith [this]
  have hkN : (0:ℝ) ≤ 1 / k + N := add_nonneg (by positivity) (Nat.cast_nonneg N)
  have hM : binomCoeff k N ≤ (1 / k + N) * (1 - k) + N + 1 := by
    have := binomCoeff_le_one hk0.le hk1 N
    have := mul_nonneg hkN (sub_nonneg.2 hk1)
    have := (Nat.cast_nonneg N : (0:ℝ) ≤ N)
    linarith
  have t2 : binomCoeff k N * v ^ N / (1 - v) ≤
      ((1 / k + N) * (1 - k) + N + 1) * v ^ N / (1 - v) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hM (pow_nonneg hv0 N)) hx.le
  have t3 : 0 ≤ (2 - k) * v ^ (N + 1) / (1 - v) ^ 2 :=
    div_nonneg (mul_nonneg (by linarith) (pow_nonneg hv0 _)) (sq_nonneg _)
  linarith

/-- The derivative at `v < 1` of the function
`W w = (1 - w) ^ k * (P w + R w) + log (1 - w)` of the upper bound, with
`P w = ∑ n < N, harmCoeff k n * w ^ n` and `R` the remainder of `le_sum_harmCoeff_add`:
`(1 - v) ^ (k - 1) * (∑ n < N, c n * v ^ n - N * harmCoeff k N * v ^ (N - 1) + B) - (1 - v)⁻¹`,
where `B` is the bracket of `hasDerivAt_rpow_mul_harmRemainder`.

Proof.  The sum of `hasDerivAt_rpow_mul_sum_harmCoeff`, `hasDerivAt_rpow_mul_harmRemainder` and
`HasDerivAt.log` for `w ↦ 1 - w`. -/
theorem hasDerivAt_harmUpper (hk : 0 < k) (N : ℕ) {v : ℝ} (hv : v < 1) :
    HasDerivAt
      (fun w : ℝ =>
        (1 - w) ^ k * (∑ n ∈ Finset.range N, harmCoeff k n * w ^ n
          + w ^ N * ((1 / k + N) / (1 - w) + w / (1 - w) ^ 2)) + Real.log (1 - w))
      ((1 - v) ^ (k - 1) *
          (∑ n ∈ Finset.range N, binomCoeff k n * v ^ n - N * harmCoeff k N * v ^ (N - 1)
            + ((1 / k + N) * (N * v ^ (N - 1))
              + ((1 / k + N) * (1 - k) + N + 1) * v ^ N / (1 - v)
              + (2 - k) * v ^ (N + 1) / (1 - v) ^ 2))
        - (1 - v)⁻¹) v := by
  have h1 : HasDerivAt (fun w : ℝ => 1 - w) (-1) v := by
    simpa using (hasDerivAt_id v).const_sub 1
  have h2 := h1.log (sub_pos.2 hv).ne'
  convert ((hasDerivAt_rpow_mul_sum_harmCoeff hk N hv).add
    (hasDerivAt_rpow_mul_harmRemainder k N hv)).add h2 using 1
  · funext w
    simp only [Pi.add_apply]
    ring
  · rw [neg_div, one_div]
    ring

/-- The derivative of `hasDerivAt_harmUpper` is nonnegative for `0 < k ≤ 1` and `0 ≤ v < 1`.

Proof.  By `harmRemainder_bracket_ge` the factor of `(1 - v) ^ (k - 1)` is at least
`∑ n < N, c n * v ^ n + c N * v ^ N / (1 - v)`, which is at least `(1 - v) ^ (-k)`
(`rpow_neg_le_sum_add`); and `(1 - v) ^ (k - 1) * (1 - v) ^ (-k) = (1 - v)⁻¹`
(`rpow_sub_one_mul_rpow_neg`). -/
theorem harmUpper_deriv_nonneg (hk0 : 0 < k) (hk1 : k ≤ 1) (N : ℕ) {v : ℝ} (hv0 : 0 ≤ v)
    (hv1 : v < 1) :
    0 ≤ (1 - v) ^ (k - 1) *
          (∑ n ∈ Finset.range N, binomCoeff k n * v ^ n - N * harmCoeff k N * v ^ (N - 1)
            + ((1 / k + N) * (N * v ^ (N - 1))
              + ((1 / k + N) * (1 - k) + N + 1) * v ^ N / (1 - v)
              + (2 - k) * v ^ (N + 1) / (1 - v) ^ 2))
        - (1 - v)⁻¹ := by
  have hpos : 0 < 1 - v := sub_pos.2 hv1
  have hb := harmRemainder_bracket_ge hk0 hk1 N hv0 hv1
  have hs := rpow_neg_le_sum_add hk0.le hk1 hv0 hv1 N
  rw [← rpow_sub_one_mul_rpow_neg hpos k, ← mul_sub]
  exact mul_nonneg (Real.rpow_nonneg hpos.le _) (by linarith)

/-- The polynomials `∑ n < N, harmCoeff k n * u ^ n` with a remainder are upper bounds: for
`0 < k ≤ 1` and `0 ≤ u < 1`,
`-log (1 - u) * (1 - u) ^ (-k) ≤
  ∑ n < N, harmCoeff k n * u ^ n + u ^ N * ((1 / k + N) / (1 - u) + u / (1 - u) ^ 2)`.

Proof.  The function `W` of `hasDerivAt_harmUpper` has a nonnegative derivative on `[0, 1)`
(`harmUpper_deriv_nonneg`), so `W 0 ≤ W u` (`le_of_hasDerivAt_nonneg_Ico`), and
`W 0 = 0 ^ N * (1 / k + N) ≥ 0`.  From `0 ≤ W u` divide by `(1 - u) ^ k > 0`
(`neg_log_mul_rpow_neg_le_of_nonneg`). -/
theorem le_sum_harmCoeff_add (hk0 : 0 < k) (hk1 : k ≤ 1) (hu0 : 0 ≤ u) (hu1 : u < 1) (N : ℕ) :
    -Real.log (1 - u) * (1 - u) ^ (-k) ≤
      ∑ n ∈ Finset.range N, harmCoeff k n * u ^ n
        + u ^ N * ((1 / k + N) / (1 - u) + u / (1 - u) ^ 2) := by
  have h := le_of_hasDerivAt_nonneg_Ico (fun v hv => hasDerivAt_harmUpper hk0 N hv.2)
    (fun v hv => harmUpper_deriv_nonneg hk0 hk1 N hv.1 hv.2) hu0 hu1
  have h0 : ∑ n ∈ Finset.range N, harmCoeff k n * (0:ℝ) ^ n = 0 := by
    refine Finset.sum_eq_zero fun n _ => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp [zero_pow hn.ne']
  have hk' : (0:ℝ) ≤ 1 / k + N := add_nonneg (by positivity) (Nat.cast_nonneg N)
  have hW0 : (0:ℝ) ≤ (1 - 0) ^ k * (∑ n ∈ Finset.range N, harmCoeff k n * (0:ℝ) ^ n
      + (0:ℝ) ^ N * ((1 / k + N) / (1 - 0) + 0 / (1 - 0) ^ 2)) + Real.log (1 - 0) := by
    simp only [h0, sub_zero, Real.one_rpow, Real.log_one, div_one, zero_div, add_zero, zero_add,
      one_mul]
    exact mul_nonneg (pow_nonneg le_rfl N) hk'
  exact neg_log_mul_rpow_neg_le_of_nonneg (sub_pos.2 hu1) k (hW0.trans h)

/-- The upper bound with the remainder `2 * (1 / k + N + 1) * u ^ N`, for `0 ≤ u ≤ 1 / 2`.

Proof sketch.  `le_sum_harmCoeff_add`, then `(1 / k + N) / (1 - u) ≤ 2 * (1 / k + N)` and
`u / (1 - u) ^ 2 ≤ 2` for `u ≤ 1 / 2` (`div_le_iff₀`, `nlinarith`), multiplied by `u ^ N ≥ 0`. -/
theorem le_sum_harmCoeff_add_two_mul (hk0 : 0 < k) (hk1 : k ≤ 1) (hu0 : 0 ≤ u)
    (hu2 : u ≤ 1 / 2) (N : ℕ) :
    -Real.log (1 - u) * (1 - u) ^ (-k) ≤
      ∑ n ∈ Finset.range N, harmCoeff k n * u ^ n + 2 * (1 / k + N + 1) * u ^ N := by
  have hu1 : u < 1 := by linarith
  have h := le_sum_harmCoeff_add hk0 hk1 hu0 hu1 N
  have hx : 0 < 1 - u := by linarith
  have hkN : (0:ℝ) ≤ 1 / k + N := add_nonneg (by positivity) (Nat.cast_nonneg N)
  have a1 : (1 / k + N) / (1 - u) ≤ 2 * (1 / k + N) := by
    rw [div_le_iff₀ hx]; nlinarith
  have a2 : u / (1 - u) ^ 2 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hb : u ^ N * ((1 / k + N) / (1 - u) + u / (1 - u) ^ 2) ≤ 2 * (1 / k + N + 1) * u ^ N := by
    have := mul_le_mul_of_nonneg_left (add_le_add a1 a2) (pow_nonneg hu0 N)
    linarith
  linarith

/-- Sanity check: the first values of `harm`. -/
example (k : ℝ) : harm k 2 = 1 / k + 1 / (k + 1) := by
  simp [harm, Finset.sum_range_succ]

/-- Sanity check: `harmCoeff k 1 = 1` for `k ≠ 0`. -/
example {k : ℝ} (hk : k ≠ 0) : harmCoeff k 1 = 1 := by
  simp [harmCoeff, harm, binomCoeff, hk]

/-- Sanity check: for `N = 0` the upper bound reads
`-log (1 - u) * (1 - u) ^ (-k) ≤ 1 / k / (1 - u) + u / (1 - u) ^ 2`. -/
example (hk0 : 0 < k) (hk1 : k ≤ 1) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    -Real.log (1 - u) * (1 - u) ^ (-k) ≤ 1 / k / (1 - u) + u / (1 - u) ^ 2 := by
  simpa using le_sum_harmCoeff_add hk0 hk1 hu0 hu1 0

end Extremal

end Auctions
