/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib

/-!
# An explicit family of pairs of value laws: the closed forms

For parameters `0 < x < 1 / 2` and `0 < k < 1`, partner `0` (the "buyer") has the law on
`[x, 1]` with `P(v > t) = (x / t) ^ k` for `x ≤ t < 1` and an atom of mass `x ^ k` at `1`, and
partner `1` (the "seller") has the law of `1 - v`.  The laws are constructed in
`Auctions.Partnership.Extremal.Law`.  This file only contains the real functions that appear in
the closed forms for this family; nothing here refers to a mechanism.

With `A = x ^ k`:

* `buyerMean x k = (A - k * x) / (1 - k)` is the mean of partner `0`'s law, and
  `meanGap x k = 2 * buyerMean x k - 1` the difference of the two means;
* `betaInt x k = ∫ τ in x..(1 - x), τ ^ (-k) * (1 - τ) ^ (-k)`;
* `revGains x k`, the closed form of `E[(v₁ - v₀)⁺]`;
* `FB q x k = (1 - q) * meanGap x k + revGains x k`, the closed form of the first best at the
  share `q` of partner `0`;
* `UB q x k = (A ^ 2 - q * (2 * A - 1)) / (1 - k)`, the upper bound on the second best.

`UB_eq` rewrites `UB` as `(A ^ 2 + k * q * (1 - 2 * x)) / (1 - k) - q * meanGap x k`.
`continuousOn_betaIntegrand` and `intervalIntegrable_betaIntegrand` record that the integrand of
`betaInt x k` is continuous on `[x, 1 - x]` for `0 < x`.
-/

open MeasureTheory Set

namespace Auctions

namespace Extremal

/-- The mean `(x ^ k - k * x) / (1 - k)` of partner `0`'s law in the family. -/
noncomputable def buyerMean (x k : ℝ) : ℝ :=
  (x ^ k - k * x) / (1 - k)

/-- The difference of the means of the two laws of the family: partner `1`'s law is the mirror
image of partner `0`'s, so its mean is `1 - buyerMean x k`. -/
noncomputable def meanGap (x k : ℝ) : ℝ :=
  2 * buyerMean x k - 1

/-- The incomplete beta integral `∫ τ in x..(1 - x), τ ^ (-k) * (1 - τ) ^ (-k)`. -/
noncomputable def betaInt (x k : ℝ) : ℝ :=
  ∫ τ in x..(1 - x), τ ^ (-k) * (1 - τ) ^ (-k)

/-- `τ ↦ τ ^ (-k)` is continuous on `[x, 1 - x]` for `0 < x`. -/
theorem continuousOn_rpow_neg {x : ℝ} (hx : 0 < x) (k : ℝ) :
    ContinuousOn (fun τ : ℝ => τ ^ (-k)) (Icc x (1 - x)) :=
  continuousOn_id.rpow_const fun _ hτ => Or.inl (hx.trans_le hτ.1).ne'

/-- `τ ↦ (1 - τ) ^ (-k)` is continuous on `[x, 1 - x]` for `0 < x`. -/
theorem continuousOn_one_sub_rpow_neg {x : ℝ} (hx : 0 < x) (k : ℝ) :
    ContinuousOn (fun τ : ℝ => (1 - τ) ^ (-k)) (Icc x (1 - x)) :=
  (continuousOn_const.sub continuousOn_id).rpow_const fun τ hτ =>
    Or.inl (by have := hτ.2; linarith : (1 : ℝ) - τ ≠ 0)

/-- The integrand of `betaInt x k` is continuous on `[x, 1 - x]` for `0 < x`. -/
theorem continuousOn_betaIntegrand {x : ℝ} (hx : 0 < x) (k : ℝ) :
    ContinuousOn (fun τ : ℝ => τ ^ (-k) * (1 - τ) ^ (-k)) (Icc x (1 - x)) :=
  (continuousOn_rpow_neg hx k).mul (continuousOn_one_sub_rpow_neg hx k)

/-- A function that is continuous on `[x, 1 - x]` is interval integrable from `x` to `1 - x`,
for `x ≤ 1 / 2`. -/
theorem intervalIntegrable_of_continuousOn_Icc {x : ℝ} (hx2 : x ≤ 1 / 2) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc x (1 - x))) : IntervalIntegrable f volume x (1 - x) := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le (by linarith)]
  exact hf

/-- The integrand of `betaInt x k` is interval integrable from `x` to `1 - x` for
`0 < x ≤ 1 / 2`. -/
theorem intervalIntegrable_betaIntegrand {x : ℝ} (hx : 0 < x) (hx2 : x ≤ 1 / 2) (k : ℝ) :
    IntervalIntegrable (fun τ : ℝ => τ ^ (-k) * (1 - τ) ^ (-k)) volume x (1 - x) :=
  intervalIntegrable_of_continuousOn_Icc hx2 (continuousOn_betaIntegrand hx k)

/-- The closed form of `E[(v₁ - v₀)⁺]` for the family (partner `1`'s valuation above partner
`0`'s): the integral of `(1 - (x / τ) ^ k) * (1 - (x / (1 - τ)) ^ k)` over `[x, 1 - x]`,
expanded. -/
noncomputable def revGains (x k : ℝ) : ℝ :=
  1 - 2 * x - 2 * x ^ k * ((1 - x) ^ (1 - k) - x ^ (1 - k)) / (1 - k) +
    (x ^ k) ^ 2 * betaInt x k

/-- The closed form of the first best of the family at the share `q` of partner `0`. -/
noncomputable def FB (q x k : ℝ) : ℝ :=
  (1 - q) * meanGap x k + revGains x k

/-- The upper bound on the second best of the family at the share `q` of partner `0`:
`(A ^ 2 - q * (2 * A - 1)) / (1 - k)` with `A = x ^ k`. -/
noncomputable def UB (q x k : ℝ) : ℝ :=
  ((x ^ k) ^ 2 - q * (2 * x ^ k - 1)) / (1 - k)

/-- The upper bound in the form `(A ^ 2 + k * q * (1 - 2 * x)) / (1 - k) - q * meanGap x k`. -/
theorem UB_eq (q x k : ℝ) (hk : k ≠ 1) :
    UB q x k = ((x ^ k) ^ 2 + k * q * (1 - 2 * x)) / (1 - k) - q * meanGap x k := by
  have h : (1 - k) ≠ 0 := sub_ne_zero.2 hk.symm
  unfold UB meanGap buyerMean
  field_simp
  ring

/-- Sanity check: at the share `0` the bound is `A ^ 2 / (1 - k)`, and at the share `1` it is
`(1 - A) ^ 2 / (1 - k)`. -/
example (x k : ℝ) :
    UB 0 x k = (x ^ k) ^ 2 / (1 - k) ∧ UB 1 x k = (1 - x ^ k) ^ 2 / (1 - k) := by
  constructor
  · simp [UB]
  · unfold UB
    congr 1
    ring

/-- Sanity check: the first best closed form is affine in the share. -/
example (q x k : ℝ) : FB q x k = q * FB 1 x k + (1 - q) * FB 0 x k := by
  unfold FB
  ring

end Extremal

end Auctions
