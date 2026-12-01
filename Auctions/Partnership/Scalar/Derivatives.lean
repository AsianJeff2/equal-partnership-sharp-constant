/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Scalar.HintCalculus

/-!
# First and second derivatives of the denominator `DAB` on the overlap region

Notation: `0 < k < 1`, atom masses `A`, `B ∈ (0, 1)`, `x = A ^ (1 / k)`, `y = B ^ (1 / k)`, and
`H = Extremal.Hint x y k`.  On the overlap region `x + y < 1`,

`DAB A B k = 1 - k + k * (x + y) + A + B - 2 * A * (1 - y) ^ (1 - k) - 2 * B * (1 - x) ^ (1 - k)
  + 2 * (1 - k) * A * B * H`

(`DAB_eq_of_overlap`; the right side is `DABov A B k`).  This file proves, on that region:

* `hasDerivAt_DAB_left`: `∂DAB/∂A = 1 + x / A - 2 * (1 - y) ^ (1 - k) + 2 * (1 - k) * B * H`.
  The two terms that come from the dependence of `x` on `A`, in `(1 - x) ^ (1 - k)` and in the
  lower limit of `H`, cancel because `x ^ (-k) = A⁻¹`.  The right side is `dDAB A B k`;
* `hasDerivAt_DAB_right`: the same statement in `B`;
* `hasDerivAt_dDAB_left`: the derivative in `A` of the closed form `dDAB A B k` is
  `-((1 - k) * x / (k * A ^ 2) * (2 * B * (1 - x) ^ (-k) - 1))`;
* `hasDerivAt_dDAB_right`: the derivative in `B` of `dDAB A B k` is `2 * (1 - k) * H`;
* `deriv_deriv_DAB_left`, `deriv_deriv_DAB_mixed`: the same two expressions are `∂²DAB/∂A²` and
  `∂²DAB/∂A∂B` (the derivative in `B` of `∂DAB/∂A`).

The two statements about `dDAB` concern the closed form and hold for all `A`, `B ∈ (0, 1)`,
with no overlap condition; `dDAB` is `∂DAB/∂A` only on the overlap region, and the last two
statements assume it.

The first four are special cases of two statements along a pair of differentiable curves
`r ↦ (a r, b r)` of atom masses, `hasDerivAt_DAB_comp` (from `hasDerivAt_DABov_comp` for the
overlap formula) and `hasDerivAt_dDAB_comp`; the curve
form is what the argument along antidiagonals in `Auctions.Partnership.Scalar.Antidiagonal`
uses.  The overlap formula is differentiated in three pieces: `hasDerivAt_DABov_half_comp`
(twice, with the two curves exchanged) and `hasDerivAt_mul_mul_Hint_rpow_comp`; the quotient
`x / A` in `dDAB` is `hasDerivAt_rpow_one_div_div_comp`.  `Dxy_comm` and `DAB_comm` record the
symmetry of the denominator.
-/

open MeasureTheory Set Filter

open scoped Topology

namespace Auctions

namespace Extremal

/-- `Dxy` is symmetric in its first two arguments, for all real arguments.

Proof sketch.  Unfold `Dxy`; rewrite the condition `y + x < 1` as `x + y < 1` (`add_comm`) and
`Hint y x k` as `Hint x y k` (`Hint_comm`); `split_ifs` and `ring` in both cases. -/
theorem Dxy_comm (x y k : ℝ) : Dxy x y k = Dxy y x k := by
  unfold Dxy
  rw [add_comm y x, Hint_comm y x]
  split_ifs <;> ring

/-- `DAB` is symmetric in the two atom masses. -/
theorem DAB_comm (A B k : ℝ) : DAB A B k = DAB B A k :=
  Dxy_comm _ _ _

/-- The formula of `DAB` for the overlap region, in the atom masses `A`, `B`, with
`x = A ^ (1 / k)`, `y = B ^ (1 / k)`:
`1 - k + k * (x + y) + A + B - 2 * A * (1 - y) ^ (1 - k) - 2 * B * (1 - x) ^ (1 - k)
  + 2 * (1 - k) * A * B * Hint x y k`.
It equals `DAB A B k` where `x + y < 1` (`DAB_eq_of_overlap`). -/
noncomputable def DABov (A B k : ℝ) : ℝ :=
  1 - k + k * (A ^ (1 / k) + B ^ (1 / k)) + A + B
    - 2 * A * (1 - B ^ (1 / k)) ^ (1 - k) - 2 * B * (1 - A ^ (1 / k)) ^ (1 - k)
    + 2 * (1 - k) * A * B * Hint (A ^ (1 / k)) (B ^ (1 / k)) k

/-- The closed form of `DAB` on the overlap region, in the atom masses.

Proof sketch.  Unfold `DAB`, `Dxy` and `DABov`, `rw [ite_eq_left hov]`, and rewrite
`(A ^ (1 / k)) ^ k = A` and `(B ^ (1 / k)) ^ k = B` with `rpow_one_div_rpow hk hA`; `ring`. -/
theorem DAB_eq_of_overlap {A B k : ℝ} (hk : k ≠ 0) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hov : A ^ (1 / k) + B ^ (1 / k) < 1) : DAB A B k = DABov A B k := by
  unfold DAB Dxy DABov
  rw [ite_eq_left hov, rpow_one_div_rpow hk hA, rpow_one_div_rpow hk hB]
  ring

/-- The overlap condition is open along continuous curves of positive atom masses: if it holds
at `s`, then it holds, together with positivity, for all `r` near `s`.

Proof sketch.  `r ↦ a r ^ (1 / k) + b r ^ (1 / k)` is continuous at `s`
(`ContinuousAt.rpow_const` with `Or.inl has.ne'`, `ContinuousAt.add`), so the strict inequality
is preserved near `s` (`ContinuousAt.eventually_lt` against `continuousAt_const`, or
`(ha.rpow_const _).add (hb.rpow_const _) |>.eventually (gt_mem_nhds hov)`); positivity is
preserved by `ha.eventually (lt_mem_nhds has)`.  Combine with `Filter.Eventually.and`. -/
theorem eventually_overlap {k : ℝ} {a b : ℝ → ℝ} {s : ℝ}
    (ha : ContinuousAt a s) (hb : ContinuousAt b s) (has : 0 < a s) (hbs : 0 < b s)
    (hov : a s ^ (1 / k) + b s ^ (1 / k) < 1) :
    ∀ᶠ r in 𝓝 s, 0 < a r ∧ 0 < b r ∧ a r ^ (1 / k) + b r ^ (1 / k) < 1 := by
  have h1 : ContinuousAt (fun r => a r ^ (1 / k) + b r ^ (1 / k)) s :=
    (ha.rpow_const (Or.inl has.ne')).add (hb.rpow_const (Or.inl hbs.ne'))
  filter_upwards [ha.eventually (lt_mem_nhds has), hb.eventually (lt_mem_nhds hbs),
    h1.eventually (gt_mem_nhds hov)] with r h2 h3 h4
  exact ⟨h2, h3, h4⟩

/-- The derivative of `(1 - y) ^ (1 - k)` with `y = b ^ (1 / k)` along a curve `b` of atom
masses in `(0, 1)`: `-((1 - k) * (1 - y) ^ (-k) * (y / (k * b s) * b'))`.

Proof sketch.  `r ↦ 1 - b r ^ (1 / k)` has derivative `-(y / (k * b s) * b')`
(`hasDerivAt_rpow_one_div_comp`, `HasDerivAt.const_sub`), and its value at `s` is nonzero
because `y < 1` (`rpow_one_div_mem_Ioo`).  `HasDerivAt.rpow_const` (with `Or.inl`) gives the
derivative `-(y / (k * b s) * b') * (1 - k) * (1 - y) ^ (1 - k - 1)`; rewrite the exponent with
`show (1 - k - 1 : ℝ) = -k by ring` and finish with `convert … using 1; ring`. -/
theorem hasDerivAt_one_sub_rpow_comp {k : ℝ} (hk : 0 < k) {b : ℝ → ℝ} {b' s : ℝ}
    (hb : HasDerivAt b b' s) (hbs : b s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun r => (1 - b r ^ (1 / k)) ^ (1 - k))
      (-((1 - k) * (1 - b s ^ (1 / k)) ^ (-k) * (b s ^ (1 / k) / (k * b s) * b'))) s := by
  have hy := rpow_one_div_mem_Ioo hk hbs
  have h1 := (hasDerivAt_rpow_one_div_comp (k := k) hb hbs.1).const_sub 1
  have h2 := h1.rpow_const (p := 1 - k) (Or.inl (sub_pos.2 hy.2).ne')
  have e : (1 - k - 1 : ℝ) = -k := by ring
  rw [e] at h2
  convert h2 using 1
  ring

/-- The partial derivative of `DAB` in its first argument on the overlap region
(`hasDerivAt_DAB_left`): `1 + x / A - 2 * (1 - y) ^ (1 - k) + 2 * (1 - k) * B * Hint x y k` with
`x = A ^ (1 / k)`, `y = B ^ (1 / k)`.  By symmetry the partial derivative in the second argument
is `dDAB B A k`. -/
noncomputable def dDAB (A B k : ℝ) : ℝ :=
  1 + A ^ (1 / k) / A - 2 * (1 - B ^ (1 / k)) ^ (1 - k)
    + 2 * (1 - k) * B * Hint (A ^ (1 / k)) (B ^ (1 / k)) k

/-- The derivative along a pair of curves of the part of the overlap formula `DABov` that
contains `x = a ^ (1 / k)` outside the integral:
`r ↦ k * x r + a r - 2 * b r * (1 - x r) ^ (1 - k)` has derivative
`(x / a s + 1 + 2 * (1 - k) * b s * (1 - x) ^ (-k) * x / (k * a s)) * a'
  - 2 * (1 - x) ^ (1 - k) * b'` at `s`.  Nothing is assumed about the value of `b`.

Proof sketch.  `k * a r ^ (1 / k)` has derivative `k * (x / (k * a s) * a')`
(`hasDerivAt_rpow_one_div_comp`, `HasDerivAt.const_mul`); `(1 - a r ^ (1 / k)) ^ (1 - k)` has
derivative `-((1 - k) * (1 - x) ^ (-k) * (x / (k * a s) * a'))`
(`hasDerivAt_one_sub_rpow_comp`); the product with `2 * b r` by `HasDerivAt.mul`.  Combine with
`HasDerivAt.add`, `HasDerivAt.sub`; `convert … using 1`, `field_simp`, `ring` (`a s ≠ 0`,
`k ≠ 0`). -/
theorem hasDerivAt_DABov_half_comp {k : ℝ} (hk : 0 < k) {a b : ℝ → ℝ} {a' b' s : ℝ}
    (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s) (has : a s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun r => k * a r ^ (1 / k) + a r - 2 * b r * (1 - a r ^ (1 / k)) ^ (1 - k))
      ((a s ^ (1 / k) / a s + 1
          + 2 * (1 - k) * b s * (1 - a s ^ (1 / k)) ^ (-k) * a s ^ (1 / k) / (k * a s)) * a'
        - 2 * (1 - a s ^ (1 / k)) ^ (1 - k) * b') s := by
  have h1 := (hasDerivAt_rpow_one_div_comp (k := k) ha has.1).const_mul k
  have h2 := hasDerivAt_one_sub_rpow_comp hk ha has
  have h3 : HasDerivAt
      (fun r => k * a r ^ (1 / k) + a r - 2 * b r * (1 - a r ^ (1 / k)) ^ (1 - k)) _ s :=
    (h1.add ha).sub ((hb.const_mul 2).mul h2)
  convert h3 using 1
  have h4 := has.1.ne'
  have h5 := hk.ne'
  field_simp
  ring

/-- The derivative along a pair of curves of atom masses in `(0, 1)` of the term of the overlap
formula `DABov` with the integral: with `x = a s ^ (1 / k)`, `y = b s ^ (1 / k)`, the function
`r ↦ a r * b r * Hint (a r ^ (1 / k)) (b r ^ (1 / k)) k` has derivative
`(a' * b s + a s * b') * Hint x y k - b s * (1 - x) ^ (-k) * x / (k * a s) * a'
  - a s * (1 - y) ^ (-k) * y / (k * b s) * b'` at `s`.

Proof sketch.  `(ha.mul hb).mul (hasDerivAt_Hint_rpow_comp hk ha hb has hbs)`; then
`convert … using 1`, `field_simp`, `ring` (`a s ≠ 0`, `b s ≠ 0`, `k ≠ 0`): the factor `a s` of
the product cancels one factor of `a s ^ 2` in the derivative of `Hint`, likewise for `b s`. -/
theorem hasDerivAt_mul_mul_Hint_rpow_comp {k : ℝ} (hk : 0 < k) {a b : ℝ → ℝ} {a' b' s : ℝ}
    (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s)
    (has : a s ∈ Ioo (0:ℝ) 1) (hbs : b s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun r => a r * b r * Hint (a r ^ (1 / k)) (b r ^ (1 / k)) k)
      ((a' * b s + a s * b') * Hint (a s ^ (1 / k)) (b s ^ (1 / k)) k
        - b s * (1 - a s ^ (1 / k)) ^ (-k) * a s ^ (1 / k) / (k * a s) * a'
        - a s * (1 - b s ^ (1 / k)) ^ (-k) * b s ^ (1 / k) / (k * b s) * b') s := by
  have h : HasDerivAt (fun r => a r * b r * Hint (a r ^ (1 / k)) (b r ^ (1 / k)) k) _ s :=
    (ha.mul hb).mul (hasDerivAt_Hint_rpow_comp hk ha hb has hbs)
  convert h using 1
  simp only [Pi.mul_apply]
  have h1 := has.1.ne'
  have h2 := hbs.1.ne'
  have h3 := hk.ne'
  field_simp
  ring

/-- The derivative of the overlap formula `DABov` along a pair of curves of atom masses in
`(0, 1)`: `r ↦ DABov (a r) (b r) k` has derivative
`dDAB (a s) (b s) k * a' + dDAB (b s) (a s) k * b'` at `s`.  The overlap condition is not needed
for the formula.

Proof sketch.  Write `x r = a r ^ (1 / k)`, `y r = b r ^ (1 / k)`.  `DABov (a r) (b r) k` is
`1 - k` plus `k * x r + a r - 2 * b r * (1 - x r) ^ (1 - k)`, plus the same expression with the
two curves exchanged, plus `2 * (1 - k)` times `a r * b r * Hint (x r) (y r) k`.  Differentiate
the three pieces with `hasDerivAt_DABov_half_comp` (twice) and
`hasDerivAt_mul_mul_Hint_rpow_comp`.  In the result the coefficient of `a'` contains
`2 * (1 - k) * b * (1 - x) ^ (-k) * x / (k * a)` from the first piece and its negative from the
last piece: they cancel, and likewise for `b'`.  Finish with `convert … using 1`,
`unfold dDAB`, `Hint_comm` for the coefficient of `b'`, and `ring`. -/
theorem hasDerivAt_DABov_comp {k : ℝ} (hk : 0 < k) {a b : ℝ → ℝ} {a' b' s : ℝ}
    (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s)
    (has : a s ∈ Ioo (0:ℝ) 1) (hbs : b s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun r => DABov (a r) (b r) k)
      (dDAB (a s) (b s) k * a' + dDAB (b s) (a s) k * b') s := by
  have h1 := hasDerivAt_DABov_half_comp hk ha hb has
  have h2 := hasDerivAt_DABov_half_comp hk hb ha hbs
  have h3 := (hasDerivAt_mul_mul_Hint_rpow_comp hk ha hb has hbs).const_mul (2 * (1 - k))
  have h4 := ((h1.add h2).add h3).const_add (1 - k)
  have h5 : HasDerivAt (fun r => DABov (a r) (b r) k) _ s :=
    h4.congr_of_eventuallyEq (Eventually.of_forall fun r => by
      simp only [DABov, Pi.add_apply]
      ring)
  convert h5 using 1
  unfold dDAB
  rw [Hint_comm (b s ^ (1 / k))]
  ring

/-- The derivative of `DAB` along a pair of curves of atom masses in the overlap region:
`r ↦ DAB (a r) (b r) k` has derivative `dDAB (a s) (b s) k * a' + dDAB (b s) (a s) k * b'` at
`s`.

Proof sketch.  By `eventually_overlap` (continuity from `HasDerivAt.continuousAt`) and
`DAB_eq_of_overlap`, the function equals `r ↦ DABov (a r) (b r) k` near `s`; conclude with
`hasDerivAt_DABov_comp` and `HasDerivAt.congr_of_eventuallyEq`. -/
theorem hasDerivAt_DAB_comp {k : ℝ} (hk : 0 < k) {a b : ℝ → ℝ} {a' b' s : ℝ}
    (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s)
    (has : a s ∈ Ioo (0:ℝ) 1) (hbs : b s ∈ Ioo (0:ℝ) 1)
    (hov : a s ^ (1 / k) + b s ^ (1 / k) < 1) :
    HasDerivAt (fun r => DAB (a r) (b r) k)
      (dDAB (a s) (b s) k * a' + dDAB (b s) (a s) k * b') s := by
  refine (hasDerivAt_DABov_comp hk ha hb has hbs).congr_of_eventuallyEq ?_
  filter_upwards [eventually_overlap ha.continuousAt hb.continuousAt has.1 hbs.1 hov] with r hr
  exact DAB_eq_of_overlap hk.ne' hr.1.le hr.2.1.le hr.2.2

/-- On the overlap region, `∂DAB/∂A = 1 + x / A - 2 * (1 - y) ^ (1 - k) + 2 * (1 - k) * B * H`
with `x = A ^ (1 / k)`, `y = B ^ (1 / k)`, `H = Hint x y k`.

Proof sketch.  `hasDerivAt_DAB_comp hk.1 (hasDerivAt_id' A) (hasDerivAt_const A B) hA hB hov`
gives the derivative `dDAB A B k * 1 + dDAB B A k * 0`; `simpa [dDAB] using …`. -/
theorem hasDerivAt_DAB_left {A B k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (hA : A ∈ Ioo (0:ℝ) 1)
    (hB : B ∈ Ioo (0:ℝ) 1) (hov : A ^ (1 / k) + B ^ (1 / k) < 1) :
    HasDerivAt (fun a => DAB a B k)
      (1 + A ^ (1 / k) / A - 2 * (1 - B ^ (1 / k)) ^ (1 - k)
        + 2 * (1 - k) * B * Hint (A ^ (1 / k)) (B ^ (1 / k)) k) A := by
  have h := hasDerivAt_DAB_comp hk.1 (a := fun r => r) (b := fun _ => B) (hasDerivAt_id' A)
    (hasDerivAt_const A B) hA hB hov
  simp only [mul_one, mul_zero, add_zero] at h
  exact h

/-- On the overlap region, `∂DAB/∂B = 1 + y / B - 2 * (1 - x) ^ (1 - k) + 2 * (1 - k) * A * H`
with `x = A ^ (1 / k)`, `y = B ^ (1 / k)`, `H = Hint x y k`.

Proof sketch.  `hasDerivAt_DAB_comp hk.1 (hasDerivAt_const B A) (hasDerivAt_id' B) hA hB hov`
gives `dDAB A B k * 0 + dDAB B A k * 1`; unfold `dDAB` and rewrite `Hint y x k = Hint x y k`
with `Hint_comm`. -/
theorem hasDerivAt_DAB_right {A B k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (hA : A ∈ Ioo (0:ℝ) 1)
    (hB : B ∈ Ioo (0:ℝ) 1) (hov : A ^ (1 / k) + B ^ (1 / k) < 1) :
    HasDerivAt (fun b => DAB A b k)
      (1 + B ^ (1 / k) / B - 2 * (1 - A ^ (1 / k)) ^ (1 - k)
        + 2 * (1 - k) * A * Hint (A ^ (1 / k)) (B ^ (1 / k)) k) B := by
  have h := hasDerivAt_DAB_comp hk.1 (a := fun _ => A) (b := fun r => r) (hasDerivAt_const B A)
    (hasDerivAt_id' B) hA hB hov
  simp only [mul_one, mul_zero, zero_add] at h
  rw [dDAB, Hint_comm] at h
  exact h

/-- The derivative of the quotient `x / a` with `x = a ^ (1 / k)` along a curve `a` of positive
atom masses, for `k ≠ 0`: `(1 - k) * x / (k * a s ^ 2) * a'`.

Proof sketch.  `HasDerivAt.div` applied to `hasDerivAt_rpow_one_div_comp ha has` and `ha`
(`a s ≠ 0`) gives `(x / (k * a s) * a' * a s - x * a') / a s ^ 2`; `convert … using 1` and
`field_simp`. -/
theorem hasDerivAt_rpow_one_div_div_comp {k : ℝ} (hk : k ≠ 0) {a : ℝ → ℝ} {a' s : ℝ}
    (ha : HasDerivAt a a' s) (has : 0 < a s) :
    HasDerivAt (fun r => a r ^ (1 / k) / a r)
      ((1 - k) * a s ^ (1 / k) / (k * a s ^ 2) * a') s := by
  have h : HasDerivAt (fun r => a r ^ (1 / k) / a r) _ s :=
    (hasDerivAt_rpow_one_div_comp (k := k) ha has).div ha has.ne'
  convert h using 1
  have h1 := has.ne'
  field_simp

/-- The derivative of the closed form `dDAB` along a pair of curves of atom
masses: with `x = a s ^ (1 / k)`, `y = b s ^ (1 / k)`, the function `r ↦ dDAB (a r) (b r) k`
has derivative
`-((1 - k) * x / (k * a s ^ 2) * (2 * b s * (1 - x) ^ (-k) - 1)) * a'
  + 2 * (1 - k) * Hint x y k * b'` at `s`.  The overlap condition is not needed.

Proof sketch.  Unfold `dDAB` and differentiate term by term.  `a r ^ (1 / k) / a r` has
derivative `(1 - k) * x / (k * a s ^ 2) * a'` (`hasDerivAt_rpow_one_div_div_comp`).
`2 * (1 - b r ^ (1 / k)) ^ (1 - k)` has derivative
`2 * -((1 - k) * (1 - y) ^ (-k) * (y / (k * b s) * b'))` (`hasDerivAt_one_sub_rpow_comp`).
`2 * (1 - k) * (b r * Hint …)` by `HasDerivAt.mul` and `hasDerivAt_Hint_rpow_comp`: its `b'`
part contains `-2 * (1 - k) * (1 - y) ^ (-k) * y / (k * b s) * b'`, which cancels the previous
term.  Finish with `convert … using 1`, `field_simp`, `ring`. -/
theorem hasDerivAt_dDAB_comp {k : ℝ} (hk : 0 < k) {a b : ℝ → ℝ} {a' b' s : ℝ}
    (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s)
    (has : a s ∈ Ioo (0:ℝ) 1) (hbs : b s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun r => dDAB (a r) (b r) k)
      (-((1 - k) * a s ^ (1 / k) / (k * a s ^ 2)
          * (2 * b s * (1 - a s ^ (1 / k)) ^ (-k) - 1)) * a'
        + 2 * (1 - k) * Hint (a s ^ (1 / k)) (b s ^ (1 / k)) k * b') s := by
  have h1 := hasDerivAt_rpow_one_div_div_comp hk.ne' ha has.1
  have h2 := (hasDerivAt_one_sub_rpow_comp hk hb hbs).const_mul 2
  have h3 := (hb.mul (hasDerivAt_Hint_rpow_comp hk ha hb has hbs)).const_mul (2 * (1 - k))
  have h4 := ((h1.sub h2).add h3).const_add 1
  have h5 : HasDerivAt (fun r => dDAB (a r) (b r) k) _ s :=
    h4.congr_of_eventuallyEq (Eventually.of_forall fun r => by
      simp only [dDAB, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
      ring)
  convert h5 using 1
  have h6 := has.1.ne'
  have h7 := hbs.1.ne'
  have h8 := hk.ne'
  field_simp
  ring

/-- The derivative in `A` of the closed form `dDAB A B k` is
`-((1 - k) * x / (k * A ^ 2) * (2 * B * (1 - x) ^ (-k) - 1))` with `x = A ^ (1 / k)`.  On the
overlap region, where `dDAB A B k` is `∂DAB/∂A` (`hasDerivAt_DAB_left`), this is `∂²DAB/∂A²`
(`deriv_deriv_DAB_left`).  No overlap hypothesis is needed for the statement about `dDAB`.

Proof sketch.  `hasDerivAt_dDAB_comp hk.1 (hasDerivAt_id' A) (hasDerivAt_const A B) hA hB`,
then `simpa using …` (the coefficient of `b' = 0` vanishes). -/
theorem hasDerivAt_dDAB_left {A B k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (hA : A ∈ Ioo (0:ℝ) 1)
    (hB : B ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun a => dDAB a B k)
      (-((1 - k) * A ^ (1 / k) / (k * A ^ 2) * (2 * B * (1 - A ^ (1 / k)) ^ (-k) - 1))) A := by
  have h := hasDerivAt_dDAB_comp hk.1 (a := fun r => r) (b := fun _ => B) (hasDerivAt_id' A)
    (hasDerivAt_const A B) hA hB
  simp only [mul_one, mul_zero, add_zero] at h
  exact h

/-- The derivative in `B` of the closed form `dDAB A B k` is `2 * (1 - k) * Hint x y k` with
`x = A ^ (1 / k)`, `y = B ^ (1 / k)`.  On the overlap region, where `dDAB A B k` is `∂DAB/∂A`
(`hasDerivAt_DAB_left`), this is `∂²DAB/∂A∂B` (`deriv_deriv_DAB_mixed`).  No overlap hypothesis
is needed for the statement about `dDAB`.

Proof sketch.  `hasDerivAt_dDAB_comp hk.1 (hasDerivAt_const B A) (hasDerivAt_id' B) hA hB`,
then `simpa using …` (the coefficient of `a' = 0` vanishes). -/
theorem hasDerivAt_dDAB_right {A B k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (hA : A ∈ Ioo (0:ℝ) 1)
    (hB : B ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun b => dDAB A b k)
      (2 * (1 - k) * Hint (A ^ (1 / k)) (B ^ (1 / k)) k) B := by
  have h := hasDerivAt_dDAB_comp hk.1 (a := fun _ => A) (b := fun r => r) (hasDerivAt_const B A)
    (hasDerivAt_id' B) hA hB
  simp only [mul_one, mul_zero, zero_add] at h
  exact h

/-- On the overlap region, `∂²DAB/∂A² = -((1 - k) * x / (k * A ^ 2) * (2 * B * (1 - x) ^ (-k) - 1))`
with `x = A ^ (1 / k)`, as a statement about the iterated derivative of `DAB` itself.

Proof sketch.  For `a` near `A` the point `(a, B)` is in `(0, 1) ^ 2` and in the overlap region
(`eventually_overlap`, `Ioo_mem_nhds`), so `deriv (fun a => DAB a B k) a = dDAB a B k` there
(`hasDerivAt_DAB_left`).  `Filter.EventuallyEq.deriv_eq` and `hasDerivAt_dDAB_left`. -/
theorem deriv_deriv_DAB_left {A B k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (hA : A ∈ Ioo (0:ℝ) 1)
    (hB : B ∈ Ioo (0:ℝ) 1) (hov : A ^ (1 / k) + B ^ (1 / k) < 1) :
    deriv (fun a => deriv (fun a => DAB a B k) a) A
      = -((1 - k) * A ^ (1 / k) / (k * A ^ 2) * (2 * B * (1 - A ^ (1 / k)) ^ (-k) - 1)) := by
  have hev : (fun a => deriv (fun a => DAB a B k) a) =ᶠ[𝓝 A] fun a => dDAB a B k := by
    filter_upwards [eventually_overlap (k := k) (a := fun r => r) (b := fun _ => B)
      continuousAt_id continuousAt_const hA.1 hB.1 hov, Ioo_mem_nhds hA.1 hA.2] with a h1 h2
    exact (hasDerivAt_DAB_left hk h2 hB h1.2.2).deriv
  rw [hev.deriv_eq]
  exact (hasDerivAt_dDAB_left hk hA hB).deriv

/-- On the overlap region, `∂²DAB/∂A∂B = 2 * (1 - k) * Hint x y k` with `x = A ^ (1 / k)`,
`y = B ^ (1 / k)`, as a statement about `DAB` itself: the derivative in `B` of the partial
derivative of `DAB` in `A`.

Proof sketch.  For `b` near `B` the point `(A, b)` is in `(0, 1) ^ 2` and in the overlap region
(`eventually_overlap`, `Ioo_mem_nhds`), so `deriv (fun a => DAB a b k) A = dDAB A b k` there
(`hasDerivAt_DAB_left`).  `Filter.EventuallyEq.deriv_eq` and `hasDerivAt_dDAB_right`. -/
theorem deriv_deriv_DAB_mixed {A B k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (hA : A ∈ Ioo (0:ℝ) 1)
    (hB : B ∈ Ioo (0:ℝ) 1) (hov : A ^ (1 / k) + B ^ (1 / k) < 1) :
    deriv (fun b => deriv (fun a => DAB a b k) A) B
      = 2 * (1 - k) * Hint (A ^ (1 / k)) (B ^ (1 / k)) k := by
  have hev : (fun b => deriv (fun a => DAB a b k) A) =ᶠ[𝓝 B] fun b => dDAB A b k := by
    filter_upwards [eventually_overlap (k := k) (a := fun _ => A) (b := fun r => r)
      continuousAt_const continuousAt_id hA.1 hB.1 hov, Ioo_mem_nhds hB.1 hB.2] with b h1 h2
    exact (hasDerivAt_DAB_left hk hA h2 h1.2.2).deriv
  rw [hev.deriv_eq]
  exact (hasDerivAt_dDAB_right hk hA hB).deriv

/-- Sanity check: `DABov` unfolds to the overlap formula in the atom masses. -/
example (A B k : ℝ) :
    DABov A B k = 1 - k + k * (A ^ (1 / k) + B ^ (1 / k)) + A + B
      - 2 * A * (1 - B ^ (1 / k)) ^ (1 - k) - 2 * B * (1 - A ^ (1 / k)) ^ (1 - k)
      + 2 * (1 - k) * A * B * Hint (A ^ (1 / k)) (B ^ (1 / k)) k :=
  rfl

/-- Sanity check: `dDAB` unfolds to the stated first partial derivative. -/
example (A B k : ℝ) :
    dDAB A B k = 1 + A ^ (1 / k) / A - 2 * (1 - B ^ (1 / k)) ^ (1 - k)
      + 2 * (1 - k) * B * Hint (A ^ (1 / k)) (B ^ (1 / k)) k :=
  rfl

/-- Sanity check: in the ordered case the denominator at two point masses at `1` is `1 - k`,
which is `(1 - k) * |1 + 1 - 1|`. -/
example (k : ℝ) : Dxy 1 1 k = 1 - k := by
  rw [Dxy, ite_eq_right (by norm_num), Real.one_rpow]
  ring

/-- Sanity check: where `x + y = 1` the ordered case applies and `Dxy x (1 - x) k` is
`x ^ k + (1 - x) ^ k - 1`. -/
example (x k : ℝ) : Dxy x (1 - x) k = x ^ k + (1 - x) ^ k - 1 := by
  rw [Dxy, ite_eq_right (by simp)]
  ring

end Extremal

end Auctions
