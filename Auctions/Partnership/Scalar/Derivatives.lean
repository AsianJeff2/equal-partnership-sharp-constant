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
* `hasDerivAt_dDAB_left`:
  `∂²DAB/∂A² = -((1 - k) * x / (k * A ^ 2) * (2 * B * (1 - x) ^ (-k) - 1))`;
* `hasDerivAt_dDAB_right`: `∂²DAB/∂A∂B = 2 * (1 - k) * H`.

All four are special cases of two statements along a pair of differentiable curves
`r ↦ (a r, b r)` of atom masses, `hasDerivAt_DAB_comp` (from `hasDerivAt_DABov_comp` for the
overlap formula) and `hasDerivAt_dDAB_comp`; the curve
form is what the argument along antidiagonals in `Auctions.Partnership.Scalar.Antidiagonal`
uses.  `Dxy_comm` and `DAB_comm` record the symmetry of the denominator.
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

/-- The derivative of the overlap formula `DABov` along a pair of curves of atom masses in
`(0, 1)`: `r ↦ DABov (a r) (b r) k` has derivative
`dDAB (a s) (b s) k * a' + dDAB (b s) (a s) k * b'` at `s`.  The overlap condition is not needed
for the formula.

Proof sketch.  Write `x r = a r ^ (1 / k)`, `y r = b r ^ (1 / k)`, and unfold `DABov`.
Differentiate term by term: `x`, `y` by `hasDerivAt_rpow_one_div_comp`; `(1 - y r) ^ (1 - k)`
and `(1 - x r) ^ (1 - k)` by `hasDerivAt_one_sub_rpow_comp`; the last factor by
`hasDerivAt_Hint_rpow_comp`; products and sums by `HasDerivAt.mul`, `HasDerivAt.add`,
`HasDerivAt.sub`, `HasDerivAt.const_mul`, `HasDerivAt.const_add`.  In the result the coefficient
of `a'` contains `2 * b * (1 - k) * (1 - x) ^ (-k) * x / (k * a)` from the term
`-2 * b * (1 - x) ^ (1 - k)` and `-2 * (1 - k) * a * b * (1 - x) ^ (-k) * x / (k * a ^ 2)` from
the last term: they cancel, and likewise for `b'`.  Finish with `convert … using 1`,
`unfold dDAB`, `Hint_comm` for the coefficient of `b'`, `field_simp` and `ring` (`a s ≠ 0`,
`b s ≠ 0`, `k ≠ 0`). -/
theorem hasDerivAt_DABov_comp {k : ℝ} (hk : 0 < k) {a b : ℝ → ℝ} {a' b' s : ℝ}
    (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s)
    (has : a s ∈ Ioo (0:ℝ) 1) (hbs : b s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun r => DABov (a r) (b r) k)
      (dDAB (a s) (b s) k * a' + dDAB (b s) (a s) k * b') s := by
  sorry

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

/-- The derivative of the first partial derivative `dDAB` along a pair of curves of atom
masses: with `x = a s ^ (1 / k)`, `y = b s ^ (1 / k)`, the function `r ↦ dDAB (a r) (b r) k`
has derivative
`-((1 - k) * x / (k * a s ^ 2) * (2 * b s * (1 - x) ^ (-k) - 1)) * a'
  + 2 * (1 - k) * Hint x y k * b'` at `s`.  The overlap condition is not needed.

Proof sketch.  Unfold `dDAB` and differentiate term by term.  `a r ^ (1 / k) / a r` has
derivative `(1 - k) * x / (k * a s ^ 2) * a'` (`hasDerivAt_rpow_one_div_comp`, `HasDerivAt.div`
with `a s ≠ 0`).  `-2 * (1 - b r ^ (1 / k)) ^ (1 - k)` has derivative
`2 * (1 - k) * (1 - y) ^ (-k) * (y / (k * b s) * b')` (`hasDerivAt_one_sub_rpow_comp`).
`2 * (1 - k) * b r * Hint …` by `HasDerivAt.mul` and `hasDerivAt_Hint_rpow_comp`: its `b'` part
contains
`-2 * (1 - k) * (1 - y) ^ (-k) * y / (k * b s) * b'`, which cancels the previous term.  Finish
with `convert … using 1`, `field_simp`, `ring`. -/
theorem hasDerivAt_dDAB_comp {k : ℝ} (hk : 0 < k) {a b : ℝ → ℝ} {a' b' s : ℝ}
    (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s)
    (has : a s ∈ Ioo (0:ℝ) 1) (hbs : b s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun r => dDAB (a r) (b r) k)
      (-((1 - k) * a s ^ (1 / k) / (k * a s ^ 2)
          * (2 * b s * (1 - a s ^ (1 / k)) ^ (-k) - 1)) * a'
        + 2 * (1 - k) * Hint (a s ^ (1 / k)) (b s ^ (1 / k)) k * b') s := by
  sorry

/-- `∂²DAB/∂A² = -((1 - k) * x / (k * A ^ 2) * (2 * B * (1 - x) ^ (-k) - 1))` with
`x = A ^ (1 / k)`: the derivative in `A` of the first partial derivative `dDAB A B k`.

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

/-- `∂²DAB/∂A∂B = 2 * (1 - k) * Hint x y k` with `x = A ^ (1 / k)`, `y = B ^ (1 / k)`: the
derivative in `B` of the first partial derivative `dDAB A B k`.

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
