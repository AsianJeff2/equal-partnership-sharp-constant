# The scalar problem: derivatives of the denominator and the reduction to the diagonal

Lean modules: `Auctions.Partnership.Scalar.HintCalculus`, `Auctions.Partnership.Scalar.Derivatives`,
`Auctions.Partnership.Scalar.Continuity`, `Auctions.Partnership.Scalar.Antidiagonal`
(namespace `Auctions.Extremal`). Definitions: `Auctions.Partnership.Scalar.Defs`.

## Setting

Fix `0 < k < 1`. For atom masses `A, B ∈ [0, 1]` put `x = A^(1/k)`, `y = B^(1/k)` (so `x^k = A`,
`y^k = B`), and

    psi A B = 1 - A - B + 2AB,
    H(x, y) = ∫_x^{1-y} t^(-k) (1-t)^(-k) dt                               (`Hint x y k`),
    D(A, B) = 1 - k + k(x + y) + A + B - 2A(1-y)^(1-k) - 2B(1-x)^(1-k) + 2(1-k) A B H(x, y)
                                                        if x + y < 1 (the overlap region),
    D(A, B) = A + B - k(x + y) - 1 + k                  if x + y ≥ 1 (the ordered region)

(`DAB A B k = Dxy x y k`). The scalar problem asks for the largest `c` with `c D ≤ psi`
everywhere. Write `F_c = psi - c D`. The files described here prove three things:

1. the first and second partial derivatives of `D` in `(A, B)` on the overlap region, in closed
   form (Sections D1, D2);
2. continuity of `D` on `[0, 1]² × (0, 1)`, including across `x + y = 1` (Section C);
3. the reduction to the diagonal (Section A): if on the segment between `(A, B)` and `(B, A)`
   the overlap condition holds and `4 ≤ c (1-k) S`, where

       S(A, B) = 4 H + x/(k A²) (2B (1-x)^(-k) - 1) + y/(k B²) (2A (1-y)^(-k) - 1)    (`antiS A B k`),

   then `F_c((A+B)/2, (A+B)/2) ≤ F_c(A, B)`.

Item 3 replaces a positivity statement for the full Hessian of `F_c` in `(A, B, k)` by a
one-dimensional convexity statement in closed form, without derivatives in `k`.

## H. The integral `H`

**Lemma H1** (`continuousOn_hintIntegrand`, `intervalIntegrable_hintIntegrand_of_mem`). The integrand
`f(t) = t^(-k) (1-t)^(-k)` is continuous on `(0, 1)`, hence integrable between any two points of
`(0, 1)`.

*Proof.* Both factors are real powers of continuous functions that do not vanish on `(0, 1)`. A
segment with endpoints in `(0, 1)` is a compact subset of `(0, 1)`.

**Lemma H2** (`Hint_comm`). `H(x, y) = H(y, x)` for all real `x, y, k`.

*Proof.* Substitute `t ↦ 1 - t`: `∫_y^{1-x} f(1-t) dt = ∫_x^{1-y} f(t) dt`, and `f(1-t) = f(t)`.

**Lemma H3** (`hasDerivAt_Hint_comp`). Let `u, v` be differentiable at `s` with
`u(s), v(s) ∈ (0, 1)`. Then `r ↦ H(u(r), v(r))` is differentiable at `s` with derivative
`-f(u(s)) u'(s) - f(1 - v(s)) v'(s)`, where `f(1 - v) = (1-v)^(-k) v^(-k)`.

*Proof.* By H1 and the fundamental theorem of calculus in both limits, `(p, q) ↦ ∫_p^q f` has
Fréchet derivative `(dp, dq) ↦ f(q) dq - f(p) dp` at every `(p, q) ∈ (0, 1)²`. Compose with
`r ↦ (u(r), 1 - v(r))`, whose derivative is `(u', -v')`. The overlap condition is not needed
because the integral is oriented.

**Lemma H4** (`rpow_one_div_mem_Ioo`, `rpow_one_div_rpow`, `rpow_one_div_rpow_neg`,
`hasDerivAt_rpow_one_div_comp`). For `A ∈ (0, 1)` and `x = A^(1/k)`: `x ∈ (0, 1)`, `x^k = A`,
`x^(-k) = 1/A`, and along a differentiable curve `a` with `a(s) > 0`,
`d/dr a(r)^(1/k) = x/(k a(s)) · a'(s)` with `x = a(s)^(1/k)`.

*Proof.* Rules for real powers; `(1/k) a^(1/k - 1) = a^(1/k)/(k a)`.

**Lemma H5** (`hasDerivAt_Hint_rpow_comp`). Let `a, b` be differentiable at `s` with
`a(s), b(s) ∈ (0, 1)`, and `x = a(s)^(1/k)`, `y = b(s)^(1/k)`. Then
`r ↦ H(a(r)^(1/k), b(r)^(1/k))` has derivative
`-(1-x)^(-k) x/(k a²) · a' - (1-y)^(-k) y/(k b²) · b'` at `s`.

*Proof.* H3 with `u = a^(1/k)`, `v = b^(1/k)` and H4:
`f(x) · x/(k a) = x^(-k) (1-x)^(-k) x/(k a) = (1-x)^(-k) x/(k a²)`, and the same for `y`.

## D1. First derivatives

**Lemma D1.1** (`Dxy_comm`, `DAB_comm`). `D(A, B) = D(B, A)`.

*Proof.* Both formulas are symmetric in `(x, y)`, the condition `x + y < 1` is symmetric, and
`H` is symmetric (H2).

**Lemma D1.2** (`DABov`, `DAB_eq_of_overlap`). For `A, B ≥ 0`, `k ≠ 0` and `x + y < 1`,
`DAB A B k` is the overlap formula of the Setting, written with `A`, `B` in place of `x^k`, `y^k`
(the function `DABov A B k`).

*Proof.* Unfold the definitions; `(A^(1/k))^k = A` by H4.

**Lemma D1.3** (`eventually_overlap`). If `a, b` are continuous at `s`, positive at `s`, and
`a(s)^(1/k) + b(s)^(1/k) < 1`, then positivity and the strict inequality hold near `s`.

*Proof.* `r ↦ a(r)^(1/k) + b(r)^(1/k)` is continuous at `s` because the bases are positive.

**Definition** (`dDAB`). `D₁(A, B) = 1 + x/A - 2(1-y)^(1-k) + 2(1-k) B H(x, y)`.

**Lemma D1.4** (`hasDerivAt_one_sub_rpow_comp`, `hasDerivAt_DABov_half_comp`,
`hasDerivAt_mul_mul_Hint_rpow_comp`, `hasDerivAt_DABov_comp`, `hasDerivAt_DAB_comp`).
Let `a, b` be differentiable at `s` with `a(s), b(s) ∈ (0, 1)`. Then

(i) `d/dr (1 - b(r)^(1/k))^(1-k) = -(1-k)(1-y)^(-k) y b'/(k b)`;

(ii) `r ↦ k x(r) + a(r) - 2 b(r) (1 - x(r))^(1-k)` has derivative
`(x/a + 1 + 2(1-k) b (1-x)^(-k) x/(k a)) a' - 2(1-x)^(1-k) b'` at `s` (here `b(s)` may be any
real number);

(iii) `r ↦ a(r) b(r) H(x(r), y(r))` has derivative
`(a' b + a b') H - b (1-x)^(-k) x/(k a) a' - a (1-y)^(-k) y/(k b) b'` at `s`;

(iv) the overlap formula along the curve, `r ↦ DABov(a(r), b(r))`, has derivative
`D₁(a, b) a' + D₁(b, a) b'` at `s`. If moreover `a(s)^(1/k) + b(s)^(1/k) < 1`, the same holds
for `r ↦ D(a(r), b(r))`.

*Proof.* (i), (ii): `x' = x a'/(k a)`, `y' = y b'/(k b)` (H4), the chain rule and the product
rule. (iii): the product rule and H5; the factor `a` cancels one factor of `a²` in H5, likewise
for `b`. (iv): the overlap formula is `1 - k`, plus the expression of (ii), plus the same
expression with `a` and `b` exchanged, plus `2(1-k)` times the product of (iii). The coefficient
of `a'` is therefore

    x/a + 1 - 2(1-y)^(1-k) + 2(1-k) b H + [2b(1-k)(1-x)^(-k) x/(k a)] - [2(1-k) b (1-x)^(-k) x/(k a)],

where the first bracket comes from (ii), that is from `-2b(1-x)^(1-k)`, and the second from
(iii), that is from the lower limit of `H`. The brackets cancel, which leaves `D₁(a, b)`. The
coefficient of `b'` is the same with the roles exchanged, `D₁(b, a)`, by H2. For the last
statement, near `s` the function `D(a(r), b(r))` equals the overlap formula (D1.2, D1.3), and
the derivative at `s` depends only on the function near `s`.

**Lemma D1.5** (`hasDerivAt_DAB_left`, `hasDerivAt_DAB_right`). On the overlap region, for
`A, B ∈ (0, 1)`:

    ∂D/∂A = 1 + x/A - 2(1-y)^(1-k) + 2(1-k) B H,      ∂D/∂B = 1 + y/B - 2(1-x)^(1-k) + 2(1-k) A H.

*Proof.* D1.4 with the curves `(r, B)` and `(A, r)`; H2 for the second formula.

## D2. Second derivatives

**Lemma D2.1** (`hasDerivAt_rpow_one_div_div_comp`, `hasDerivAt_dDAB_comp`). Let `a, b` be
differentiable at `s` with `a(s), b(s) ∈ (0, 1)`. Then `r ↦ x(r)/a(r)` has derivative
`(1-k) x/(k a²) a'` at `s` (for this, `a(s) > 0` and `k ≠ 0` suffice), and `r ↦ D₁(a(r), b(r))`
has derivative `D₁₁(a, b) a' + D₁₂(a, b) b'` at `s`, where

    D₁₁(A, B) = -(1-k) x/(k A²) (2B (1-x)^(-k) - 1),        D₁₂(A, B) = 2(1-k) H(x, y).

*Proof.* By the quotient rule and H4, `x/a` has derivative
`(x a'/(k a) · a - x a')/a² = (1-k) x/(k a²) a'`. `-2(1-y)^(1-k)` has derivative
`2(1-k)(1-y)^(-k) y b'/(k b)`. `2(1-k) b H` has derivative
`2(1-k) b' H - 2(1-k) b (1-x)^(-k) x/(k a²) a' - 2(1-k)(1-y)^(-k) y b'/(k b)` by H5. The two
terms with `(1-y)^(-k)` cancel. `D₁` is an explicit expression, so the overlap condition is not
needed here.

**Lemma D2.2** (`hasDerivAt_dDAB_left`, `hasDerivAt_dDAB_right`, `deriv_deriv_DAB_left`,
`deriv_deriv_DAB_mixed`). For all `A, B ∈ (0, 1)`, with no overlap condition, the closed form
`D₁` satisfies `∂D₁/∂A = D₁₁` and `∂D₁/∂B = D₁₂`. On the overlap region, and only there, `D₁` is
`∂D/∂A` (D1.5), and then `∂²D/∂A² = D₁₁(A, B)` and `∂/∂B (∂D/∂A) = D₁₂(A, B)`.

*Proof.* D2.1 with the curves `(r, B)` and `(A, r)`. For the last statement: the overlap region
is open (D1.3), so near `A` (respectively near `B`) the function `a ↦ ∂D/∂A (a, B)`
(respectively `b ↦ ∂D/∂A (A, b)`) equals `D₁` by D1.5, and the derivative at a point depends
only on the function near the point.

In terms of `F_c = psi - c D`: `(F_c)_AA = c(1-k) x/(k A²) (2B(1-x)^(-k) - 1)` and
`(F_c)_AB = 2 - 2c(1-k) H`.

## C. Continuity

Work in the coordinates `(x, y, k)`; let `T` be the closed overlap region `x, y ≥ 0`,
`x + y ≤ 1`, `k > 0` (`overlapRegion`).

**Lemma C1** (`rpow_mul_rpow_neg_mem_Icc`). For `0 ≤ x ≤ t` and `k > 0`: `0 ≤ x^k t^(-k) ≤ 1`.

*Proof.* If `t > 0` the product is `(x/t)^k` with `0 ≤ x/t ≤ 1`; if `t = 0` then `x = 0` and the
product is `0`.

**Lemma C2** (`rpow_mul_rpow_mul_Hint_eq_integral`). For `x + y ≤ 1`,
`x^k y^k H(x, y) = ∫_ℝ w_p(t) dt`, where for `p = (x, y, k)` the function `w_p` is
`x^k y^k t^(-k) (1-t)^(-k)` on `(x, 1-y]` and `0` elsewhere (`hintWeighted`).

*Proof.* The interval integral from `x` to `1 - y ≥ x` is the integral over `(x, 1-y]`; move the
constant inside.

**Lemma C3** (`abs_hintWeighted_le`). For `p ∈ T`: `|w_p(t)| ≤ 1` on `(0, 1]` and `w_p(t) = 0`
elsewhere.

*Proof.* If `x < t ≤ 1 - y` then `t ∈ (0, 1]` and `w_p(t) = (x^k t^(-k)) (y^k (1-t)^(-k))`, a
product of two numbers of `[0, 1]` by C1 (`x ≤ t`, `y ≤ 1 - t`).

**Lemma C4** (`eventually_hintWeighted_eq_zero`, `eventually_hintWeighted_eq`,
`continuousAt_rpow_mul_rpow_mul_hintIntegrand`, `continuousWithinAt_hintWeighted`). Let
`p₀ = (x₀, y₀, k₀)`.

(i) If `t < x₀` or `t > 1 - y₀`, then `w_p(t) = 0` for all `p` near `p₀`.

(ii) If `x₀ < t < 1 - y₀`, then `w_p(t) = x^k y^k t^(-k) (1-t)^(-k)` for all `p = (x, y, k)` near
`p₀`.

(iii) For `0 < t < 1` and `k₀ > 0`, `(x, y, k) ↦ x^k y^k t^(-k) (1-t)^(-k)` is continuous at
`p₀`.

(iv) For `p₀ ∈ T` and `t ∉ {x₀, 1 - y₀}`, `p ↦ w_p(t)` is continuous at `p₀` within `T`.

*Proof.* (i), (ii): the limits `x` and `1 - y` depend continuously on `p`, so a strict
inequality between `t` and a limit persists near `p₀`. (iii): `x^k`, `y^k` are continuous at
`(x₀, k₀)`, `(y₀, k₀)` because `k₀ > 0` (also where the base is `0`), while `t^(-k)`, `(1-t)^(-k)`
are continuous in `k` because the bases are positive. (iv): if `t < x₀` or `t > 1 - y₀` use (i);
otherwise `x₀ < t < 1 - y₀`, hence `0 < t < 1` because `x₀, y₀ ≥ 0`, and (ii), (iii) apply.

**Lemma C5** (`aestronglyMeasurable_hintWeighted`, `integrable_indicator_Ioc_zero_one`,
`ae_continuousWithinAt_hintWeighted`, `continuousOn_rpow_mul_Hint`). For every `p` the function
`w_p` is measurable; the indicator of `(0, 1]` is integrable; for `p₀ ∈ T` and almost every `t`,
`p ↦ w_p(t)` is continuous at `p₀` within `T`; and `(x, y, k) ↦ x^k y^k H(x, y)` is continuous
on `T`.

*Proof.* `w_p` is the indicator of an interval times a product of powers of `t` and `1 - t`. The
interval `(0, 1]` has finite measure. The set `{x₀, 1 - y₀}` excluded in C4 (iv) is finite, hence
null. The last statement is dominated convergence for the integral of C2, with the bound of C3.

**Lemma C6** (`Dxy_overlap_formula_eq_of_add_eq_one`). For `x, y ≥ 0`, `x + y = 1`, `k > 0` the
overlap formula and the ordered formula take the same value.

*Proof.* `1 - y = x`, `1 - x = y`, `H(x, 1-x) = 0`, and `x^k x^(1-k) = x` (also for `x = 0`), so
the difference of the two formulas is `2 - 2(x + y) = 0`.

**Lemma C7** (`DxyOverlapTriple`, `DxyOrdered`, `Dxy_eq_ite`, `continuousOn_DxyOverlap`,
`continuousOn_DxyOrdered`). Write the two formulas as functions of `p = (x, y, k)`. The overlap
formula is continuous on `T ∩ {k < 1}`, and the ordered formula is continuous on `{k > 0}`.

*Proof.* A real power `u^v` is jointly continuous at every point with `v > 0`, whatever the
base. The exponents that occur are `k` and `1 - k`, both positive. The last term of the overlap
formula is `2(1-k)` times the function of C5; all other terms are polynomial in the coordinates
and these powers.

**Proposition C8** (`continuousOn_Dxy`, `continuousOn_DAB`). `Dxy` is continuous in `(x, y, k)`
and `DAB` is continuous in `(A, B, k)` on `[0, 1]² × (0, 1)`.

*Proof.* The closure of `{x + y < 1}` lies in `{x + y ≤ 1}`, where the overlap formula is
continuous (C7); the ordered formula is continuous on the whole set (C7). The two agree on the
frontier `{x + y = 1}` (C6), so the function defined by cases is continuous. For `DAB`, compose
with `(A, B, k) ↦ (A^(1/k), B^(1/k), k)`, which is continuous for `k > 0` and maps the set into
itself.

## A. The antidiagonal

Fix `c`, `A, B ∈ (0, 1)`, and for `t ∈ [0, 1]` let

    a(t) = tA + (1-t)B,    b(t) = (1-t)A + tB,    g(t) = F_c(a(t), b(t))         (`antiSeg c k A B t`).

So `a + b = A + B`, `a' = A - B = -b'`, and `psi(a, b) = psi(m, m) - (A-B)²(2t-1)²/2` with
`m = (A+B)/2`.

**Lemma A1** (`segment_mem_Ioo`, `hasDerivAt_segment`, `antiSeg_endpoints`).
`a(t), b(t) ∈ (0, 1)`; `a` and `b` are differentiable with `a' = A - B` and `b' = B - A`;
`g(1) = F_c(A, B) = g(0)` and `g(1/2) = F_c(m, m)`.

*Proof.* Convex combinations; `a` and `b` are affine in `t`; `F_c` is symmetric by D1.1 and the
symmetry of `psi`.

**Lemma A2** (`hasDerivAt_antiSeg`). If `a(t)^(1/k) + b(t)^(1/k) < 1`, then `g` is differentiable
at `t` with

    g'(t) = 2(A-B)(b - a) - c [D₁(a, b)(A-B) + D₁(b, a)(B-A)]                  (`antiSegDeriv c k A B t`).

*Proof.* D1.4 for the curves `a`, `b`, and the product rule for `psi(a, b) = 1 - a - b + 2ab`.

**Lemma A3** (`hasDerivAt_antiSegDeriv`). For `t ∈ [0, 1]`, the function `antiSegDeriv` is
differentiable at `t` with derivative `(A-B)² (c(1-k) S(a, b) - 4)`.

*Proof.* D2.1 twice, for `(a, b)` and for `(b, a)`:

    -4(A-B)² - c(A-B)² [D₁₁(a, b) + D₁₁(b, a) - D₁₂(a, b) - D₁₂(b, a)],

and `D₁₂(b, a) = D₁₂(a, b) = 2(1-k)H` by H2, so the bracket is `-(1-k) S(a, b)`.

**Lemma A4** (`convexOn_antiSeg`). If for every `t ∈ [0, 1]` the overlap condition holds at
`(a(t), b(t))` and `4 ≤ c(1-k) S(a(t), b(t))`, then `g` is convex on `[0, 1]`.

*Proof.* By A2 `g` is differentiable, hence continuous, on `[0, 1]`; by A3 its derivative is
differentiable with nonnegative derivative on `(0, 1)`. A function that is continuous on an
interval and has a nonnegative second derivative in the interior is convex.

**Theorem A5** (`psi_sub_mul_DAB_antidiag`, headline). Under the hypotheses of A4,
`F_c(m, m) ≤ F_c(A, B)`.

*Proof.* `g(1/2) ≤ (g(0) + g(1))/2 = g(1)` by A4 and A1.

The sign of `c` is not used in A5; the statement keeps the hypothesis `0 ≤ c`, under which it is used.

## Dg. The diagonal function

**Lemma Dg1** (`hasDerivAt_psi_sub_mul_DAB_diag`). For `a ∈ (0, 1)` with `a^(1/k) < 1/2`,
`z ↦ F_c(z, z)` has derivative `4a - 2 - 2c D₁(a, a)` at `a`.

*Proof.* D1.4 with both curves the identity, and `psi(z, z) = 1 - 2z + 2z²`.

**Lemma Dg2** (`hasDerivAt_psi_sub_mul_DAB_diag_deriv`, `deriv_deriv_psi_sub_mul_DAB_diag`). With
`x = a^(1/k)`, the derivative of `z ↦ 4z - 2 - 2c D₁(z, z)` at `a ∈ (0, 1)` is

    4 - 4c(1-k) H(x, x) + 2c(1-k) x/(k a²) (2a(1-x)^(-k) - 1),

and if `x < 1/2` this is the second derivative of `z ↦ F_c(z, z)` at `a`.

*Proof.* D2.1 with both curves the identity gives `D₁₁(a, a) + D₁₂(a, a)` for `z ↦ D₁(z, z)`. The
conditions of Dg1 are open in `a`, so Dg1 identifies the first derivative on a neighbourhood.

## Numerical checks of the formulas

At `A = B = 0.8452420635`, `k = 0.0775548138`: `x ≈ 0.114416`, `H ≈ 0.87564`,
`(1-k) S ≈ 5.922`. The closed forms of D1.5, D2.2, A3 and Dg2 agree with central finite
differences of the defining formulas at five test points to relative error below `1e-8`
(floating point; not part of the formal development).
