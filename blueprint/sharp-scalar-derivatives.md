# The sharp constant at equal shares, scalar part: the derivative of the denominator in `k`

Target (five files under `Auctions/Partnership/Scalar/`): the derivative in the exponent `k`, at
fixed atom masses `A`, `B`, of the scalar denominator `DAB A B k` on the overlap region, and
two-sided bounds by truncated sums for the integral that this derivative contains.  These are
the statements a first-order interval evaluation of the denominator in `k` needs; the
derivatives in `A` and `B` are in `sharp-scalar-antidiag.md`, the series for the integral itself
in `sharp-scalar-series.md`.

Notation.  `0 < k < 1`; `A, B ∈ (0, 1)`; `x = A^(1/k)`, `y = B^(1/k)`;

    f(t, k)   = t^(-k) (1 - t)^(-k),                 the integrand of Hint and J,
    f_k(t, k) = -log(t (1 - t)) t^(-k) (1 - t)^(-k),  its derivative in k for 0 < t < 1,
    Hint x y k  = ∫_x^(1-y) f dt,      J(z, k)  = ∫_0^z f dt,
    HintK x y k = ∫_x^(1-y) f_k dt,    JK(z, k) = ∫_0^z f_k dt,
    c_n = k (k + 1) ⋯ (k + n - 1) / n!   (binomCoeff k n),
    h_n = Σ_{i<n} 1 / (k + i)            (harm k n),      a_n = c_n h_n   (harmCoeff k n).

Lean names are relative to the namespace `Auctions.Extremal`.

Result.

    (R1)  d/dk DAB A B k = DABk A B k    for 0 < k < 1, A, B ∈ (0, 1), x + y < 1, where
          DABk A B k = x + y - 1 - (x log A + y log B) / k
                       + 2 A (1 - y)^(1-k) log(1 - y) + 2 B (1 - x)^(1-k) log(1 - x)
                       + 2 A B ((1 - k) HintK x y k - Hint x y k)          (hasDerivAt_DAB_k)
    (R2)  d/dk J(z, k) = JK(z, k)        for 0 < z < 1, k < 1               (hasDerivAt_J_k)
    (R3)  for 0 ≤ z ≤ 1/2, 0 < k < 1 and every N, with
          T_N = Σ_{n<N} c_n z^n / (n + 1 - k) (h_n + 1 / (n + 1 - k) - log z):
          z^(1-k) T_N  ≤  JK(z, k)
              ≤  z^(1-k) ( T_N + 2 z^N / (N + 1 - k) (1/k + N + 1 + 1/(N + 1 - k) - log z) )
                                                                    (JK_lower, JK_upper)
    (R4)  for k < 1:
          HintK x y k = 2 JK(1/2, k) - JK(x, k) - JK(y, k)     (0 ≤ x, y ≤ 1/2),
          HintK x y k = JK(1 - x, k) - JK(y, k)                (1/2 ≤ x ≤ 1, 0 ≤ y, x + y ≤ 1)
                                              (HintK_eq_of_le_half, HintK_eq_of_half_le)

Written source: the formula for `D_k` and the termwise derivative in `k` of the expansion of
`J` in the paper's appendix on the scalar problem.  Two points are arranged differently here.
The series bounds are proved without an infinite series, by pointwise polynomial bounds and
termwise integration, as in `sharp-scalar-series.md`: the Lean files contain the finite sums of
(R3) and the polynomials `P_N` of Section 4 only, not the series they truncate, and no termwise
differentiation of a series in `k`.  The remainder in (R3) comes from an explicit comparison
function (Section 4), chosen as the closed form of `Σ_{n≥N} (1/k + n) t^n` and evaluated at
`t ≤ 1/2`; the proofs use the closed form only.

Status: every statement below is in the Lean files.  The lemmas marked (open) do not have a
Lean proof yet; the others are proved from them.

Files, in dependency order: `Scalar/JKBasic.lean` (Section 1), `Scalar/JDerivK.lean`
(Section 2), `Scalar/DerivK.lean` (Section 3), `Scalar/HarmBounds.lean` (Section 4; uses
`Scalar/BinomBounds.lean` only), `Scalar/JSeriesK.lean` (Section 5; uses Sections 1 and 4).
Sections 2-3 and Sections 4-5 are independent of each other.

## 1. The integrals `HintK`, `JK` and the reflection rules (`Scalar/JKBasic.lean`)

1.1 `logBetaIntegrand_nonneg`, `logBetaIntegrand_eq_add`, `continuousOn_logBetaIntegrand`.
On `[0, 1]`, `f_k ≥ 0` because `0 ≤ t (1 - t) ≤ 1`.  For `0 < t < 1`,
`f_k = t^(-k) (-log t) (1 - t)^(-k) + t^(-k) (-log(1 - t)) (1 - t)^(-k)` by
`log(t (1 - t)) = log t + log(1 - t)`.  `f_k` is continuous on `(0, 1)`.

1.2 `intervalIntegrable_log_mul_rpow_neg` (open).  For `k < 1` and `0 ≤ b ≤ 1`,
`t ↦ log t · t^(-k)` is integrable on `[0, b]`.  Proof: with `δ = (1 - k)/2`, for `0 < t ≤ 1`,
`|log t| t^(-k) ≤ t^(-(k+δ)) / δ` (from `log s ≤ s^δ / δ` at `s = 1/t`), and `k + δ < 1`.

1.3 `intervalIntegrable_logBetaIntegrand_zero_one` (open).  For `k < 1`, `f_k` is integrable on
`[0, 1]`.  Proof: on `[0, 1/2]` use the splitting of 1.1; the first summand is the function of
1.2 times the continuous function `(1 - t)^(-k)`, the second is `t^(-k)` times a continuous
function.  On `[1/2, 1]` reflect: `f_k(1 - t) = f_k(t)`.

1.4 `intervalIntegrable_logBetaIntegrand_of_mem`, `JK_sub_JK`, `JK_nonneg`.  For `k < 1` and
`a, b ∈ [0, 1]`: `f_k` is integrable between `a` and `b`, and `JK(b) - JK(a) = ∫_a^b f_k`.

1.5 `JK_one_sub`, `JK_one`.  `JK(1 - z) = JK(1) - JK(z)` for `z ∈ [0, 1]`, by the substitution
`t ↦ 1 - t`; with `z = 1/2`, `JK(1) = 2 JK(1/2)`.

1.6 `HintK_eq_JK_sub_JK`, `HintK_eq_of_le_half`, `HintK_eq_of_half_le`,
`HintK_eq_of_half_le'` (R4).  `HintK x y k = JK(1 - y) - JK(x)` by 1.4; apply 1.5 to the
arguments above `1/2`.

## 2. `JK` and `HintK` are derivatives in `k` (`Scalar/JDerivK.lean`)

2.1 `hasDerivAt_betaIntegrand_k` (open).  For `0 < t < 1`, `d/dk f(t, k) = f_k(t, k)`:
`d/dk t^(-k) = -log t · t^(-k)`, the same for `1 - t`, and the product rule.

2.2 `logBetaIntegrand_mono_k` (open).  For `0 < t < 1`, `f_k(t, k)` is nondecreasing in `k`:
`t^(-k)` and `(1 - t)^(-k)` are nondecreasing in `k` for bases in `(0, 1]`, and the factor
`-log(t (1 - t))` is nonnegative.

2.3 `hasDerivAt_J_k` (R2, open).  Differentiation under the integral sign on `(0, z]`.  Put
`k₁ = (k + 1)/2 < 1`.  For `κ < k₁` and `0 < t ≤ z`, `|f_k(t, κ)| ≤ f_k(t, k₁)` by 1.1 and 2.2,
and `f_k(·, k₁)` is integrable on `[0, z]` by 1.4.  The pointwise derivative is 2.1.  The
measurability of `f(·, κ)` and of `f_k(·, k)` on `(0, z]` follows from their continuity on
`(0, 1)`; this step is the proved lemma `aestronglyMeasurable_restrict_uIoc_of_continuousOn`.

2.4 `hasDerivAt_Hint_k` (open).  For `x, y ∈ (0, 1)` and `k < 1`,
`d/dk Hint x y k = HintK x y k`: near `k`, `Hint x y κ = J(1 - y, κ) - J(x, κ)`; apply 2.3 twice
and 1.6.

2.5 `hasDerivAt_integral_of_abs_le_mul` (open).  If `u` is continuous at `k`, `u(k) = a`, and
`|g(κ, t)| ≤ C |κ - k|` for `|κ - k| < δ`, `|t - a| < δ`, then `κ ↦ ∫_a^{u(κ)} g(κ, t) dt` has
derivative `0` at `k`.  Proof: for `κ` near `k` the integral is at most
`C |κ - k| |u(κ) - a|` in absolute value, and `|u(κ) - a| → 0`.

2.6 `exists_abs_betaIntegrand_sub_le`.  For `a ∈ (0, 1)` there are `δ > 0` and `C` with
`|f(t, κ) - f(t, k)| ≤ C |κ - k|` for `|κ - k| < δ`, `|t - a| < δ`.  It is proved from two
lemmas, with `δ = min(min(a, 1 - a)/2, 1)`, `K = [a/2, (1 + a)/2]` and `k₁ = k + 1`:

* 2.6a `exists_logBetaIntegrand_le_of_mem_Icc` (open).  For `0 < a ≤ b < 1` and any `k₁` there
  is `C` with `f_k(t, κ) ≤ C` for all `κ ≤ k₁`, `t ∈ [a, b]`: `f_k(t, κ) ≤ f_k(t, k₁)` (2.2),
  and `f_k(·, k₁)` is continuous on the compact interval `[a, b]`.
* 2.6b `abs_betaIntegrand_sub_le` (open).  For `0 < t < 1`: if `f_k(t, κ') ≤ C` for all
  `κ' ≤ k₁`, then `|f(t, κ) - f(t, k)| ≤ C |κ - k|` for `κ, k ≤ k₁`.  Mean value inequality in
  the parameter on `(-∞, k₁]`, with 2.1 and `f_k ≥ 0` (1.1).

2.6c `hasDerivAt_integral_betaIntegrand_sub`.  If `w` is continuous at `k` and
`w(k) = a ∈ (0, 1)`, then `κ ↦ ∫_a^{w(κ)} (f(t, κ) - f(t, k)) dt` has derivative `0` at `k`:
2.5 with the constants of 2.6.

2.7 `Hint_eq_add_of_mem` (open).  For `p, q, a, b ∈ (0, 1)` and `d = f(·, κ) - f(·, k)`:
`Hint p q κ = Hint p q k + (Hint a b κ - Hint a b k) + ∫_{1-b}^{1-q} d - ∫_a^p d`.  Proof:
`∫_p^{1-q} d = ∫_a^{1-b} d + ∫_{1-b}^{1-q} d - ∫_a^p d` by additivity over adjacent intervals;
all integrands are continuous on the intervals involved.

2.8 `eventually_Hint_comp_eq`, `hasDerivAt_Hint_comp_k`.  For `k < 1` and `u`, `v`
differentiable at `k` with
`u(k), v(k) ∈ (0, 1)`:

    d/dκ Hint (u κ) (v κ) κ |_{κ=k}
        = HintK (u k) (v k) k - f(u k, k) u'(k) - f(1 - v k, k) v'(k).

Proof: apply 2.7 with `p = u κ`, `q = v κ`, `a = u k`, `b = v k`, which is allowed for `κ` near
`k` because `u κ`, `v κ` stay in `(0, 1)` (`eventually_Hint_comp_eq`).  The first term has the
derivative `-f(u k, k) u' - f(1 - v k, k) v'` (the fundamental theorem of calculus at the fixed
parameter `k`: `hasDerivAt_Hint_comp` of `Scalar/HintCalculus.lean`); the second has the
derivative `HintK (u k) (v k) k` (2.4); the last two have derivative `0` (2.6c at the points
`1 - v k` and `u k`).

## 3. The derivative of `DAB` in `k` (`Scalar/DerivK.lean`)

On the overlap region `DAB A B k` is the formula (`DAB_eq_of_overlap`, `Scalar/Derivatives.lean`)

    DABov A B k = 1 - k + k (x + y) + A + B - 2 A (1 - y)^(1-k) - 2 B (1 - x)^(1-k)
                  + 2 (1 - k) A B Hint x y k.

3.1 `hasDerivAt_rpow_one_div_k` (open).  For `A > 0`, `k ≠ 0`: `dx/dk = -x log A / k²`
(`x = exp(log A / k)`).

3.2 `hasDerivAt_one_sub_rpow_k` (open).  For `B ∈ (0, 1)`, `k > 0`:
`d/dk (1 - y)^(1-k) = (1 - k) (1 - y)^(-k) (y log B / k²) - (1 - y)^(1-k) log(1 - y)`.  Proof:
the rule for `f^g` with `f = 1 - y(k) > 0`, `f' = y log B / k²` (3.1) and `g = 1 - k`.

3.3 `hasDerivAt_Hint_rpow_k` (open).
`d/dk Hint x y k = HintK x y k + (1 - x)^(-k) (x log A / k²) / A + (1 - y)^(-k) (y log B / k²) / B`.
Proof: 2.8 with `u = x(·)`, `v = y(·)` and 3.1; `x^(-k) = 1/A`, `y^(-k) = 1/B`.

3.4 `hasDerivAt_DABov_half_k` (open).
`d/dk [k x - 2 B (1 - x)^(1-k)] = x - x log A / k
  - 2 B ((1 - k) (1 - x)^(-k) (x log A / k²) - (1 - x)^(1-k) log(1 - x))`, from 3.1 and 3.2.

3.5 `hasDerivAt_mul_Hint_rpow_k` (open).
`d/dk [2 (1 - k) A B Hint x y k] = 2 A B ((1 - k) HintK x y k - Hint x y k)
  + 2 (1 - k) B (1 - x)^(-k) (x log A / k²) + 2 (1 - k) A (1 - y)^(-k) (y log B / k²)`,
from 3.3 and the product rule.

3.6 `hasDerivAt_DABov_k` (open).  `d/dk DABov A B k = DABk A B k` for `A, B ∈ (0, 1)`,
`0 < k < 1`.  Proof: `DABov` is `1 - k + A + B`, plus the expression of 3.4, plus the same with
`A` and `B` exchanged, plus the expression of 3.5.  In the sum of the derivatives the terms
with `(1 - x)^(-k)` cancel (`-2 B (1 - k) (1 - x)^(-k) x log A / k²` from 3.4 against the second
term of 3.5), and so do those with `(1 - y)^(-k)`.

3.7 `eventually_DAB_eq_DABov` (open).  If `x + y < 1` at `k > 0`, then `DAB A B κ = DABov A B κ`
for `κ` near `k`: `κ ↦ A^(1/κ) + B^(1/κ)` is continuous at `k`.

3.8 `hasDerivAt_DAB_k` (R1).  From 3.6 and 3.7.

## 4. Pointwise bounds for `-log(1 - u) (1 - u)^(-k)` (`Scalar/HarmBounds.lean`)

Let `L(u) = -log(1 - u) (1 - u)^(-k)`, the derivative in `k` of `(1 - u)^(-k)`;
`P_N(u) = Σ_{n<N} a_n u^n`; `S_N(u) = Σ_{n<N} c_n u^n`.  Motivation, not formalized: `L` solves
`(1 - u) L' - k L = (1 - u)^(-k)`, `L(0) = 0`, and `P_N` satisfies the same equation up to the
defect in 4.3; the proofs below compare `(1 - u)^k P_N` with `-log(1 - u)` directly.

4.1 `harm_succ_le`, `harm_le`, `harmCoeff_nonneg`, `harmCoeff_le`.  For `k > 0`:
`h_{n+1} ≤ 1/k + n` (the first term is `1/k`, the others are at most `1`), `h_n ≤ 1/k + n`,
`a_n ≥ 0`; for `0 < k ≤ 1` also `a_n ≤ h_n ≤ 1/k + n` because `c_n ≤ 1`.

4.2 `harmCoeff_succ_mul` (open).  `(n + 1) a_{n+1} = (k + n) a_n + c_n`, from
`(n + 1) c_{n+1} = (k + n) c_n` and `h_{n+1} = h_n + 1/(k + n)`.

4.3 `one_sub_mul_sum_harmCoeff_deriv` (open).
`(1 - u) P_N' - k P_N = S_N - N a_N u^(N-1)`.  Induction on `N` with 4.2.

4.4 `hasDerivAt_rpow_mul_sum_harmCoeff` (open).  For `v < 1`:
`d/dv [(1 - v)^k P_N(v)] = (1 - v)^(k-1) (S_N(v) - N a_N v^(N-1))`, from 4.3.

4.5 `sum_harmCoeff_le`.  For `k > 0`, `0 ≤ u < 1`: `P_N(u) ≤ L(u)`.  Proof, in the steps
`le_of_hasDerivAt_nonneg_Ico` (a function with a nonnegative derivative on `[0, 1)` is at least
its value at `0`), `hasDerivAt_harmLower`, `harmLower_deriv_nonneg` (all proved):
`W = -log(1 - v) - (1 - v)^k P_N(v)` has `W(0) = 0` and, by 4.4,
`W' = (1 - v)^(-1) - (1 - v)^(k-1) (S_N(v) - N a_N v^(N-1))
    = (1 - v)^(k-1) ((1 - v)^(-k) - S_N(v) + N a_N v^(N-1)) ≥ 0`, since `S_N ≤ (1 - v)^(-k)`
(`sum_range_binomCoeff_le`) and `(1 - v)^(k-1) (1 - v)^(-k) = (1 - v)^(-1)`
(`rpow_sub_one_mul_rpow_neg`).  So `W(u) ≥ 0`; divide by `(1 - u)^k`.

4.6 `hasDerivAt_rpow_mul_harmRemainder`.  With the remainder
`R_N(v) = v^N ((1/k + N)/(1 - v) + v/(1 - v)²)`, for `v < 1`:

    d/dv [(1 - v)^k R_N(v)] = (1 - v)^(k-1) B_N(v),
    B_N(v) = (1/k + N) N v^(N-1) + ((1/k + N)(1 - k) + N + 1) v^N / (1 - v)
             + (2 - k) v^(N+1) / (1 - v)².

It is proved from three lemmas:

* 4.6a `rpow_mul_harmRemainder_eq` (open).  For `v < 1`:
  `(1 - v)^k R_N(v) = (1/k + N) v^N (1 - v)^(k-1) + v^(N+1) (1 - v)^(k-2)`.
* 4.6b `hasDerivAt_harmRemainder_expanded` (open).  For `v < 1` the right side of 4.6a has the
  derivative
  `(1/k + N) (N v^(N-1) (1 - v)^(k-1) + (1 - k) v^N (1 - v)^(k-2))
    + (N + 1) v^N (1 - v)^(k-2) + (2 - k) v^(N+1) (1 - v)^(k-3)`
  (product and chain rules).
* 4.6c `harmRemainder_deriv_eq` (open).  For `v < 1` the expression of 4.6b equals
  `(1 - v)^(k-1) B_N(v)`.

4.7 `harmRemainder_bracket_ge` (open).  For `0 < k ≤ 1`, `0 ≤ v < 1`:
`N a_N v^(N-1) + c_N v^N / (1 - v) ≤ B_N(v)`.  Termwise: `a_N ≤ 1/k + N` (4.1);
`c_N ≤ 1 ≤ (1/k + N)(1 - k) + N + 1`; the last term of `B_N` is nonnegative.

4.8 `le_sum_harmCoeff_add`.  For `0 < k ≤ 1`, `0 ≤ u < 1`: `L(u) ≤ P_N(u) + R_N(u)`.
Proof, in the steps `hasDerivAt_harmUpper`, `harmUpper_deriv_nonneg` and
`neg_log_mul_rpow_neg_le_of_nonneg` (all proved, with `le_of_hasDerivAt_nonneg_Ico` of 4.5):
`W = (1 - v)^k (P_N + R_N) + log(1 - v)` has `W(0) = R_N(0) ≥ 0` and, by 4.4 and 4.6,
`W' = (1 - v)^(k-1) (S_N(v) - N a_N v^(N-1) + B_N(v)) - (1 - v)^(-1)`; by 4.7,
`W' ≥ (1 - v)^(k-1) (S_N(v) + c_N v^N/(1 - v) - (1 - v)^(-k)) ≥ 0`
(`rpow_neg_le_sum_add`).  So `W(u) ≥ 0`; divide by `(1 - u)^k`.

4.9 `le_sum_harmCoeff_add_two_mul` (open).  For `u ≤ 1/2`:
`R_N(u) ≤ 2 (1/k + N + 1) u^N`, because `1/(1 - u) ≤ 2` and `u/(1 - u)² ≤ 2`.

## 5. Series bounds for `JK` (`Scalar/JSeriesK.lean`)

Comparison integrands: `logCompare k a b α β N t =
t^(-k) (-log t) (Σ_{n<N} a_n t^n + α t^N) + t^(-k) (Σ_{n<N} b_n t^n + β t^N)`.

5.1 `intervalIntegrable_rpow_neg_mul_neg_log_mul`.  For `k < 1`, `0 ≤ z ≤ 1` and `g` continuous
on `[0, z]`, `t^(-k) (-log t) g(t)` is integrable on `[0, z]`, by 1.2.

5.2 `integral_rpow_neg_mul_neg_log_mul_pow`.  For `k < 1`, `0 ≤ z ≤ 1`:
`∫_0^z t^(-k) (-log t) t^n dt = z^(1-k) z^n / (n + 1 - k) (1/(n + 1 - k) - log z)`.  Proof: with
`p = n + 1 - k > 0` and `G(t) = t^p / p (1/p - log t)`, by the fundamental theorem of calculus
from two lemmas and the integrability of the integrand (5.1):

* 5.2a `hasDerivAt_logPowAntideriv` (open).  For `p > 0`, `t > 0`: `G'(t) = -log t · t^(p-1)`.
* 5.2b `continuousOn_logPowAntideriv` (open).  For `p > 0`, `G` is continuous on `[0, ∞)`, with
  `G(0) = 0` (`t^p log t → 0` as `t → 0+`).

5.3 `integral_rpow_neg_mul_neg_log_mul_sum` (open).  The same for a finite sum
`Σ_{n<N} a_n t^n`, by linearity.

5.4 `intervalIntegrable_logCompare`, `integral_logCompare` (open).  `logCompare` is integrable on
`[0, z]`, and

    ∫_0^z logCompare = z^(1-k) ( Σ_{n<N} z^n / (n + 1 - k) (a_n (1/(n + 1 - k) - log z) + b_n)
                               + z^N / (N + 1 - k) (α (1/(N + 1 - k) - log z) + β) ),

from 5.2, 5.3 and the termwise integration of `sharp-scalar-series.md`.

5.5 `logCompare_le_logBetaIntegrand` (open).  For `k > 0`, `0 < t < 1`:
`logCompare k c a 0 0 N t ≤ f_k(t, k)`, by 1.1, `S_N ≤ (1 - t)^(-k)`, `-log t ≥ 0` and 4.5.

5.6 `logBetaIntegrand_le_logCompare` (open).  For `0 < k < 1`, `0 < t ≤ 1/2`:
`f_k(t, k) ≤ logCompare k c a 2 (2 (1/k + N + 1)) N t`, by 1.1,
`(1 - t)^(-k) ≤ S_N + 2 t^N` (`rpow_neg_le_sum_add_two_mul`) and 4.9.

5.7 `JK_lower`, `JK_upper` (R3).  Integrate 5.5 and 5.6 over `(0, z)` (1.4, 5.4) and evaluate
with 5.4: `z^n/(n + 1 - k) (c_n (1/(n + 1 - k) - log z) + c_n h_n)` is the `n`-th term of `T_N`,
and `z^N/(N + 1 - k) (2 (1/(N + 1 - k) - log z) + 2 (1/k + N + 1))` is the remainder.
