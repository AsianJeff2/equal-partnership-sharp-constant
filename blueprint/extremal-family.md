# Blueprint: an upper bound on the worst-case ratio from an explicit family

Setting.  As in `blueprint/partnership-laws.md`: two partners own the shares `q` and `1 - q` of
one asset, partner `0`'s value has the law `L₀ : ValueLaw` and partner `1`'s the law `L₁`,
independently; `FB(q)` and `SB(q)` are the first-best and second-best gains
(`LawTwoPartner.firstBest`, `LawTwoPartner.secondBest`, constraints at every value of each law's
interval), and `rho q` is the infimum of `SB(q) / FB(q)` over all pairs of laws with `FB(q) > 0`
(`LawTwoPartner.rho`).

The family.  For `0 < x < 1` and `0 < k`, partner `0` (the "buyer") has the law on `[x, 1]` with
density `f(t) = k x^k t^(-k-1)` on `(x, 1)` and an atom of mass `A = x^k` at `1`, so that
`P(v₀ > t) = (x/t)^k` for `x ≤ t < 1`.  Partner `1` (the "seller") has the law of `1 - v₀`, on
`[0, 1 - x]`.  The written source is the section "Upper bounds: an explicit family" of the paper
(`paper/sections/partnership-upper.tex`: the rent inequality, the family, part (a) of the
theorem on the family, and the corollary at equal shares).  The statement of the paper that the
bound is attained when its parameter `alpha` is at most `1` is not formalized.

Result.  For `q ∈ [0, 1]`, `0 < x < 1/2`, `0 < k < 1`:

    rho q ≤ UB(q, x, k) / FB(q, x, k),      rho (1 - q) ≤ UB(q, x, k) / FB(q, x, k),
    UB = (A² - q (2A - 1)) / (1 - k),       FB = (1 - q) μ + J,
    μ = 2 (A - k x)/(1 - k) - 1,
    J = 1 - 2x - 2A [(1-x)^(1-k) - x^(1-k)]/(1 - k) + A² ∫_x^(1-x) τ^(-k) (1-τ)^(-k) dτ,

and, at `x₀ = (11/13)^13`, `k₀ = 1/13` (so `A = 11/13`), `rho (1/2) ≤ 0.968582`.

Notation.  Lean names are relative to the namespace `Auctions`; `Ex.` stands for `Extremal.`,
`LTP.` for `LawTwoPartner.`.  `y` is partner `0`'s final share, `Q₀(s) = E[y(s, v₁)] - q` and
`Q₁(s) = q - E[y(v₀, s)]` are the interim slopes (`Environment.interimSlope`),
`w₀(v) = v 1{v < 1}` (`Ex.buyerWeight`), `w₁(v) = (1 - v) 1{v > 0}` (`Ex.sellerWeight`).

Files: `Auctions/Partnership/Extremal/Closed.lean` (the real functions), `Law.lean`, `Cdf.lean`,
`Moments.lean` (the laws), `Auctions/Partnership/Law/Rent.lean` (the rent inequality, for all
laws), `Extremal/Dual.lean` (the bound on the second best), `FirstBest.lean`, `Main.lean`,
`Series.lean` and `Numeric.lean` (the numerical bound).

## 1. The closed forms (`Extremal/Closed.lean`)

**Definitions.**  `Ex.buyerMean x k = (A - k x)/(1 - k)`, `Ex.meanGap = 2 buyerMean - 1` (`μ`),
`Ex.betaInt x k = ∫_x^(1-x) τ^(-k) (1-τ)^(-k) dτ`, `Ex.revGains` (`J`), `Ex.FB`, `Ex.UB`.

**Lemma 1.1** (`Ex.UB_eq`).  For `k ≠ 1`, `UB = (A² + k q (1 - 2x))/(1 - k) - q μ`.
Proof: substitute `μ = (2A - 2kx - 1 + k)/(1 - k)`; the terms in `x` cancel and
`k q - q (2A - 1 + k) = -q (2A - 1)`.  (This is the form in which the paper states the bound.)

## 2. The laws (`Extremal/Law.lean`, `Cdf.lean`, `Moments.lean`)

**Definitions.**  `Ex.density x k t = k x^k t^(-k-1)`;
`Ex.buyerMeasure x k = (Lebesgue on (x,1)) with density + x^k δ_1`;
`Ex.sellerMeasure x k` its image under `v ↦ 1 - v`; `Ex.buyerLaw`, `Ex.sellerLaw` the two
`ValueLaw`s on `[x, 1]` and `[0, 1 - x]`.

**Lemma 2.1** (`Ex.integral_density`, `Ex.integral_density_Ioo`).  For `x ≤ a ≤ b`,
`∫_a^b f = (x/a)^k - (x/b)^k`; in particular `∫_x^1 f = 1 - x^k`.
Proof: `∫ t^(-k-1) dt = -t^(-k)/k`, and `x^k a^(-k) = (x/a)^k`.

**Lemma 2.2** (`Ex.isProbabilityMeasure_buyerMeasure`, `Ex.buyerMeasure_Icc`,
`Ex.sellerMeasure_Icc`).  Both measures are probability measures, carried by `[x, 1]` and
`[0, 1 - x]`.  Proof: total mass `(1 - x^k) + x^k` by 2.1; the density part lives on `(x, 1)`
and the atom at `1`; the image under `v ↦ 1 - v` of `[x, 1]` is `[0, 1 - x]`.

**Lemma 2.3** (`Ex.integral_buyerMeasure`, `Ex.integral_sellerMeasure`,
`Ex.integral_sellerMeasure_eq`).  For integrable `g`,
`∫ g dP₀ = ∫_(x,1) g f + x^k g(1)`; `∫ g dP₁ = ∫ g(1 - v) dP₀(v)` for every `g`; hence
`∫ g dP₁ = ∫_(0,1-x) g(t) f(1 - t) dt + x^k g(0)`.
Proof: linearity in the measure, the density formula, the Dirac mass; change of variables for
an image measure; the substitution `t = 1 - v` on the line.

**Lemma 2.4** (`Ex.buyerMeasure_real_eq`, `Ex.buyerMeasure_real_Ici`, `Ex.buyerMeasure_real_Ioi`,
`Ex.buyerLaw_cdf`, `Ex.sellerMeasure_real_Iio`, `Ex.sellerLaw_cdf`).
`P(v₀ ≥ s) = (x/s)^k` for `s ∈ [x, 1]`; `P(v₀ > s) = (x/s)^k` and `P(v₀ ≤ s) = 1 - (x/s)^k` for
`s ∈ [x, 1)`; `P(v₁ < s) = (x/(1-s))^k` for `s ∈ (0, 1 - x]`; `P(v₁ ≤ t) = (x/(1-t))^k` for
`t ∈ [0, 1 - x]`.
Proof: by 2.3 with indicators, the mass of a set `S` is `∫_((x,1) ∩ S) f + x^k 1{1 ∈ S}`; for
`S = [s, ∞)` or `(s, ∞)` this is `(x/s)^k - x^k + x^k` by 2.1.  The statements for partner `1`
follow by reflection: `{v₁ < s} = {v₀ > 1 - s}` and `{v₁ ≤ t} = {v₀ ≥ 1 - t}`.

**Lemma 2.5** (`Ex.integral_mul_density`, `Ex.mean_buyerLaw`, `Ex.mean_sellerLaw`,
`Ex.integral_buyerWeight`, `Ex.integral_sellerWeight`, `Ex.integral_buyerAtom`,
`Ex.integral_sellerAtom`).  For `k < 1`: `∫_x^1 t f(t) dt = k (A - x)/(1 - k)`;
`E[v₀] = (A - kx)/(1 - k)`, `E[v₁] = 1 - E[v₀]`; `E[w₀(v₀)] = E[w₁(v₁)] = k (A - x)/(1 - k)`;
`P(v₀ = 1) = P(v₁ = 0) = A`.
Proof: `t f(t) = k x^k t^(-k)` and `∫_x^1 t^(-k) = (1 - x^(1-k))/(1 - k)`, with
`x^k x^(1-k) = x`; then 2.3 (the atom adds `A` to the mean and nothing to `E[w₀]`); reflection.

## 3. The rent inequality (`Law/Rent.lean`, all pairs of laws)

**Lemma 3.1** (`LTP.gains_eq_integral_mul`, `LTP.gains_eq_integral_truthfulUtility`).
`gains = E[(y - q)(v₀ - v₁)]`, and under ex post budget balance
`gains = E[U₀(v₀)] + E[U₁(v₁)]`, the sum of the expected truthful interim utilities.
Proof: partner `0`'s value of the final share is `(y - q) v₀` and partner `1`'s `(q - y) v₁`;
each expected utility is expected value minus expected payment
(`Mechanism.integral_truthfulUtility`), and the expected payments sum to `0`.

**Lemma 3.2** (`LTP.rent_inequality`).  For a Bayesian incentive compatible, interim
individually rational, ex post budget balanced mechanism,
`∫_(lo₀)^(hi₀) Q₀(s) P(v₀ ≥ s) ds - ∫_(lo₁)^(hi₁) Q₁(s) P(v₁ < s) ds ≤ gains`.
Proof: the payoff formula holds at every type of each interval, so
`E[U₀] = U₀(lo₀) + ∫ Q₀(s) P(v₀ ≥ s) ds` and `E[U₁] = U₁(hi₁) - ∫ Q₁(s) P(v₁ < s) ds`
(`Mechanism.IsBIC.integral_truthfulUtility_eq_lo`, `_eq_hi`).  The two anchor utilities are
nonnegative by individual rationality; add and use 3.1.  (Only the participation constraints
of the lowest type of partner `0` and of the highest type of partner `1` are used.)

**Lemma 3.3** (`LTP.integral_prior_mul_slope_zero`, `LTP.integral_prior_mul_slope_one`).  For a
measurable weight `g` bounded on the interval of the law,
`E[g(v₀) (y - q)] = ∫ g(s) Q₀(s) dP₀(s)` and `E[g(v₁) (y - q)] = -∫ g(s) Q₁(s) dP₁(s)`.
Proof: condition on the own value (the tower property `integral_interim`); `g` of the own
value is constant given that value.

## 4. Weak duality on the family (`Extremal/Dual.lean`)

**Lemma 4.1** (`Ex.integral_slope_tail_zero`, `Ex.integral_slope_tail_one`).
`∫_x^1 Q₀(s) (x/s)^k ds = (1/k) E[w₀(v₀)(y - q)]` and
`-∫_0^(1-x) Q₁(s) (x/(1-s))^k ds = (1/k) E[w₁(v₁)(y - q)]`.
Proof: the tails are proportional to the density, `(x/s)^k = (s/k) f(s)` on `(x, 1)` and
`(x/(1-s))^k = ((1-s)/k) f(1-s)` on `(0, 1-x)`.  By 3.3 and 2.3,
`E[w₀(v₀)(y - q)] = ∫_(x,1) s Q₀(s) f(s) ds + A w₀(1) Q₀(1)` and `w₀(1) = 0`; likewise for
partner `1` with `w₁(0) = 0`.

**Lemma 4.2** (`Ex.integral_weight_le`).  `E[(w₀(v₀) + w₁(v₁))(y - q)] ≤ k · gains`.
Proof: 3.2 with the tails of 2.4 (`P(v₀ ≥ s) = (x/s)^k` on `[x, 1]`, `P(v₁ < s) = (x/(1-s))^k`
on `(0, 1-x]`), then 4.1, and multiply by `k`.

**Lemma 4.3** (`Ex.pointwise_le`).  For `a ≤ 1`, `b ≥ 0`, `0 ≤ y ≤ 1`:
`(y - q) β(a, b) ≤ 1{a=1} 1{b=0} - q (1{a=1} + 1{b=0} - 1)`, where
`β(a, b) = (a - b) - w₀(a) - w₁(b)`.
Proof: four cases.  `β = 1` if `a = 1, b = 0`; `β = 0` if exactly one holds; `β = -1`
otherwise.  So `β = 1{a=1} + 1{b=0} - 1` and `y β ≤ 1{a=1} 1{b=0}` because `0 ≤ y ≤ 1`.

**Lemma 4.4** (`Ex.integral_atoms`).
`E[1{v₀=1} 1{v₁=0} - q (1{v₀=1} + 1{v₁=0} - 1)] = A² - q (2A - 1)`.
Proof: independence and 2.5.

**Theorem 4.5** (`Ex.one_sub_mul_gains_le`, `Ex.gains_le_UB`, `Ex.secondBest_le_UB`).  For
every feasible mechanism `(1 - k) gains ≤ E[(y - q) β(v₀, v₁)]`; for `k < 1` it has
`gains ≤ UB`; hence `SB(q) ≤ UB` for `q ∈ [0, 1]`.
Proof: by 3.1 and 4.2, `(1 - k) gains = E[(y - q)(v₀ - v₁)] - k gains ≤ E[(y - q) β(v₀, v₁)]`
(the multiplier of the rent inequality is `1/(1 - k)`); this is `Ex.one_sub_mul_gains_le`.  By
4.3 on the type box and 4.4, the right side is at most `A² - q (2A - 1)`.  Divide by
`1 - k > 0` and take the supremum.
Integrability (proved): `Ex.integrable_mul_alloc_sub` (a measurable function bounded on the type
box, times `y - r`; all laws), `Ex.integrable_atoms`, with `Ex.measurable_buyerWeight`,
`Ex.measurable_sellerWeight`, `Ex.measurable_buyerAtom`, `Ex.measurable_sellerAtom` and the
bounds `Ex.abs_buyerWeight_le_one`, … of `Moments.lean`.

## 5. The first best (`Extremal/FirstBest.lean`)

**Lemma 5.1** (`LTP.integral_max_prior`, `LTP.firstBest_one_eq_integral_cdf`, all laws).  If
`a ≤ lo₀` and `hi₀, hi₁ ≤ b`, then `E[max(v₀, v₁)] = b - ∫_a^b F₀ F₁` and
`FB(1) = E[(v₁ - v₀)⁺] = ∫_a^b F₀ (1 - F₁)`.
Proof: the layer-cake formula `E[X] = b - ∫_a^b P(X ≤ u) du` for `a ≤ X ≤ b`
(`integral_eq_sub_intervalIntegral_measureReal`), with `P(max ≤ u) = F₀(u) F₁(u)` by
independence (`LTP.prior_real_max_le`, a separate statement), and the same formula for `E[v₀]`;
`(v₁ - v₀)⁺ = max(v₀, v₁) - v₀`.

**Lemma 5.2** (`LTP.firstBest_zero_eq`, all laws).  `FB(0) = E[v₀] - E[v₁] + FB(1)`.
Proof: `(a - b)⁺ = (a - b) + (b - a)⁺`.

**Lemma 5.3** (`Ex.firstBest_one_family`).  For `x < 1/2`,
`FB(1) = ∫_x^(1-x) (1 - (x/τ)^k)(1 - (x/(1-τ))^k) dτ`.
Proof: 5.1 with `a = x`, `b = 1`; on `[1 - x, 1]`, `F₁ = 1`; on `[x, 1 - x]` use 2.4.

**Lemma 5.4** (`Ex.integral_revGains`, `Ex.revGains_pos`).  For `0 < x < 1/2`, `0 < k < 1` the
integral of 5.3 equals `J` (`revGains`), and it is positive.
Proof: expand the product (`Ex.revIntegrand_eq`, proved); `∫_x^(1-x) τ^(-k) = ∫_x^(1-x) (1-τ)^(-k)
= [(1-x)^(1-k) - x^(1-k)]/(1 - k)` (`Ex.integral_rpow_neg`, `Ex.integral_one_sub_rpow_neg`,
proved); the cross term is `A² betaInt`.  The integrand is continuous and positive on
`(x, 1 - x)`; the continuity of the pieces on `[x, 1 - x]` is `Ex.continuousOn_rpow_neg`,
`Ex.continuousOn_one_sub_rpow_neg`, `Ex.continuousOn_betaIntegrand` (`Closed.lean`, proved).

**Lemma 5.5** (`Ex.sq_le_firstBest_zero`).  `FB(0) ≥ A²`.
Proof: `(v₀ - v₁)⁺ ≥ 1{v₀ = 1} 1{v₁ = 0}`, and the event has probability `A²` (2.5).

**Theorem 5.6** (`Ex.firstBest_family`, `Ex.FB_pos`).  For `0 < x < 1/2`, `0 < k < 1`:
`FB(q) = (1 - q) μ + J` for every `q`, and it is positive for `q ∈ [0, 1]`.
Proof: `FB(q) = q FB(1) + (1 - q) FB(0)` (`LTP.firstBest_eq`), 5.2, 2.5, 5.3, 5.4.  Positivity:
`FB(q) = q J + (1 - q) FB(0)` with `J > 0` (5.4) and `FB(0) ≥ A² > 0` (5.5).

## 6. The bound on the worst-case ratio (`Extremal/Main.lean`)

**Theorem 6.1** (`Ex.rho_le_UB_div_FB`, `Ex.rho_one_sub_le_UB_div_FB`).  For `q ∈ [0, 1]`,
`0 < x < 1/2`, `0 < k < 1`: `rho q ≤ UB/FB` and `rho (1 - q) ≤ UB/FB`.
Proof: `rho q ≤ SB(q)/FB(q)` for the family (`LTP.rho_le_ratio`, as `FB > 0`), `SB ≤ UB` (4.5)
and `FB(q) = FB` (5.6); `rho (1 - q) = rho q` (`LTP.rho_one_sub`).

**Definition and Corollary 6.2** (`Ex.params`, `Ex.B`, `Ex.rho_le_B`, `Ex.rho_le_B_one_sub`).
`Ex.B q` is the infimum of `UB/FB` over all `0 < x < 1/2`, `0 < k < 1`, and for `q ∈ [0, 1]`:
`rho q ≤ Ex.B q` and `rho q ≤ Ex.B (1 - q)`.
Proof: 6.1 at each parameter point; the set of parameters is not empty; `rho (1 - q) = rho q`.
`Ex.B` is not the function `B` of the paper: the paper takes the infimum over the parameters
admissible for `q` (those with `alpha ≤ 1`) only.  The infimum here is over a larger set, so
`Ex.B q` is at most the paper's `B(q)`, and the two statements give the paper's
`rho r ≤ B(min(r, 1 - r))`.

## 7. The numerical bound (`Extremal/Series.lean`, `Extremal/Numeric.lean`)

At `k = 1/13`, `x = (11/13)^13` the quantities `A = 11/13`, `x^(1-k) = (11/13)^12`, `μ` and
`UB(1/2) = 125/312` are rational.  `FB` also contains `(1 - x)^(12/13)` and `betaInt`, which
are bounded by rational numbers.

**Lemma 7.1** (`Ex.binomCoeff`, `Ex.one_sub_mul_sum_deriv`, `Ex.hasDerivAt_rpow_mul_sum`,
`Ex.rpow_mul_sum_le_one`, `Ex.sum_binomCoeff_le`).  With
`c_j = ∏_(i<j) (k + i)/(i + 1)` and `S_N(u) = ∑_(j≤N) c_j u^j`:
`(1 - u) S_N'(u) - k S_N(u) = -(N + k) c_N u^N`, and `S_N(u) ≤ (1 - u)^(-k)` for `k ≥ 0`,
`0 ≤ u < 1`.
Proof: the identity by induction on `N`, using `(j + 1) c_(j+1) = (k + j) c_j`.  Then
`F(u) = (1 - u)^k S_N(u)` has derivative
`(1 - u)^(k-1) [(1 - u) S_N' - k S_N] = -(1 - u)^(k-1) (N + k) c_N u^N ≤ 0` on `[0, 1)`
(`Ex.hasDerivAt_rpow_mul_sum`, for `u < 1`), so `F(u) ≤ F(0) = 1` (`Ex.rpow_mul_sum_le_one`);
divide by `(1 - u)^k`.

**Lemma 7.2** (`Ex.sum_le_betaIntegrand`, `Ex.integral_one_sub_two_mul_pow`, `Ex.betaInt_ge`,
`Ex.sum_binomCoeff_odd_mono`).  For `0 < x < 1/2`, `k ≥ 0`:
`4^k ∑_(j≤N) c_j (1 - 2x)^(2j+1)/(2j + 1) ≤ betaInt x k`, and the sum on the left is
nondecreasing in `1 - 2x ≥ 0`.
Proof: `τ (1 - τ) = (1 - (1 - 2τ)²)/4`, so `τ^(-k) (1-τ)^(-k) = 4^k (1 - u)^(-k)` with
`u = (1 - 2τ)² ∈ [0, 1)`; apply 7.1 and integrate:
`∫_x^(1-x) (1 - 2τ)^(2j) dτ = (1 - 2x)^(2j+1)/(2j + 1)` (`Ex.integral_one_sub_two_mul_pow`,
proved).  Monotonicity (proved): `c_j ≥ 0` and the powers are odd.

**Lemma 7.3** (`Ex.x₀_rpow_k₀`, `Ex.x₀_rpow_one_sub`, `Ex.one_sub_x₀_rpow_le`,
`Ex.le_four_rpow_k₀`, `Ex.UB_half`, `Ex.le_one_sub_two_mul_x₀`, `Ex.series_ge`,
`Ex.betaInt_x₀_ge`, `Ex.FB_half_ge`).
`x₀^(k₀) = 11/13`; `x₀^(1-k₀) = (11/13)^12`; `(1 - x₀)^(12/13) ≤ 0.89430329`;
`1.11253147 ≤ 4^(1/13)`; `UB(1/2, x₀, k₀) = 125/312`; `1 - 2x₀ ≥ 0.7720333`;
`betaInt x₀ k₀ ≥ 0.8757657`; `FB(1/2, x₀, k₀) ≥ 0.41363675`.
Proof: the two root bounds are comparisons of thirteenth powers of rational numbers
(`0.89430329^13 ≥ (1 - x₀)^12`, `1.11253147^13 ≤ 4`).  The bound on `betaInt` is 7.2 with
`N = 16` (seventeen terms; sixteen terms also suffice, fifteen do not), in three steps: replace
`1 - 2x₀` by its lower bound `0.7720333` (monotonicity, 7.2), replace `4^(1/13)` by
`1.11253147`, and check the rational inequality `Ex.series_ge`: the truncated sum at `0.7720333`
times `1.11253147` is `0.87576577…`.  The series is not evaluated at `1 - 2x₀` itself, whose
powers have very large denominators.  (`Ex.le_one_sub_two_mul_x₀`, `Ex.series_ge` and
`Ex.betaInt_x₀_ge` are proved from 7.2.)  In `FB`, `(1 - x₀)^(12/13)` has a negative
coefficient and `betaInt` a positive one, so the two bounds give `FB ≥ 0.41363675…`.  All of
these were checked in exact rational arithmetic before being stated.

**Theorem 7.4** (`Ex.rho_half_le`).  `rho (1/2) ≤ 0.968582`.
Proof: 6.1 at `(1/2, x₀, k₀)` and 7.3: `(125/312)/0.41363675 = 0.96858179… ≤ 0.968582`.
(The value of `UB/FB` at this point is `0.96858144…`; the minimum over the parameters reported
in the paper is `0.9685796698`.)

## Dependencies between the files

    Closed ── Law ──┬── Cdf ─────┬── Dual (needs Law/Rent) ──┐
                    └── Moments ─┴── FirstBest ──────────────┴── Main ──┐
    Closed ── Series ───────────────────────────────────────────────────┴── Numeric

`Law`, `Cdf`, `Moments`, `Law/Rent`, `Dual`, `FirstBest`, `Series` and `Numeric` can be proved
independently of each other: each uses the statements, not the proofs, of the files before it.
