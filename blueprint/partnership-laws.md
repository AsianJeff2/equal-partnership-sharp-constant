# Blueprint: two-person partnerships with arbitrary value laws, and the worst-case ratio

Setting.  Two partners own the shares `r` and `1 - r` of one asset.  Partner `0`'s value has the
law of `L₀ : ValueLaw`, partner `1`'s the law of `L₁`, independently.  A `ValueLaw` is an
arbitrary probability law on a compact interval `[lo, hi]`: atoms and gaps in the support are
allowed.  A dissolution mechanism chooses partner `0`'s final share `x ∈ [0, 1]` and payments.
`FB(r)` is the first-best gains and `SB(r)` the supremum of the gains of Bayesian incentive
compatible, interim individually rational, ex post budget balanced mechanisms
(`LawTwoPartner.firstBest r L₀ L₁`, `LawTwoPartner.secondBest r L₀ L₁`).

This part carries the results of `blueprint/partnership-ratio.md`, proved there for laws with a
continuous positive density (`ValueDistribution`), to all value laws, and defines the worst-case
ratio `rho r`.  The written source is Part I of the paper (the sections "Dissolving a
partnership" and "Lower bounds on the ratio"), which is stated for bounded distributions with
atoms.

Notation.  Lean names are relative to the namespace `Auctions`; `LTP.` stands for
`LawTwoPartner.`, `TP.` for `TwoPartner.`, `VL.` for `ValueLaw.`.  `F₀ = L₀.cdf`, `F₁ = L₁.cdf`,
and `F(m-) = P(v < m)` is `VL.cdfLeft`.  `G₁ = FB(1) = E[(v₁ - v₀)⁺]` (partner `0` owns
everything and sells) and `G₀ = FB(0) = E[(v₀ - v₁)⁺]`, so `FB(r) = r G₁ + (1 - r) G₀`.
`g_r(a, b) = max a b - (r a + (1 - r) b) = r (b - a)⁺ + (1 - r) (a - b)⁺` is the first-best gain
at the values `a` of partner `0` and `b` of partner `1` (`TP.netGain`, a function of real
numbers that is reused unchanged).  Partner `0` of this blueprint is partner 1 of the paper.

**Status.**  Skeleton: every definition is complete and every statement is stated; the leaves
marked *(open)* are stated with their proofs left open, and everything else is proved from them.
Headline statements are marked **H**.

Results of this part:

1. The environment and the benchmarks for two laws; the set of feasible gains is nonempty and
   bounded above for `r ∈ [0, 1]`; `0 ≤ SB(r) ≤ FB(r)`; for laws with densities the definitions
   are those of `TP` (**H**).
2. The mixing lemma; **H** `SB` is concave in `r` on `[0, 1]`; **H** `FB` is affine in `r`;
   **H** exchanging the partners does not change `SB` and `FB`.
3. Common quantiles with atoms: for `m` the least point with `F₀(m) + F₁(m) ≥ 1`, the interval
   of shares between `max(F₁(m-), 1 - F₀(m))` and `min(F₁(m), 1 - F₀(m-))` is nonempty, and
   **H** `SB(r) = FB(r)` at each of its shares.
4. Posted prices, in both directions, are feasible at every share; the posted-price lemma at a
   common quantile.
5. **H** For every `r ∈ [0, 1]`, with `R = max(r, 1 - r)`:
   `2 √(1 - R) / (1 + √(1 - R)) · FB(r) ≤ SB(r)`, for all pairs of laws.
6. The worst-case ratio `rho r = inf { SB(r) / FB(r) : FB(r) > 0 }` over pairs of laws.
   **H** `lowerRatio(max(r, 1 - r)) ≤ rho r` for `r ∈ [0, 1]`; **H** `2 √2 - 2 ≤ rho (1/2)`;
   **H** `rho r ≤ 1`; **H** `rho (1 - r) = rho r`; **H** `rho` is quasi-concave on `[0, 1]`.

Conventions that differ from the paper are listed under "Deviations" at the end.

## 0. The distribution function at an atom (`Auctions/Probability/CdfLeft.lean`)

**0.1 Definition** `VL.cdfLeft u = law (Iio u) = P(v < u)`.  `VL.cdfLeft_le_cdf`,
`VL.cdf_le_cdfLeft` (for `s < u`, `F(s) ≤ F(u-)`), `VL.cdfLeft_eq_cdf` (no atoms).  Proved
(monotonicity of the measure; a point has measure zero without atoms).

**0.2** `VL.integral_ite_le`, `VL.integral_ite_lt`, `VL.integral_ite_ge` *(open)*.
`E[1{v ≤ m}] = F(m)`, `E[1{v < m}] = F(m-)`, `E[1{m ≤ v}] = 1 - F(m-)`.
Proof.  The integral of the indicator of a measurable set is its measure; the third indicator is
one minus the second.  The three indicators are integrable (`VL.integrable_ite_le`, …, proved).

**0.3** `VL.continuousWithinAt_cdf_Ici`.  `F` is right continuous.  Proved: `F` is mathlib's
`ProbabilityTheory.cdf`, a Stieltjes function.

**0.4** `VL.tendsto_cdf_nhdsLT` *(open)*.  `F(t) → F(u-)` as `t ↑ u`.
Proof.  A monotone function has a left limit; for the Stieltjes function of the law the jump at
`u` is the mass of `{u}`, and `P(v ≤ u) = P(v < u) + P(v = u)`.  (Or continuity of the measure
from below along `Iic (u - 1/(n+1))`.)

## 1. Environment and benchmarks (`Auctions/Partnership/Law/Basic.lean`)

**1.1 Definitions** `LTP.env r L₀ L₁`, `LTP.prior L₀ L₁`, `LTP.gains`, `LTP.firstBest`,
`LTP.feasibleGains`, `LTP.secondBest`, `LTP.noTrade`.  The environment has the laws `L₀`, `L₁`,
the type sets `[Lᵢ.lo, Lᵢ.hi]`, and values `(x - r) t` and `(r - x) t`, as `TP.env`.  The prior
and the type sets do not depend on `r` (by definition).

**1.2** `LTP.integrable_firstBest` *(open)*.  The first-best integrand is integrable.
Proof.  It is measurable and bounded on the type box, which has prior probability one.

**1.3** `LTP.firstBest_one`, `LTP.firstBest_zero`, `LTP.firstBest_eq` *(open)*.
`FB(1) = E[(v₁ - v₀)⁺]`, `FB(0) = E[(v₀ - v₁)⁺]`, and `FB(r) = r FB(1) + (1 - r) FB(0)` for every
real `r`.
Proof.  Pointwise identities for `max`; the integrand at `r` is the same affine combination of
the integrands at `1` and `0`; linearity of the integral with 1.2.
**H** `LTP.firstBest_mix` (affine in the share, for all real `a`, `r'`, `r''`) and
`LTP.firstBest_nonneg` follow.  Proved.

**1.3a** `LTP.integrable_gains_integrand`.  For a measurable rule `x` and every real `r` the
gains integrand `(x - r) θ₀ + ((1 - x) - (1 - r)) θ₁` is integrable.
Proof.  It is `-(x - r)(θ₁ - θ₀)` with `|x - r| ≤ 1 + |r|`, and the valuations are bounded on
the type box.  Proved.  (Used in 4.5 only: 5.3, 8.2 and 10.9 compare integrands and need no
integrability.)

**1.4** `LTP.gains_le_firstBest`.  For `r ∈ [0, 1]` no rule has gains above `FB(r)`.
Proof.  `x a + (1 - x) b ≤ max a b` pointwise; a non-integrable rule has gains `0 ≤ FB(r)`.
Proved from 1.2 and 1.3.

**1.5** `LTP.zero_mem_feasibleGains`, `LTP.feasibleGains_nonempty`,
`LTP.bddAbove_feasibleGains`, `LTP.secondBest_nonneg`, **H** `LTP.secondBest_le_firstBest`.
Proof.  The status quo (`x ≡ r`, no payments) gives every type utility `0`, so it is feasible
with gains `0`; `FB(r)` is an upper bound by 1.4.  So the supremum is that of a nonempty set
bounded above, and `0 ≤ SB(r) ≤ FB(r)`.  Proved.

## 2. Integrals against the prior (`Auctions/Partnership/Law/Prior.lean`)

**2.1** `LTP.integrable_prior_add_eval` (proved), `LTP.integral_prior_add_eval` *(open)*.
`E[f(v₀) + g(v₁)] = E_{L₀}[f] + E_{L₁}[g]` for integrable `f`, `g`.
Proof.  Each coordinate map sends the prior to the law of that coordinate.

**2.2** `LTP.integral_prior_mul`, `LTP.integrable_prior_mul` *(open)*.
`E[a(v₀) b(v₁)] = E_{L₀}[a] E_{L₁}[b]`, and the product is integrable when the factors are.
Proof.  The prior is a product measure (Fubini for a product over `Fin 2`).

**2.3** `LTP.interim_zero`, `LTP.interim_one` *(open)*.  Partner `0`'s interim expectation of a
measurable `f` at the report `s` is `E_{L₁}[f(s, v)]`; partner `1`'s is `E_{L₀}[f(v, s)]`.
Proof.  The profile with coordinate `i` replaced depends only on the other coordinate.

**2.4** `LTP.measurePreserving_swapProfile` *(open)*.  Exchanging the coordinates maps the prior
of `(L₀, L₁)` to the prior of `(L₁, L₀)`.
Proof.  A product measure is mapped to the product of the permuted factors.
`LTP.integral_swapProfile`, `LTP.integrable_comp_swapProfile`,
`LTP.swapProfile_mem_typeBox_iff` follow.  Proved.

## 3. Laws with densities (`Auctions/Partnership/Law/Density.lean`)

**3.1** `LTP.env_toValueLaw`.  For `D₀ D₁ : ValueDistribution`,
`LTP.env r D₀.toValueLaw D₁.toValueLaw = TP.env r D₀ D₁`.
Proof.  Both are the environment of a family of two laws; the two families are equal
coordinate by coordinate.  Proved.

**3.2** `LTP.gains_toValueLaw`, `LTP.firstBest_toValueLaw`, `LTP.feasibleGains_toValueLaw`,
**H** `LTP.secondBest_toValueLaw`.  The gains, the first best, the feasible gains and the second
best at the laws of `D₀`, `D₁` are those of `TP`.  Proved by rewriting with 3.1.  Hence every
statement below, read at `D₀.toValueLaw`, `D₁.toValueLaw`, is a statement about
`TP.firstBest`, `TP.secondBest`.

## 4. Mixing and concavity (`Auctions/Partnership/Law/Mixing.lean`)

**4.1 Definition** `LTP.mix ha M' M''`.  For `a ∈ [0, 1]`, a mechanism `M'` for the shares
`(r', 1 - r')` and `M''` for `(r'', 1 - r'')`: final share `a x' + (1 - a) x''`, payments
`a t'_i + (1 - a) t''_i`; a mechanism for the share `a r' + (1 - a) r''`.

**4.2** `LTP.utility_mix` *(open)*.  Ex post utility of the mixture is `a u' + (1 - a) u''`.
Proof.  `(x - r) t` and `(r - x) t` are linear in the pair `(x, r)`; payments are linear.

**4.3** `LTP.interimUtility_mix` *(open)*.  The same identity for interim utilities at every
report in the type interval.
Proof.  The three environments have the same prior; integrate 4.2, both summands integrable.

**4.4** `LTP.isBIC_mix`, `LTP.isIR_mix`, `LTP.isBudgetBalanced_mix` *(open)*.
Proof.  A convex combination of the inequalities (equalities) of `M'` and `M''`, by 4.3.

**4.5** `LTP.gains_mix`.  `gains(mix) = a gains(M') + (1 - a) gains(M'')`, each at its
own share.
Proof.  The integrand `(x - r)(θ₀ - θ₁)` is linear in `(x, r)`; both parts are integrable by
1.3a.  Proved.

**4.6** `LTP.mix_mem_feasibleGains` (the mixing lemma).  From 4.4 and 4.5.  Proved.

**4.7** `LTP.secondBest_mix_le` *(open)*.  For `a, r', r'' ∈ [0, 1]`:
`a SB(r') + (1 - a) SB(r'') ≤ SB(a r' + (1 - a) r'')`.
Proof.  Mechanisms within `ε` of the two suprema (1.5), mixed by 4.6; let `ε → 0`.

**4.8 H** `LTP.concaveOn_secondBest`.  `r ↦ SB(r)` is concave on `[0, 1]`.  From 4.7.  Proved.

**4.9** `LTP.secondBest_interp` *(open)*.  For `r' ≤ r ≤ r''` in `[0, 1]`:
`(r'' - r) SB(r') + (r - r') SB(r'') ≤ (r'' - r') SB(r)`.
Proof.  Trivial if `r' = r''`; otherwise 4.7 with `a = (r'' - r)/(r'' - r')`.

## 5. Exchanging the partners (`Auctions/Partnership/Law/Relabel.lean`)

**5.1 Definition** `LTP.relabel N`.  For `N` at `(r, L₀, L₁)`, the mechanism at
`(1 - r, L₁, L₀)` that runs `N` at the swapped profile: final share `1 - x`, payments exchanged.

**5.2** `LTP.utility_relabel`, `LTP.interimUtility_relabel` *(open)*.  The new partner `j` has
the ex post and interim utilities of the old partner `σ j`.
Proof.  Each partner keeps his share, his final share and his payment; integrate with 2.4.

**5.3** `LTP.isBIC_relabel`, `LTP.isIR_relabel` (proved from 5.2),
`LTP.isBudgetBalanced_relabel` *(open)*, `LTP.gains_relabel` *(open)*.
Proof.  The two payments are the same two numbers; the gains integrand at the swapped profile is
the original one, and 2.4.

**5.4** `LTP.feasibleGains_relabel`, **H** `LTP.secondBest_relabel`:
`SB(1 - r; L₁, L₀) = SB(r; L₀, L₁)` for every real `r`.  Proved from 5.3 (apply it twice).
`LTP.firstBest_relabel` *(open)*: the same for `FB` (2.4 and `max` is symmetric).

## 6. Common quantiles (`Auctions/Partnership/Law/Quantile.lean`)

**6.1 Definition** `LTP.IsCommonQuantile r L₀ L₁ m`:
`F₁(m-) ≤ r ≤ F₁(m)` and `F₀(m-) ≤ 1 - r ≤ F₀(m)`.  Then `r ∈ [0, 1]`
(`IsCommonQuantile.mem_Icc`), and `m` is a common quantile at `1 - r` for `(L₁, L₀)`
(`IsCommonQuantile.swap`).  Proved.

**6.2 Definition** `LTP.quantilePoint L₀ L₁ = inf {t : F₀(t) + F₁(t) ≥ 1}`.  The set is nonempty
(it contains `max hi₀ hi₁`) and bounded below (by `min lo₀ lo₁`); below the point the sum is
`< 1` (`LTP.cdf_add_cdf_lt_one`).  Proved.

**6.3** `LTP.one_le_cdf_add_cdf_quantilePoint` *(open)*.  `F₀(m) + F₁(m) ≥ 1` at the point `m`.
Proof.  For `t > m` the sum is `≥ 1` (monotone, and some point of the set lies below `t`);
right continuity (0.3).

**6.4** `LTP.cdfLeft_add_cdfLeft_quantilePoint_le_one` *(open)*.  `F₀(m-) + F₁(m-) ≤ 1`.
Proof.  For `t < m` the sum is `< 1` (6.2); pass to the left limit (0.4).

**6.5 Definitions** `LTP.shareLo = max(F₁(m-), 1 - F₀(m))`,
`LTP.shareHi = min(F₁(m), 1 - F₀(m-))`, `m` the point of 6.2.
`LTP.shareLo_le_shareHi`: the four inequalities `F₁(m-) ≤ F₁(m)`, `F₁(m-) ≤ 1 - F₀(m-)` (6.4),
`1 - F₀(m) ≤ F₁(m)` (6.3), `1 - F₀(m) ≤ 1 - F₀(m-)`.  `LTP.Icc_share_subset`: the interval lies
in `[0, 1]`.  `LTP.isCommonQuantile_quantilePoint_iff`: `m` is a common quantile at `r` exactly
when `shareLo ≤ r ≤ shareHi`.  `LTP.exists_isCommonQuantile`.  `LTP.shareLo_eq_shareHi`: without
atoms the interval is a single share.  All proved from 6.3 and 6.4.

## 7. The expected first-best gain at a quantile (`Auctions/Partnership/Law/NetGain.lean`)

**7.1** `LTP.netGain_add_le_left_lt`, `LTP.netGain_add_le_right_lt`.
`g_r(m, b) + (t - m)(1{b < m} - r) ≤ g_r(t, b)` and
`g_r(a, m) + (s - m)(1{a < m} - (1 - r)) ≤ g_r(a, s)`, for every real `r`.
Proof.  `t ↦ g_r(t, b)` is convex and piecewise linear with left derivative `1{b < m} - r` at
`m`; a supporting line with a subgradient.  The terms in `r` cancel: the first inequality is
`max(m, b) + (t - m) 1{b < m} ≤ max(t, b)`, two cases.  Proved.  (The versions with `1{b ≤ m}`,
the right derivative, are `TP.netGain_add_le_left`, `TP.netGain_add_le_right`.)

**7.2** `LTP.integrable_netGain_left`, `LTP.integrable_netGain_right`.  Proved (continuous,
bounded on the interval of the law).

**7.3** `LTP.integral_netGain_add_le_left`, `…_left_lt`, `…_right`, `…_right_lt` *(open)*.
`E_L[g_r(m, v)] + (t - m)(F(m) - r) ≤ E_L[g_r(t, v)]`, the same with `F(m-)`, and the two
statements for the other argument with `1 - r`.  The two statements with `F(m)` are for
`r ∈ [0, 1]` (as `TP.netGain_add_le_left`, `TP.netGain_add_le_right`); the two with `F(m-)` are
for every real `r`.
Proof.  Integrate the supporting lines over `v`, with 0.2 for the indicators.

**7.4** `LTP.integral_netGain_le_left`.  If `F(m-) ≤ r ≤ F(m)` then
`E_L[g_r(m, v)] ≤ E_L[g_r(t, v)]` for every `t`.  `LTP.integral_netGain_le_right`: the same for
the other argument when `F(m-) ≤ 1 - r ≤ F(m)`.
Proof.  For `t ≥ m` use the line with slope `F(m) - r ≥ 0`; for `t ≤ m` the line with slope
`F(m-) - r ≤ 0`.  Proved from 7.3.

## 8. The efficient rule and the VCG surplus (`Auctions/Partnership/Law/EfficientRule.lean`)

**8.1** `LTP.welfare_eq`, `LTP.welfare_le_netGain`, `LTP.welfare_efficientRule`,
`LTP.maxWelfare_eq`, `LTP.isEfficient_efficientRule`, `LTP.expectedMaxWelfare_eq`.  The welfare
of `x` at `θ` is `(x - r)(θ₀ - θ₁) ≤ g_r(θ₀, θ₁)`, with equality for `TP.efficientRule`; the
expected maximal welfare is `FB(r)`.  Proved.

**8.2** `LTP.gains_eq_firstBest_of_isEfficient` *(open)*.  An efficient rule has gains `FB(r)`.
Proof.  Its integrand is the welfare, equal to the maximal welfare on the type box.

**8.3** `LTP.interimWelfare_zero`, `LTP.interimWelfare_one` *(open)*.  Partner `0`'s interim
welfare at `s` is `E_{L₁}[g_r(s, v)]`; partner `1`'s is `E_{L₀}[g_r(v, s)]`.  From 2.3 and 8.1.

**8.4** `LTP.vcgSurplus_eq`.  `vcgSurplus = k₀ + k₁ - FB(r)`, `kᵢ` the least interim welfare of
partner `i` over his type interval.  Proved.

**8.5** `LTP.exists_isEfficient_of_vcgSurplus_nonneg`,
`LTP.secondBest_eq_firstBest_of_vcgSurplus_nonneg`.  If the VCG surplus is nonnegative there is
an efficient feasible mechanism, and `SB(r) = FB(r)` for `r ∈ [0, 1]`.
Proof.  The library's criterion `Environment.exists_isEfficient_isBIC_isIR_isBudgetBalanced`
holds for every environment (no assumption on the laws); its mechanism is the efficient rule
with expected-externality payments and lump sums.  Gains by 8.2.  Proved from 8.2.

## 9. The first best at a common quantile (`Auctions/Partnership/Law/EfficientShare.lean`)

**9.1** `LTP.firstBest_le_integral_netGain_add` *(open)*.  For `r ∈ [0, 1]` and every `m`:
`FB(r) ≤ E_{L₀}[g_r(v, m)] + E_{L₁}[g_r(m, v)]`.
Proof.  Integrate `g_r(a, b) ≤ g_r(a, m) + g_r(m, b)` (`TP.netGain_le_add`) and split by 2.1.

**9.2** `LTP.integral_netGain_le_minInterimWelfare_zero`, `…_one`.  If `m` is an `r`-quantile of
`L₁` then `E_{L₁}[g_r(m, v)] ≤ k₀`; if a `(1 - r)`-quantile of `L₀` then
`E_{L₀}[g_r(v, m)] ≤ k₁`.  From 8.3 and 7.4.  Proved.

**9.3** `LTP.vcgSurplus_nonneg_of_isCommonQuantile`.  From 9.1, 9.2, 8.4.  Proved.

**9.4 H** `LTP.exists_isEfficient_of_isCommonQuantile`, **H**
`LTP.secondBest_eq_firstBest_of_isCommonQuantile`.  At a common quantile there is an efficient
feasible mechanism and `SB(r) = FB(r)`.  From 9.3 and 8.5.  Proved.

**9.5 H** `LTP.secondBest_eq_firstBest_of_mem_Icc`.  `SB(r) = FB(r)` for every
`r ∈ [shareLo, shareHi]`.  From 9.4 and 6.5.  `LTP.exists_secondBest_eq_firstBest`.  Proved.

## 10. Posted prices (`Auctions/Partnership/Law/PostedGains.lean`, `…/PostedPrice.lean`)

**10.1 Definition** `LTP.postedGains L₀ L₁ p = E[(v₁ - v₀) 1{v₀ ≤ p ≤ v₁}]`.

**10.2** `LTP.postedGains_integrand_eq` *(open)*.  Pointwise
`(v₁ - v₀) 1{v₀ ≤ p ≤ v₁} = 1{v₀ ≤ p}(v₁ - p)⁺ + (p - v₀)⁺ 1{p ≤ v₁}`.  Four cases.

**10.3** `LTP.postedGains_eq` *(open)*.
`postedGains = F₀(p) E[(v₁ - p)⁺] + (1 - F₁(p-)) E[(p - v₀)⁺]`.
Proof.  10.2, independence (2.2) and 0.2; `P(v₁ ≥ p) = 1 - F₁(p-)`.

**10.4** `LTP.firstBest_one_le_integral_add` *(open)*.
`FB(1) ≤ E[(v₁ - p)⁺] + E[(p - v₀)⁺]`.
Proof.  Integrate `(b - a)⁺ ≤ (p - a)⁺ + (b - p)⁺` and split by 2.1.

**10.5** `LTP.mul_firstBest_one_le_postedGains`.  If `0 ≤ c ≤ F₀(p)` and `c ≤ 1 - F₁(p-)` then
`c FB(1) ≤ postedGains(p)`.  From 10.3 and 10.4.  Proved.

**10.6 Definitions** `LTP.sellRule`, `LTP.sellPayment`, `LTP.postedPrice L₀ L₁ hr p`: at the
share `r ∈ [0, 1]`, when `θ₀ ≤ p ≤ θ₁` partner `0` ends with nothing and receives `r p` from
partner `1`; otherwise the shares stay and nobody pays.

**10.7** `LTP.utility_postedPrice_zero`, `LTP.utility_postedPrice_one` *(open)*.  Partner `0` of
value `t` gets `r (p - t)` under trade, partner `1` gets `r (t - p)`; both get `0` otherwise.

**10.8** `LTP.postedPrice_isDSIC`, `LTP.postedPrice_isIR`, `LTP.postedPrice_isBudgetBalanced`
*(open)*.
Proof.  A report changes only whether trade happens, and trade is wanted exactly when `t ≤ p`
(partner `0`) or `p ≤ t` (partner `1`); truthful utility is nonnegative; payments cancel.

**10.9** `LTP.gains_postedPrice` *(open)*.  The gains at the share `r` are `r · postedGains(p)`.
Proof.  The integrand is `(x - r)(θ₀ - θ₁)` with `x = 0` under trade and `x = r` otherwise.

**10.10** `LTP.mul_postedGains_mem_feasibleGains`, `LTP.mul_postedGains_le_secondBest`.
`r · postedGains(p) ≤ SB(r)` for `r ∈ [0, 1]` and every price.  From 10.8, 10.9.  Proved.
`LTP.mul_postedGains_swap_mem_feasibleGains`, `LTP.mul_postedGains_swap_le_secondBest`: the
posted price in the other direction (partner `1` sells his whole share to partner `0` when
`v₁ ≤ p ≤ v₀`): `(1 - r) · postedGains(p; L₁, L₀) ≤ SB(r)`.  It is the statement above for
`(L₁, L₀)` at the share `1 - r` (5.4).  Proved.

**10.11** `LTP.mul_firstBest_one_le_secondBest`, `LTP.mul_firstBest_zero_le_secondBest` (the
posted-price lemma).  If `m` is a common quantile at the share `q`, then for `r ∈ [0, 1]`:
`(1 - q) · r FB(1) ≤ SB(r)` and `q · (1 - r) FB(0) ≤ SB(r)`.
Proof.  `1 - q ≤ F₀(m)` and `1 - q ≤ 1 - F₁(m-)` by 6.1, so 10.5 and 10.10 at the price `m`
give the first; the second is the first for `(L₁, L₀)` at the share `1 - r` (6.1, 5.4).  Proved.
`LTP.one_sub_shareLo_mul_le_secondBest`, `LTP.shareHi_mul_le_secondBest`: the same at the point
of 6.2 with `q = shareLo` and `q = shareHi`.  Proved.

## 11. The uniform bound (`Auctions/Partnership/Law/UniformBound.lean`)

**11.1** `LTP.lowerRatio_mul_firstBest_le_secondBest_of_le`.  If `m` is a common quantile at the
share `q` and `q ≤ r ≤ 1`, then `lowerRatio(r) · FB(r) ≤ SB(r)`.
Proof.  If `q = r` use 9.4 and `lowerRatio ≤ 1`.  Otherwise `q < 1`; apply the inequality
between real numbers `TP.lowerRatio_mul_le_of_interp` with `G₁ = FB(1)`, `G₀ = FB(0)`,
`T₁ = SB(1)`, `T = SB(r)`: its hypotheses are 4.9 with `(r', r'') = (q, 1)` and
`SB(q) = FB(q) = q G₁ + (1 - q) G₀` (9.4, 1.3), and `(1 - q) G₁ ≤ SB(1)` (10.11 at the share
`1`).  Proved.

**11.2** `LTP.lowerRatio_max_mul_firstBest_le_secondBest`, **H**
`LTP.lowerRatio_mul_firstBest_le_secondBest`.  For `r ∈ [0, 1]`, `R = max(r, 1 - r)`:
`2 √(1 - R) / (1 + √(1 - R)) · FB(r) ≤ SB(r)`.
Proof.  Take `(m, q)` from 6.5.  If `q ≤ r`, 11.1.  If `r ≤ q`, exchange the partners (5.4,
6.1) and apply 11.1 at `1 - r`.  `lowerRatio` is nonincreasing and `r, 1 - r ≤ R`.  Proved.

**11.3 H** `LTP.sqrt_two_mul_firstBest_le_secondBest`.  `(2 √2 - 2) FB(1/2) ≤ SB(1/2)`.  Proved.

## 12. The worst-case ratio (`Auctions/Partnership/Law/Ratio.lean`)

**12.1 Definitions** `LTP.ratioSet r = { SB(r; L₀, L₁) / FB(r; L₀, L₁) : FB(r; L₀, L₁) > 0 }`
over all pairs of value laws; `LTP.rho r = inf (ratioSet r)`.  `SB` is that of section 1, with
the constraints on the whole interval of each law, so a lower bound for `rho r` is also a lower
bound for the worst case with the constraints on the supports only (see "Deviations").  `rho r`
is meaningful for `r ∈ [0, 1]`; for other `r` nothing is claimed beyond 12.6.

**12.2** `LTP.ratioSet_nonempty` *(open)*.  For every real `r` the set is nonempty.
Proof.  Two uniform laws on `[0, 1]`: `FB(r) = r G + (1 - r) G = G > 0` with `G` the bilateral
first best (3.2, `TP.firstBest_eq`, `BilateralTrade.firstBest_pos_iff`).

**12.3** `LTP.ratio_nonneg`, `LTP.ratio_le_one`, `LTP.bddBelow_ratioSet`.  For `r ∈ [0, 1]`
every ratio lies in `[0, 1]` (1.5).  Proved.  So `rho r` is the infimum of a nonempty set of
real numbers bounded below.

**12.4** `LTP.rho_mul_firstBest_le_secondBest`, `LTP.le_rho`, `LTP.le_rho_iff`.  For
`r ∈ [0, 1]`, `rho r` is the largest `c` with `c · FB(r) ≤ SB(r)` for all pairs of laws (pairs
with `FB(r) = 0` satisfy the inequality for every `c`, as `SB(r) ≥ 0`).  Proved from 12.2.

**12.5 H** `LTP.lowerRatio_le_rho`, **H** `LTP.sqrt_two_le_rho_half`, **H** `LTP.rho_le_one`.
From 12.4 with 11.2 and 11.3; from 12.2 and 12.3.  Proved.

**12.6 H** `LTP.rho_one_sub`.  `rho (1 - r) = rho r` for every real `r`.
Proof.  `LTP.ratioSet_one_sub`: by 5.4 the two sets of ratios coincide.  Proved.

**12.7 H** `LTP.min_rho_le_rho_mix` *(open)*.  For `a, r', r'' ∈ [0, 1]`:
`min(rho r', rho r'') ≤ rho(a r' + (1 - a) r'')`.
Proof.  With `τ` the minimum, `τ FB(r') ≤ SB(r')` and `τ FB(r'') ≤ SB(r'')` for every pair
(12.4); by 4.7 and 1.3, `τ FB(r) ≤ SB(r)` at the mixed share; conclude with 12.4.
`LTP.rho_le_rho_half` *(open)*: `rho r ≤ rho (1/2)`, from 12.7 at `(r, 1 - r)` and 12.6.

## Deviations from the written proof

* **Type sets.**  The paper imposes incentive compatibility and individual rationality on the
  supports of the laws.  Here, as everywhere in the library, they are imposed on the whole
  intervals `[Lᵢ.lo, Lᵢ.hi]` of the `ValueLaw`s, which contain the supports.  The lower bounds
  are proved for this (smaller) set of mechanisms.  The pivot argument is unaffected: the
  expected first-best gain is minimized at the quantile over all real values (7.4).
* **No hypothesis added.**  No measurability, integrability or atomlessness hypothesis was
  needed: the library's efficiency criterion (8.5) is stated for every environment.
* **Budget lemma.**  The paper passes from weak to exact budget balance (Lemma "Budget"); the
  library's criterion already produces an ex post budget balanced mechanism, so that lemma is
  not used.
* **Bilateral trade.**  No bilateral-trade environment for laws is introduced.  The posted price
  is defined directly at the share `r` (10.6), and the posted-price lemma is stated against
  `SB(r)` and `FB(1)`, `FB(0)` (10.11).  The two-lot theorem, the identification of the shares
  `1` and `0` with bilateral trade, and the bounds that use the one-half theorem for bilateral
  trade (the constant `1/(2R)`) are not part of this file set.
* **Which common-quantile share.**  The paper interpolates through `s = shareLo` when
  `r > shareHi`.  Here 11.1 holds for every share `q ≤ r` with a common quantile, at any point
  `m`; the constant is the same because `TP.lowerRatio_mul_le` holds for every `q`.
* **The ratio.**  `rho` is an infimum over pairs of `ValueLaw`s (laws on compact intervals, the
  interval being part of the data), of the second best with the constraints on the intervals.
  For each pair this second best is at most the one with the constraints on the supports, so
  `rho r` is at most the worst-case ratio of the paper and every lower bound for `rho r` is a
  lower bound for it; equality of the two is not stated.  The reflection invariance of the paper's Theorem "Shape",
  part (b), and the monotonicity statements on `[0, 1/2]` and `[1/2, 1]` are not stated;
  `rho r ≤ rho (1/2)` is.

## Files and the open leaves of the skeleton

| File | Open leaves |
|---|---|
| `Auctions/Probability/CdfLeft.lean` | 0.2 (three), 0.4 |
| `Auctions/Partnership/Law/Basic.lean` | 1.2, 1.3 (three) |
| `Auctions/Partnership/Law/Prior.lean` | 2.1, 2.2 (two), 2.3 (two), 2.4 |
| `Auctions/Partnership/Law/Density.lean` | none |
| `Auctions/Partnership/Law/Mixing.lean` | 4.2, 4.3, 4.4 (three), 4.7, 4.9 |
| `Auctions/Partnership/Law/Relabel.lean` | 5.2 (two), 5.3 (two), `firstBest_relabel` |
| `Auctions/Partnership/Law/Quantile.lean` | 6.3, 6.4 |
| `Auctions/Partnership/Law/NetGain.lean` | 7.3 (four) |
| `Auctions/Partnership/Law/EfficientRule.lean` | 8.2, 8.3 (two) |
| `Auctions/Partnership/Law/EfficientShare.lean` | 9.1 |
| `Auctions/Partnership/Law/PostedGains.lean` | 10.2, 10.3, 10.4 |
| `Auctions/Partnership/Law/PostedPrice.lean` | 10.7 (two), 10.8 (three), 10.9 |
| `Auctions/Partnership/Law/UniformBound.lean` | none |
| `Auctions/Partnership/Law/Ratio.lean` | 12.2, 12.7, `rho_le_rho_half` |

The files can be worked on independently: each open leaf uses only statements of the files its
file imports, and those statements may themselves still be open.
