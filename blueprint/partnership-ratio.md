# Blueprint: lower bounds on the efficiency of dissolving a two-person partnership

Setting.  Two partners own the shares `r` and `1 - r` of one asset.  Partner `0`'s value has the
law of `D₀ : ValueDistribution`, partner `1`'s the law of `D₁`, independently; the two
distributions may differ.  A dissolution mechanism chooses partner `0`'s final share
`x ∈ [0, 1]` and payments.  `FB(r)` is the first-best gains and `SB(r)` the supremum of the gains
of Bayesian incentive compatible, interim individually rational, ex post budget balanced
mechanisms (`TwoPartner.firstBest r D₀ D₁`, `TwoPartner.secondBest r D₀ D₁`, from
`Auctions.Partnership.TwoPartner`).

Notation.  Lean names are relative to the namespace `Auctions`; `TP.` stands for `TwoPartner.`,
`BT.` for `BilateralTrade.`, `VD.` for `ValueDistribution.`.  `F₀ = D₀.cdf`, `F₁ = D₁.cdf`.
`G₁ = BT.firstBest D₀ D₁ = E[(v₁ - v₀)⁺]` (partner `0` sells) and
`G₀ = BT.firstBest D₁ D₀ = E[(v₀ - v₁)⁺]` (partner `1` sells), so
`FB(r) = r G₁ + (1 - r) G₀` (`TP.firstBest_eq`, already in the library).
`g_r(a, b) = max a b - (r a + (1 - r) b) = r (b - a)⁺ + (1 - r) (a - b)⁺` is the first-best gain
at the values `a` of partner `0` and `b` of partner `1` (`TP.netGain`).

**Status.**  All statements of this part are proved; the leaves marked *(open)* below were the
open leaves of the skeleton, and none remains.  Headline statements are marked **H**.

Results to be proved in this part:

1. **H** `SB` is concave in `r` on `[0, 1]`, for every pair `(D₀, D₁)`; `FB` is affine in `r`.
2. **H** If a point `m` satisfies `F₁(m) = r` and `F₀(m) = 1 - r`, then an efficient, Bayesian
   incentive compatible, interim individually rational, ex post budget balanced mechanism exists.
   **H** Under the same hypothesis `SB(r) = FB(r)`.
   **H** Such a pair `(m, r)` exists for every pair `(D₀, D₁)`.
3. A posted price for partner `0`'s share is feasible at every share; at the price `m` of item 2
   (with share `p`) and every share `r ∈ [0, 1]`, `(1 - p) · r G₁ ≤ SB(r)` and
   `p · (1 - r) G₀ ≤ SB(r)`.
4. **H** For every `r ∈ [0, 1]`, with `R = max(r, 1 - r)`:
   `2 √(1 - R) / (1 + √(1 - R)) · FB(r) ≤ SB(r)`.
   **H** In particular `(2 √2 - 2) · FB(1/2) ≤ SB(1/2)`.

Item 4 uses no lower bound for bilateral trade other than the gains of one posted price.

Orientation.  `F₁(m) = P(v₁ ≤ m)` is the probability that partner `0` at the value `m` gets the
asset under the efficient rule.  Partner `0`'s interim welfare `t ↦ E[g_r(t, v₁)]` has slope
`F₁(t) - r`, so it is smallest where `F₁(m) = r`, the share partner `0` already owns; likewise
partner `1`'s is smallest where `F₀(m) = 1 - r`.  This is the condition of item 2 (3.5, 3.6).
With `D₀` uniform on `[0, 1]` and `D₁` uniform on `[0, 2]`, the point `m = 2/3` has
`F₁(m) = 1/3` and `F₀(m) = 2/3`, so the share of partner `0` (whose values are lower) is
`r = 1/3`.  This instance and the equal-shares uniform case are `example`s of the theorem in
`Auctions/Partnership/EfficientShare.lean`; they illustrate the statement and do not test it.

## 1. Mixing and concavity (`Auctions/Partnership/Mixing.lean`)

**1.1 Definition** `TP.mix ha M' M''`.  For `a ∈ [0, 1]`, a mechanism `M'` for the shares
`(r', 1 - r')` and a mechanism `M''` for `(r'', 1 - r'')`: final share
`a x'(θ) + (1 - a) x''(θ)`, payments `a t'_i(θ) + (1 - a) t''_i(θ)`; a mechanism for the share
`a r' + (1 - a) r''`.

**1.2** `TP.utility_mix`.  Ex post utility of the mixture is `a u' + (1 - a) u''`.
Proof.  Partner `0`'s value is `(x - r) t` and partner `1`'s is `(r - x) t`; both are linear in
the pair `(x, r)`, and payments are linear by definition.

**1.3** `TP.interimUtility_mix` *(open)*.  The same identity for interim utilities at every
report in the type interval.
Proof.  The three environments have the same prior.  Integrate 1.2; both summands are
integrable (`Mechanism.integrable_utility_update`).

**1.4** `TP.isBIC_mix`, `TP.isIR_mix`, `TP.isBudgetBalanced_mix` *(open)*.
Proof.  A convex combination of the inequalities (equalities) for `M'` and `M''`, using 1.3.

**1.5** `TP.gains_mix` *(open)*.  `gains(mix) = a gains(M') + (1 - a) gains(M'')`, each at its
own share.
Proof.  The integrand `(x - r)(θ₀ - θ₁)` is linear in `(x, r)`; both parts are bounded
measurable functions on the type box, hence integrable.

**1.6** `TP.mix_mem_feasibleGains` (the mixing lemma).  A convex combination of feasible gains
at `r'` and `r''` is feasible at the mixed share.  From 1.4 and 1.5.

**1.7** `TP.secondBest_mix_le` *(open)*.  For `a, r', r'' ∈ [0, 1]`:
`a SB(r') + (1 - a) SB(r'') ≤ SB(a r' + (1 - a) r'')`.
Proof.  Take mechanisms within `ε` of the two suprema (the feasible sets are nonempty and
bounded for shares in `[0, 1]`), mix them by 1.6, let `ε → 0`.

**1.8 H** `TP.concaveOn_secondBest`.  `r ↦ SB(r)` is concave on `[0, 1]`.  From 1.7.
`TP.firstBest_mix`: `FB` is affine, from `FB(r) = r G₁ + (1 - r) G₀`.

**1.9** `TP.secondBest_interp` *(open)*.  For `r' ≤ r ≤ r''` in `[0, 1]`:
`(r'' - r) SB(r') + (r - r') SB(r'') ≤ (r'' - r') SB(r)`.
Proof.  Trivial if `r' = r''`.  Otherwise 1.7 with `a = (r'' - r)/(r'' - r')`, multiplied by
`r'' - r' > 0`.

## 2. The distribution function on the line (`Auctions/Probability/CdfLine.lean`)

**2.1** `VD.continuous_cdf` *(open)*.  `F.cdf` is continuous on `ℝ`.
Proof.  `F.cdf u = F.cdf(clamp of u to [lo, hi])` (it is `0` below `lo`, `1` above `hi`), the
clamp is continuous, and `F.cdf` is continuous on `[lo, hi]` (`VD.continuousOn_cdf`).

**2.2** `VD.integral_ite_le`, `VD.integral_ite_ge` *(open)*.  `E[1{v ≤ m}] = F(m)` and
`E[1{m ≤ v}] = 1 - F(m)`.
Proof.  Integral of an indicator is the measure of the set; the first is the definition of the
distribution function, the second is `VD.law_real_Ici` (no atoms).
`VD.integrable_ite_le`, `VD.integrable_ite_ge`: the two indicators are integrable.  Proved.

**2.3** `VD.exists_cdf_add_cdf_eq_one` *(open)*.  For two value distributions there is `m` with
`F(m) + G(m) = 1`.
Proof.  The sum is continuous (2.1), equals `0` at the smaller lower endpoint and `2` at the
larger upper endpoint; intermediate value theorem.  No case distinction on the supports is
needed: when they do not overlap, any `m` in the gap works.

## 3. The first-best gain at a pair of values (`Auctions/Partnership/NetGain.lean`)

Let `r ∈ [0, 1]`.  As a function of `a - b`, `g_r` is convex and positively homogeneous.

**3.1** `TP.netGain_add_le_left`.  `g_r(m, b) + (t - m)(1{b ≤ m} - r) ≤ g_r(t, b)`.
**3.2** `TP.netGain_add_le_right`.  `g_r(a, m) + (s - m)(1{a ≤ m} - (1 - r)) ≤ g_r(a, s)`.
**3.3** `TP.netGain_le_add`.  `g_r(a, b) ≤ g_r(a, m) + g_r(m, b)`.
Proofs.  3.1 and 3.2 are supporting lines of a convex piecewise linear function; four cases
each.  3.3 is `(x + y)⁺ ≤ x⁺ + y⁺` applied to both directions.  All three are proved.

**3.4** `TP.integrable_netGain_left`, `TP.integrable_netGain_right` *(open)*.  `v ↦ g_r(t, v)`
and `v ↦ g_r(v, s)` are integrable for the law of a value distribution (bounded measurable on
the support).

**3.5** `TP.integral_netGain_le_left` *(open)*.  If `F(m) = r` then
`E_F[g_r(m, v)] ≤ E_F[g_r(t, v)]` for every `t`.
Proof.  Integrate 3.1 over `v`: the extra term is `(t - m)(F(m) - r) = 0` by 2.2.

**3.6** `TP.integral_netGain_le_right` *(open)*.  If `F(m) = 1 - r` then
`E_F[g_r(v, m)] ≤ E_F[g_r(v, s)]` for every `s`.
Proof.  Integrate 3.2: the extra term is `(s - m)(F(m) - (1 - r)) = 0`.

## 4. The efficient rule and the VCG surplus (`Auctions/Partnership/EfficientRule.lean`)

**4.1** `TP.welfare_eq`, `TP.welfare_le_netGain`, `TP.welfare_efficientRule`.  The welfare of
the final share `x` at `θ` is `(x - r)(θ₀ - θ₁) ≤ g_r(θ₀, θ₁)`, with equality for the rule
`TP.efficientRule` that gives the asset to the partner with the higher value.  Proved.

**4.2** `TP.maxWelfare_eq`, `TP.isEfficient_efficientRule`, `TP.expectedMaxWelfare_eq`.  The
maximal welfare is `g_r(θ₀, θ₁)`, the rule is efficient, and the expected maximal welfare is
`FB(r)`.  Proved from 4.1.  `TP.measurable_efficientRule` *(open)*.

**4.3** `TP.gains_eq_firstBest_of_isEfficient` *(open)*.  An efficient rule has gains `FB(r)`.
Proof.  Its integrand is the welfare, which equals the maximal welfare on the type box.

**4.4** `TP.interimWelfare_zero`, `TP.interimWelfare_one` *(open)*.  Partner `0`'s interim
welfare at `s` is `E_{D₁}[g_r(s, v)]`; partner `1`'s is `E_{D₀}[g_r(v, s)]`.
Proof.  `BT.interim_zero`, `BT.interim_one` (the laws are those of bilateral trade) and 4.2.

**4.5** `TP.vcgSurplus_eq`.  `vcgSurplus = k₀ + k₁ - FB(r)`, with `kᵢ` the least interim
welfare of partner `i`.  Proved.

**4.6** `TP.secondBest_eq_firstBest_of_vcgSurplus_nonneg`.  If `r ∈ [0, 1]` and the VCG surplus
is nonnegative then `SB(r) = FB(r)`.
Proof.  The library's Krishna–Perry criterion
(`Environment.exists_isEfficient_isBIC_isIR_isBudgetBalanced`) gives an efficient feasible
mechanism, the library's `Environment.balancedMechanism`: the efficient rule with the AGV
(expected externality) payments and lump-sum adjustments that sum to zero.  Its gains are
`FB(r)` by 4.3.  Proved from 4.3.  (The pivot mechanism, in which each partner is paid the
other's realized net gain minus a constant, has the same interim utilities up to constants.)

## 5. An efficient share (`Auctions/Partnership/EfficientShare.lean`)

**5.1** `TP.firstBest_le_integral_netGain_add`.  For `r ∈ [0, 1]` and every `m`:
`FB(r) ≤ E_{D₀}[g_r(v, m)] + E_{D₁}[g_r(m, v)]`.
Proof.  Integrate 3.3 at `(θ₀, m, θ₁)` over the prior; each term depends on one coordinate
(6.0).  Proved from 3.3, 3.4 and 6.0.

**5.2** `TP.integral_netGain_le_minInterimWelfare_zero`, `…_one`.  If `F₁(m) = r` then
`E_{D₁}[g_r(m, v)] ≤ k₀`; if `F₀(m) = 1 - r` then `E_{D₀}[g_r(v, m)] ≤ k₁`.  From 4.4, 3.5, 3.6.

**5.3** `TP.vcgSurplus_nonneg_of_cdf_eq`.  If `F₁(m) = r` and `F₀(m) = 1 - r` then the VCG
surplus is nonnegative.
Proof.  `r = F₁(m) ∈ [0, 1]`.  By 5.1 and 5.2, `FB(r) ≤ k₁ + k₀`; conclude with 4.5.

**5.3a H** `TP.exists_isEfficient_of_cdf_eq`.  Under the same hypothesis there is an efficient,
Bayesian incentive compatible, interim individually rational, ex post budget balanced
dissolution mechanism.
Proof.  5.3 and the Krishna–Perry criterion with the efficient rule of 4.2.

**5.3b H** `TP.secondBest_eq_firstBest_of_cdf_eq`.  Under the same hypothesis `SB(r) = FB(r)`.
Proof.  5.3 and 4.6.

**5.4 H** `TP.exists_efficientShare`.  For every `(D₀, D₁)` there are `m` and `r ∈ [0, 1]` with
`F₁(m) = r`, `F₀(m) = 1 - r`, and `SB(r) = FB(r)`.
Proof.  2.3 gives `m`; put `r = F₁(m)`; apply 5.3b.
`TP.secondBest_zero_eq_firstBest_of_le`, `TP.secondBest_one_eq_firstBest_of_le`: when the
supports do not overlap the share is `0` or `1`.

## 6. Posted prices (`Auctions/BilateralTrade/PostedPrice.lean`)

Seller `S`, buyer `B`, price `p`.  `BT.postedRule p` trades exactly when `θ₀ ≤ p ≤ θ₁`;
`BT.postedPrice S B p` adds the payment `p` from the buyer to the seller under trade.

**6.1** `BT.postedPrice_isDSIC`, `BT.postedPrice_isIR` *(open)*,
`BT.postedPrice_isBudgetBalanced`.
Proof.  The seller's ex post utility is `1{trade}(p - t)`: a report changes only whether trade
happens, trade is wanted exactly when `t ≤ p`; truthful utility is nonnegative.  Same for the
buyer.  Payments cancel.  (`BT.measurable_postedRule` *(open)*.)

**6.2** `BT.gains_postedRule_le_secondBest`.  The gains of a posted price are at most the
bilateral second best.  From 6.1.

**6.0** `BT.integrable_prior_add_eval`, `BT.integral_prior_add_eval`.  For `f` integrable for
the law of the cost and `g` integrable for the law of the value,
`E[f(s) + g(v)] = E[f(s)] + E[g(v)]` under the prior.  Proved (each coordinate map preserves
measure).

**6.3** `BT.gains_postedRule`.
`E[(v - s) 1{s ≤ p ≤ v}] = F_S(p) E[(v - p)⁺] + (1 - F_B(p)) E[(p - s)⁺]`.
Proof, in three steps, each proved from the leaves named.
(a) `BT.postedRule_integrand_eq`: pointwise
`(v - s) 1{s ≤ p ≤ v} = 1{s ≤ p}(v - p)⁺ + (p - s)⁺ 1{p ≤ v}` (four cases).
(b) `BT.integral_ite_mul_max`, `BT.integral_max_mul_ite`: by independence
(`BT.integral_prior_mul`) and 2.2, `E[1{s ≤ p}(v - p)⁺] = F_S(p) E[(v - p)⁺]` and
`E[(p - s)⁺ 1{p ≤ v}] = (1 - F_B(p)) E[(p - s)⁺]`; both products are integrable
(`BT.integrable_ite_mul_max`, `BT.integrable_max_mul_ite`, from
`BT.integrable_max_sub_price`, `BT.integrable_max_price_sub` *(open)* and 2.2).
(c) Add the two integrals.

**6.4** `BT.firstBest_le_integral_add`.  `E[(v - s)⁺] ≤ E[(v - p)⁺] + E[(p - s)⁺]`.
Proof.  Integrate `(v - s)⁺ ≤ (p - s)⁺ + (v - p)⁺` and split by 6.0.  Proved from the two
integrability leaves of 6.3.

**6.5** `BT.mul_firstBest_le_secondBest_of_cdf`.  If `0 ≤ c ≤ F_S(p)` and `c ≤ 1 - F_B(p)` then
`c · FB ≤ SB` in bilateral trade.  From 6.2, 6.3, 6.4.

## 7. The uniform bound (`Auctions/Partnership/UniformBound.lean`)

**7.1** `TP.mul_gains_postedRule_mem_feasibleGains`.  For `r ∈ [0, 1]`, `r` times the gains of a
posted price (partner `0` sells) is a feasible gain of the partnership.
Proof.  The two-lot mechanism (`TP.add_mem_feasibleGains`) of the posted price and no trade.

**7.2** `TP.mul_firstBest_le_secondBest_one`, `TP.mul_firstBest_le_secondBest_zero`.  If
`F₁(m) = p` and `F₀(m) = 1 - p`, then `(1 - p) G₁ ≤ SB(1)` and `p G₀ ≤ SB(0)`.
Proof.  6.5 at the price `m`, with `SB(1)`, `SB(0)` the bilateral second bests
(`TP.secondBest_one`, `TP.secondBest_zero`).

**7.2a** `TP.mul_firstBest_le_secondBest_of_cdf_eq`,
`TP.mul_firstBest_swap_le_secondBest_of_cdf_eq`.  With `(m, p)` as in 7.2 and every
`r ∈ [0, 1]`: `(1 - p) · r G₁ ≤ SB(r)` and `p · (1 - r) G₀ ≤ SB(r)`.
Proof.  By 6.3 and 6.4 the posted price `m` has bilateral gains at least `(1 - p) G₁`
(`BT.mul_firstBest_le_gains_postedRule`); `r` times these gains is feasible at share `r` (7.1).
The second follows from the first for `(D₁, D₀)` at the share `1 - r` by exchanging the partners.

**7.3** `TP.lowerRatio x = 2 √(1 - x) / (1 + √(1 - x))`.  `TP.lowerRatio_nonneg`;
`TP.lowerRatio_le_one` *(open)* for `x ≥ 0`; `TP.lowerRatio_anti` *(open)*: nonincreasing;
`TP.lowerRatio_half` *(open)*: `lowerRatio (1/2) = 2 √2 - 2`.

**7.4** `TP.lowerRatio_mul_le` *(open)*.  For `r ∈ [0, 1]` and every `p`:
`lowerRatio(r) · r (1 - p) ≤ r (1 - p) - p (r - p)`.
Proof.  With `s = √(1 - r)`: `r = (1 - s)(1 + s)`, `lowerRatio(r) · r = 2 s (1 - s)`, and
`r (1 - p) - p (r - p) - 2 s (1 - s)(1 - p) = (p - (1 - s))²`.

**7.5a** `TP.lowerRatio_mul_le_of_interp`.  A statement about real numbers: let `r ∈ [0, 1]`,
`p ≤ r`, `p < 1`, `G₀, G₁ ≥ 0`, `(1 - p) G₁ ≤ T₁` and
`(1 - r)(p G₁ + (1 - p) G₀) + (r - p) T₁ ≤ (1 - p) T`.  Then
`lowerRatio(r) (r G₁ + (1 - r) G₀) ≤ T`.
Proof.  `(1 - p) T ≥ (1 - r)(p G₁ + (1 - p) G₀) + (r - p)(1 - p) G₁
  = (1 - r)(1 - p) G₀ + (r (1 - p) - p (r - p)) G₁`.
By 7.4 and `lowerRatio ≤ 1` this is at least `lowerRatio(r) (1 - p)(r G₁ + (1 - r) G₀)`; cancel
`1 - p > 0`.  Proved from 7.3 and 7.4.

**7.5** `TP.lowerRatio_mul_firstBest_le_secondBest_of_le`.  If `F₁(m) = p`,
`F₀(m) = 1 - p` and `p ≤ r ≤ 1`, then `lowerRatio(r) · FB(r) ≤ SB(r)`.
Proof.  If `p = r` use 5.3b and `lowerRatio ≤ 1`.  Otherwise `p < 1`; apply 7.5a with
`T = SB(r)` and `T₁ = SB(1)`: its hypotheses are 1.9 with `(r', r'') = (p, 1)` and
`SB(p) = FB(p) = p G₁ + (1 - p) G₀` (5.3b), and 7.2.  Proved from 1.9, 5.3b, 7.2, 7.5a.

**7.6 H** `TP.lowerRatio_mul_firstBest_le_secondBest`.  For `r ∈ [0, 1]`, `R = max(r, 1 - r)`:
`2 √(1 - R) / (1 + √(1 - R)) · FB(r) ≤ SB(r)`.
Proof.  Take `(m, p)` from 5.4.  If `p ≤ r`, 7.5 gives the constant `lowerRatio(r)`.  If
`r ≤ p`, exchange the partners (`TP.secondBest_relabel`, `TP.firstBest_relabel`): for
`(D₁, D₀)` the point `m` has share `1 - p ≤ 1 - r`, and 7.5 gives `lowerRatio(1 - r)`.
Both `r` and `1 - r` are at most `R`, and `lowerRatio` is nonincreasing (7.3).

**7.7 H** `TP.sqrt_two_mul_firstBest_le_secondBest`.  `(2 √2 - 2) FB(1/2) ≤ SB(1/2)`.
From 7.6 and `lowerRatio (1/2) = 2 √2 - 2`.

## Not included

The larger constant `1 / (2 R)` for `R ≥ 3/4` uses the one-half bound for bilateral trade at the
share `1` (or `0`) in place of the posted price when the efficient share is at least `1/2`.  With
the bound for all pairs (`BilateralTrade.half_firstBest_le_secondBest`) it is proved, outside this
part, as `TwoPartner.firstBest_div_two_mul_max_le_secondBest` in
`Auctions/Partnership/HalfEfficiency.lean`, together with the one-half bound at every share for
every pair, `TwoPartner.half_firstBest_le_secondBest`.

## Files and the leaves of the skeleton (all proved)

| File | Leaves of the skeleton |
|---|---|
| `Auctions/Probability/CdfLine.lean` | 2.1, 2.2 (two), 2.3 |
| `Auctions/Partnership/NetGain.lean` | 3.4 (two), 3.5, 3.6 |
| `Auctions/Partnership/EfficientRule.lean` | measurability in 4.2, 4.3, 4.4 (two) |
| `Auctions/Partnership/EfficientShare.lean` | none |
| `Auctions/Partnership/Mixing.lean` | 1.3, 1.4 (three), 1.5, 1.7, 1.9 |
| `Auctions/BilateralTrade/PostedPrice.lean` | 6.1 (three), the two integrability leaves of 6.3 |
| `Auctions/Partnership/UniformBound.lean` | 7.3 (three), 7.4 |

The files can be worked on independently: each uses only statements of files it imports
(`EfficientShare.lean` imports `PostedPrice.lean` for 6.0).
