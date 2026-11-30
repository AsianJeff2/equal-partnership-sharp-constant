# Blueprint: the findings as theorems

Sources: `FINDINGS.md` (the rows that were marked "not formalized", the correction of
Krishna's Proposition 5.5, and the numbers the documents called hand computations);
V. Krishna, *Auction Theory*, 2nd ed., Section 5.3; V. Krishna and M. Perry, *Efficient
mechanism design* (1998);
P. Cramton, R. Gibbons and P. Klemperer, *Dissolving a partnership efficiently* (1987);
P. Milgrom and R. Weber, *A theory of auctions and competitive bidding* (1982).

Status: every statement below is proved in Lean, with no `sorry`; the headline theorems are
in `AxiomAudit.lean`.  No statement is claimed as new; `FINDINGS.md` records what is known
about each.

All statements are additions: no earlier statement of the library changes.  Notation as in
the other blueprints (`E.` for `Environment.`, `M.` for `Mechanism.`, names relative to the
namespace `Auctions`).  "Deps" lists the earlier items a proof uses.

## 1. Proposition 5.6 for any number of agents (`Auctions/Mechanism/FewAgents.lean`)

The library's Proposition 5.6 assumes at least two agents, because the expected-externality
payments divide by the number of other agents.  With at most one agent a direct argument works.

1.1 **Zero-payment mechanism.** Choose `k θ`, charge nothing.  It is efficient if `k` is, and
    budget balanced.  Deps: none.  Lean: `E.zeroPaymentMechanism`,
    `zeroPaymentMechanism_isEfficient`, `zeroPaymentMechanism_isBudgetBalanced`.

1.2 **One agent: welfare is the agent's value.** If `ι` is a subsingleton,
    `welfare x θ = value i x (θ i)`, and `update θ i t` is in the type box for every `θ` when
    `t` is in the interval.  Deps: none.  Lean: `welfare_eq_value_of_subsingleton`,
    `update_mem_typeBox_of_subsingleton`.

1.3 **Incentive compatibility.** At every profile the value of the alternative chosen after a
    misreport is at most the value after the truth, because both are welfare at the true
    profile and `k` is efficient; integrate.  Deps: 1.2.  Lean:
    `value_update_le_of_subsingleton`, `zeroPaymentMechanism_isBIC`.

1.4 **Individual rationality.** The truthful utility is the interim welfare, which is at least
    its minimum, and with one agent the minimum is the VCG surplus (`card ι - 1 = 0`).
    Deps: 1.2.  Lean: `truthfulUtility_zeroPaymentMechanism`,
    `vcgSurplus_eq_minInterimWelfare_of_subsingleton`, `zeroPaymentMechanism_isIR`.

1.5 **Proposition 5.6 without a bound on the number of agents.** Case split: subsingleton
    (1.1, 1.3, 1.4) or at least two agents (the earlier theorem).  Necessity never used the
    number of agents.  With no agent the VCG surplus is the expected maximal welfare, which is
    `0`, and the zero-payment mechanism applies.  Deps: 1.1–1.4, krishna-perry.md.  Lean:
    `exists_isEfficient_isBIC_isIR_isBudgetBalanced_of_vcgSurplus_nonneg`,
    `…_iff_sum_expectedPayment_nonneg`, `…_iff_vcgSurplus_nonneg`,
    `…_iff_vcgSurplus_nonneg_of_finite`.

## 2. Ties and the agent-by-agent payment bound

What is claimed.  The agent-by-agent form of Proposition 5.5 is proved in the library under
the hypothesis that ties among efficient alternatives almost surely do not affect an agent's
value.  The items below show that the hypothesis cannot be dropped in the two directions in
which the library generalizes the single-object statement: type laws with atoms, and several
alternatives with one-dimensional types.

What this says about the sources, as we read them (the wording of the book and of the
Krishna–Perry paper must be checked against the printed texts before this is quoted). Krishna's
Proposition 5.5 is for the allocation of a single object, and its proof notes that an efficient
mechanism has the VCG allocation rule; with densities two bidders tie with probability zero, so
the proposition is not contradicted, and item 2.6 shows only that it does not extend to value
laws with atoms. Krishna and Perry (Theorem 1) allow several alternatives; they do not assume
that ties have probability zero but assert it as a consequence of densities, and their proof
compares mechanisms with the same efficient rule. Read that way the theorem holds with no
hypothesis on ties (`Environment.expectedPayment_le_generalizedVCG_of_ae_eq`). The assertion
about ties fails for type sets of lower dimension than the set of alternatives, which their
examples use: in item 2.7 the types have continuous positive densities and every profile is a
tie, and the comparison over all efficient rules fails. The observation is elementary and is
not claimed as new. `docs/notes/ties.tex` is a short note with the same content.

2.1 **Payments move with expected values** (`Auctions/Mechanism/Ties.lean`).  For two efficient
    rules `k`, `k'` the generalized VCG payments of agent `i` differ by the difference of the
    agent's expected values.  Deps: krishna-perry.md (expected VCG payment).  Lean:
    `E.expectedPayment_generalizedVCG_sub`.

2.2 **Characterization.** The generalized VCG mechanism of `k` collects the most from agent `i`
    among efficient, incentive compatible, individually rational mechanisms if and only if `k`
    gives `i` the largest expected value among measurable efficient rules.  Deps: 2.1.  Lean:
    `forall_expectedPayment_le_generalizedVCG_iff`.

2.3 **No simultaneous maximizer.** If two efficient rules give some agent different expected
    values, no efficient, incentive compatible, individually rational mechanism maximizes
    every agent's expected payment: such a mechanism would collect at least the VCG payments of
    `k'` from everybody, and at most the VCG surplus in total, hence exactly those payments,
    which are less than those of `k` for agent `i`.  Deps: 2.1.  Lean:
    `not_exists_forall_expectedPayment_le_of_integral_lt`,
    `not_hasUniqueEfficientValue_of_integral_lt`.

2.4 **Every alternative efficient** (`Auctions/Mechanism/Favorite.lean`).  One alternative per
    agent; agent `i` of type `t` values `x` at `t + [x = i]`.  Welfare is `∑ θ + 1` for every
    alternative, so every rule is efficient, for arbitrary type laws.  Interim welfare is
    `s - mean_i + E[max welfare]`, least at `lo i`.  The generalized VCG mechanism of the
    constant rule `x` charges agent `i` exactly `lo i + [x = i]`.  With two agents no mechanism
    maximizes every payment.  Deps: 2.3.  Lean: `Environment.favorite`, `favorite_welfare`,
    `isEfficient_favorite`, `favorite_maxWelfare`, `favorite_interimWelfare`,
    `favorite_minInterimWelfare`, `integral_value_favorite_const`,
    `expectedPayment_generalizedVCG_favorite`, `not_exists_forall_expectedPayment_le_favorite`.

2.5 **The tied auction: set-up** (`Auctions/Examples/TiedAuction.lean`).  Two bidders, one
    object, reports in `[0, 1]`, both values equal to `1` with probability one.  The prior is
    the point mass at `(1, 1)`, so every expectation is a value there.  The rules "highest
    report wins, ties to bidder 0" and "… ties to bidder 1" are measurable and efficient; the
    expected value of bidder `i` is `1` under the rule that favors `i` and `0` under the
    other.  Deps: none.  Lean: `TiedAuction.env`, `favorFirst`, `favorSecond`, `ae_prior_eq`,
    `integral_prior`, `measurable_favorFirst`, `isEfficient_favorFirst` (and `…Second`),
    `integral_value_favorFirst`, `integral_value_favorSecond`.

2.6 **The tied auction: every number** (`Auctions/Examples/TiedAuctionPayments.lean`).
    Maximal welfare is `1` at profiles with a coordinate `1`; expected maximal welfare `1`;
    interim welfare `1` at every type; least interim welfare `1`; VCG surplus `1 + 1 - 1 = 1`.
    The generalized VCG mechanism of the rule favoring bidder 0 collects `(1, 0)`, that of the
    other rule `(0, 1)`.  The explicit witness is the second-price auction with ties to bidder
    0, that is, the VCG mechanism of the first rule with basis `0` (the basis of the
    generalized VCG mechanism is a chosen minimizer of interim welfare, and here every type is
    one): maximal welfare is the larger report, so bidder 0 pays `θ₁` if `θ₁ ≤ θ₀` and `0`
    otherwise, bidder 1 pays `θ₀` if `θ₀ < θ₁` and `0` otherwise; it is efficient, incentive
    compatible in dominant strategies, individually rational (interim welfare is constant, so
    `0` is a minimizer), and collects `(1, 0)`.  So an efficient, incentive compatible,
    individually rational mechanism charges bidder 0 strictly more (`1`) than the generalized
    VCG mechanism of the second rule (`0`), and no mechanism maximizes both payments.
    Deps: 2.3, 2.5.  Lean: `TiedAuction.maxWelfare_eq_one`, `expectedMaxWelfare_env`,
    `interimWelfare_env`, `minInterimWelfare_env`, `vcgSurplus_env`,
    `expectedPayment_generalizedVCG_favorFirst`, `expectedPayment_generalizedVCG_favorSecond`,
    `maxWelfare_env`, `secondPrice`, `payment_secondPrice_zero`, `payment_secondPrice_one`,
    `secondPrice_isIR`, `expectedPayment_secondPrice`,
    `expectedPayment_generalizedVCG_lt_secondPrice`, `exists_expectedPayment_generalizedVCG_lt`,
    `not_exists_forall_expectedPayment_le`, `not_hasUniqueEfficientValue`.

2.7 **Densities do not help with several alternatives.** 2.4 with two agents and uniform
    types: the payments are `1` and `0`.  Deps: 2.4.  Lean: `TiedAuction.favoriteUniform`,
    `expectedPayment_generalizedVCG_favoriteUniform`,
    `exists_expectedPayment_generalizedVCG_lt_favoriteUniform`,
    `not_exists_forall_expectedPayment_le_favoriteUniform`.

## 3. The first-price auction without `v 0 0 = 0` (`Auctions/SymmetricAuction/Unnormalized.lean`)

3.1 **Values without normalization.** `UnnormalizedSignalValue` is `SignalValue` without the
    condition at `(0, 0)`; `u.normalize x y = u x y - u 0 0` is a `SignalValue`.  The
    first-price strategy of `u` is that of `u.normalize` plus `u 0 0`.  Deps: none.  Lean:
    `UnnormalizedSignalValue`, `normalize`, `isStrictMono_normalize`,
    `SymmetricAuction.Unnormalized.firstPriceBid`, `firstPriceBid_zero`.

3.2 **Krishna's formula.** For `0 < x ≤ hi`, `b₁ x = ∫ y in 0..x, u y y dL(y | x)`: the weight
    has total mass one.  Deps: 3.1, affiliation.md (integrating factor).  Lean:
    `Unnormalized.firstPriceBid_eq`.

3.3 **Deviation bound.** The deviation payoff equals that of the normalized value, because
    value and bid move by the same constant.  Deps: 3.1, affiliation.md.  Lean:
    `Unnormalized.firstPriceDev_eq`, `Unnormalized.firstPriceDev_le`.

3.4 **Weak ranking.** Both payments exceed those of the normalized value by
    `u 0 0 * G(x | x)`; both revenues by `u 0 0` times the ex ante probability of winning.
    Deps: 3.1, affiliation.md.  Lean: `firstPricePayment_eq`, `secondPricePayment_eq`,
    `firstPricePayment_le_secondPricePayment`, `firstPriceRevenue_eq`, `secondPriceRevenue_eq`,
    `firstPriceRevenue_le_secondPriceRevenue` (all in `SymmetricAuction.Unnormalized`).

3.5 **Equilibrium.** Raising the value, every rival bid and the own bid by `u 0 0` changes
    neither the win set nor the payoff.  Deps: 3.1, affiliation.md.  Lean:
    `Unnormalized.firstPricePayoff_add`, `Unnormalized.isEquilibrium_firstPrice`.

## 4. Numbers

4.1 **First-best gains with uniform types** (`Auctions/Examples/UniformFirstBest.lean`).
    `tradeRule U U 0` trades iff the value is at least the cost; its gains are
    `E[max (v - c) 0] = ∫₀¹ v² / 2 dv = 1 / 6`; no trade rule gains more; the second best
    `9 / 64` is the fraction `27 / 32`.  Deps: bilateral-trade.md (uniform example).  Lean:
    `BilateralTrade.Uniform.tradeRule_zero_eq_one_iff`, `sub_mul_tradeRule_zero`,
    `integral_max_sub`, `integral_max_sub_prior`, `integral_max_sub_prior_eq`,
    `gains_tradeRule_zero`, `gains_le_one_sixth`, `gains_linearMechanism_div`,
    `gains_le_mul_firstBest`.

4.2 **Efficient provision with uniform values** (`Auctions/Examples/UniformPublicGoodBound.lean`).
    The uniform distribution has variance `1 / 12`; Chebyshev gives probability at least
    `1 - 1 / (12 n (1/2 - c)²)`, which is `74 / 75 > 0.98` for `n = 100`, `c = 1 / 4`.
    Deps: public-good.md (efficient provision).  Lean: `PublicGood.Uniform.integral_sq`,
    `variance_id`, `one_sub_le_provisionProb_thresholdRule`,
    `provisionProb_thresholdRule_hundred`, `provisionProb_thresholdRule_hundred_gt`.

4.3 **Closed forms in the affiliated example** (`Auctions/Examples/AffiliatedClosedForm.lean`;
    density `1 + x y`, value `v x y = x`).  The diagonal rate is
    `(1 + t²) / (t + t³ / 2)`, the logarithmic derivative of `t √(2 + t²)`, so
    `L(y | x) = y √(2 + y²) / (x √(2 + x²))` for `0 < y ≤ x`.  The first-price integrand is
    then `2 y (1 + y²) / √(2 + y²)` divided by `x √(2 + x²)`, with primitive
    `(2/3) (2 + y²)^(3/2) - 2 √(2 + y²)`, which gives
    `b₁ x = x - ((2 + x²)^(3/2) - 2 √2) / (3 x √(2 + x²))` on `(0, 1]` and
    `b₁ 1 = 2 √6 / 9 < 5 / 9`, the second-price payment at the top signal.  The mass of the
    density is `5 / 4`, and the second-price payment times the marginal density is
    `(x² / 2 + x⁴ / 3) / (5 / 4)`, of integral `14 / 75`.  The closed form of the first-price
    revenue (about `0.184`) is not stated.  Deps: affiliation.md (the example).  Lean:
    `SymmetricAuction.Example.diagHazard_eq`, `integral_diagHazard`,
    `exp_neg_integral_diagHazard`, `integral_two_mul_div_sqrt`, `firstPriceBid_eq`,
    `firstPriceBid_one`, `secondPricePayment_one`, `firstPriceBid_one_lt`, `mass_eq`,
    `secondPriceRevenue_eq`.

## 5. Cramton–Gibbons–Klemperer for arbitrary value laws

What is claimed.  The characterization of the partnerships that can be dissolved efficiently
holds for any law of the valuations on `[lo, hi]`, atoms allowed, with the condition written
in the distribution function `F`; with one partner it holds trivially (both sides are true).
The paper's form with integrals against `dG` is not stated.

5.1 **Value laws** (`Auctions/Probability/ValueLaw.lean`).  A probability law with mass one on
    `[lo, hi]`; `F u` is the mass of `(-∞, u]`, monotone, `1` from `hi` on and `0` below `lo`;
    the mean is `hi - ∫ F`.  For independent valuations the probability that those with index
    in a set `s` are at most `u` is `F u ^ |s|`; hence the expected maximum is
    `hi - ∫_lo^hi F^n`, and `hi - ∫_s^hi F^(n-1)` when one valuation is fixed at `s`.  These
    are the proofs of the density case, which never use the density.  Without atoms `F` is
    continuous and `F lo = 0`.  Deps: partnership.md (expected maximum).  Lean: `ValueLaw`,
    `ValueLaw.cdf`, `mean`, `cdf_of_hi_le`, `cdf_of_lt_lo`, `mean_eq_sub_integral_cdf`,
    `pi_law_real_forall_le`, `integral_iSup`, `integral_iSup_update`, `continuous_cdf`,
    `cdf_lo`, `ValueDistribution.toValueLaw`.

5.2 **The environment** (`Auctions/Partnership/General.lean`).  As in the density case:
    maximal welfare is the highest valuation minus the value of the status quo, and giving the
    asset to a partner of highest valuation is a measurable efficient rule.  Deps:
    partnership.md.  Lean: `LawPartnership`, `LawPartnership.env`, `env_maxWelfare`,
    `exists_measurable_isEfficient`.

5.3 **Worst-off valuations.** With `G = F^(n-1)`, call `v ∈ [lo, hi]` worst-off for partner
    `i` if `G ≤ rᵢ` on `[lo, v)` and `rᵢ ≤ G` on `(v, hi]`.  The quantile
    `inf {u ∈ [lo, hi] | rᵢ ≤ G u}` is worst-off (the set contains `hi`), and so is every
    solution of `G v = rᵢ` (monotonicity).  Deps: 5.1.  Lean: `LawPartnership.rivalCdf`,
    `IsWorstOff`, `isWorstOff_of_rivalCdf_eq`, `worstOffValue`, `isWorstOff_worstOffValue`.

5.4 **Interim welfare and its minimum.** For `s ∈ [lo, hi]` the interim welfare of partner `i`
    is `hi - ∫_s^hi G - rᵢ s - (1 - rᵢ) mean`, and the expected maximal welfare is
    `hi - ∫ F^n - mean`.  For a worst-off `v` and any `t`, the difference of interim welfare
    between `t` and `v` is `∫_v^t (G - rᵢ) ≥ 0`: the integrand is nonnegative on `(v, t]` if
    `v ≤ t` and nonpositive on `(t, v)` if `t < v`.  So `v` minimizes interim welfare.
    Deps: 5.1–5.3.  Lean: `interimWelfare_env`, `expectedMaxWelfare_env`,
    `IsWorstOff.isMinOn_interimWelfare`, `IsWorstOff.minInterimWelfare_env`.

5.5 **The surplus and the theorem.** For worst-off valuations `vᵢ` the VCG surplus is
    `∑ i, (hi - vᵢ rᵢ - ∫_{vᵢ}^{hi} G) - (n - 1) (hi - ∫ F^n)` (the mean cancels because
    `∑ (1 - rᵢ) = n - 1`), so the sum does not depend on the choice of the `vᵢ`, and by
    Proposition 5.6 for any number of agents (1.5) an efficient, incentive compatible,
    individually rational, budget balanced mechanism exists if and only if the sum is
    nonnegative.  Deps: 1.5, 5.2, 5.4.  Lean: `cdfSurplusAt`, `cdfSurplus`,
    `vcgSurplus_env_of_isWorstOff`, `vcgSurplus_env`, `cdfSurplusAt_eq_cdfSurplus`,
    `exists_mechanism_iff`, `exists_mechanism_iff_of_isWorstOff`.

5.6 **Without atoms** (`Auctions/Partnership/Atomless.lean`).  `G` is continuous, `G lo = 0`
    (at least two partners) and `G hi = 1`; letting `u` decrease to the quantile `v` gives
    `rᵢ ≤ G v`, letting `u` increase to it gives `G v ≤ rᵢ`.  So `G vᵢ = rᵢ` has a solution
    and the theorem reads as in the paper, without a density.  Deps: 5.1, 5.3, 5.5.  Lean:
    `LawPartnership.rivalCdf_worstOffValue`, `exists_rivalCdf_eq`,
    `exists_mechanism_iff_of_rivalCdf_eq`.

5.7 **The density case is an instance.** A partnership with a density has the same
    environment, and the sum at its worst-off valuations is the Cramton–Gibbons–Klemperer sum
    by its expression in distribution functions.  Deps: partnership.md, 5.5.  Lean:
    `Partnership.toLawPartnership`, `toLawPartnership_env`, `cdfSurplusAt_toLawPartnership`,
    `cdfSurplus_toLawPartnership`.
