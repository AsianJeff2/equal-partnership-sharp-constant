# Blueprint: the free-rider theorem for public goods

Sources: G. J. Mailath and A. Postlewaite, *Asymmetric information bargaining problems with many
agents*, Review of Economic Studies 57 (1990).  R. Rob, *Pollution claim settlements under
private information*, Journal of Economic Theory 47 (1989), obtains an analogous inefficiency
result for the settlement of pollution claims, about the profit-maximizing contract of a firm
that must compensate residents; a change of sign turns his setting into the public-good setting
below (values are negative there, which the setting allows).  The fixed-`n` revenue inequality
is the public-good case of the virtual-surplus identity of Myerson (1981) and of Myerson and
Satterthwaite (1983).  The limit result is the first part of Theorem 2 of Mailath and
Postlewaite (p. 357), for continuous densities.  Items 1 to 11 prove it under a bound on the
variances of the virtual values; items 12 to 22 (Part II) prove it as printed (conditions (ii)
and (iv), the supremum `r(n)`), with the second part of Theorem 2 for different distributions,
the first part of the Corollary (p. 358) on per-capita subsidies, and Rob's Theorems 2 and 3
(pp. 322-324) for a profit per resident between the mean and the highest damage.  The first
part of Theorem 2 also holds for densities that are not continuous: `Auctions/PublicGood/General`
repeats items 5, 7, 8 and 9 for an abstract hazard term and proves
`General.tendsto_maxProvisionProb_zero_of_le_pdf` (measurable densities bounded below) and
`General.tendsto_maxProvisionProb_zero_of_smul_volume_le` (laws that dominate `κ` times
Lebesgue measure, atoms allowed); those modules are not written out in this blueprint.  Not
covered: the second part of Theorem 2 and the first part of the Corollary for densities that
are not continuous, the second part of the Corollary, Rob's theorems for a profit per
resident at most the mean damage, and his Theorems 1 and 4.  Both papers were checked in the
original.

Status: every statement of items 1 to 22 is proved in Lean, with no `sorry`.  The headline
theorems (`PG.sum_expectedPayment_le_virtualSurplus`, `PG.provisionProb_le`,
`PG.provisionProb_le_perCapita`, `PG.tendsto_provisionProb_zero`,
`PG.tendsto_provisionProb_zero_of_variance_le`, in 11 `PG.Uniform.provisionProb_le`, and in
Part II, where `ST.` stands for `Settlement.`, `VD.variance_virtualValue_one_le_of_le_pdf`,
`PG.tendsto_maxProvisionProb_zero_of_lt_pdf`,
`PG.tendsto_provisionProb_thresholdRule_of_variance_le`,
`PG.tendsto_measureReal_sum_gt_of_lt_pdf`, `PG.frequently_lt_subsidy_of_not_tendsto`,
`ST.buildProb_le_perCapita`, `ST.tendsto_buildProb_zero`, `ST.tendsto_cond_virtualRule_zero`,
`ST.tendsto_setIntegral_alloc_div_zero`, `ST.abs_gains_div_potentialGains_le_perCapita`,
`ST.tendsto_gains_div_potentialGains_zero`) depend only on the three standard axioms
(`AxiomAudit.lean`).  The informal proof of each lemma is also in its docstring.

The proof uses no derivatives, no almost-everywhere incentive statements, no square roots and
no Hölder inequality: the envelope formula holds at every type (bilateral-trade blueprint,
Section 3), one conditioning step turns expected information rents into expectations over
profiles, the virtual value has mean equal to the lowest value, and the bound follows from the
pointwise inequality `2 D ρ Z ≤ D² ρ + Z²` and the variance of a sum of independent variables.

Notation. Lean names are relative to the namespace `Auctions`; `PG.` stands for `PublicGood.`,
`VD.` for `ValueDistribution.`, `E.` for `Environment.`, `M.` for `Mechanism.`, `MT.` for the
root namespace `MeasureTheory`, `PT.` for the root namespace `ProbabilityTheory`.  "Deps" lists
the earlier items a proof uses; KP refers to [krishna-perry.md](krishna-perry.md), BT to
[bilateral-trade.md](bilateral-trade.md).

## 0. Setting

- **Agents and values.** Agents `i : ι` (a finite type; `Fin n` in the limit theorem).  A family
  `F : ι → ValueDistribution` (continuous positive density on an interval): the value `θ i` of
  agent `i` has law `(F i).law` on `[(F i).lo, (F i).hi]`, independently across agents.  The
  identically distributed case is the constant family `fun _ : Fin n => F`.
- **Environment.** `PG.env F : Environment ι unitInterval`: an alternative is a probability
  `x ∈ [0, 1]` of providing the good, worth `x * t` to an agent of value `t`.  A *provision
  rule* is `ρ : (ι → ℝ) → unitInterval`; randomized rules are allowed.
- **Mechanisms.** `Mechanism (PG.env F)` (KP Section 0): `alloc` is the provision rule,
  `payment i θ` is what agent `i` pays, the utility of an agent of value `t` is
  `ρ θ * t - payment i θ`.  Payments are measurable and integrable for the prior, also with
  the agent's own report frozen at any type of its interval (the library's `Mechanism` fields);
  they need not be bounded, and they may be collected whether or not the good is provided.
  This regularity is implicit in the sources, where interim expected payments are assumed to
  exist.  Incentive
  compatibility `M.IsBIC` and interim individual rationality `M.IsIR` (both at every type of
  the interval, outside option `0`) are the library's notions, unchanged.
- **Cost and budget.** The cost `C` of the good is not part of the environment.
  `PG.CoversCost M C` says `C * E[ρ] ≤ ∑ i, E[payment i]`: expected payments cover the expected
  cost (ex ante budget balance; the cost is incurred with probability `ρ θ`).  It is implied by
  covering the cost at every profile (1.4).  The library's `M.IsBudgetBalanced` (payments sum to
  zero) is a different notion and is not used.
- **Probabilities.** `PG.provisionProb F ρ = E[ρ θ]`; the interim provision probability of
  agent `i` at the report `s` is the library's `E.interimSlope ρ i s`.
- **Virtual values.** `ψ i = (F i).virtualValue 1`, that is `ψ i v = v - (1 - F i v) / f i v`
  (BT Section 0; the hazard term is clamped to the interval, so `ψ i` is continuous on `ℝ`).
  `PG.virtualSurplus F ρ = E[ρ θ * ∑ i, ψ i (θ i)]`.
- **Centred sum.** `PG.centredVirtualSum F θ = ∑ i, (ψ i (θ i) - (F i).lo)`, written `Z`.
- **Efficient benchmark.** `PG.thresholdRule C θ = 1` if `C ≤ ∑ i, θ i`, else `0`.

## 1. Public goods: setup (`PublicGood/Basic.lean`)

1.1 **Setup.**  Values `x * t`, welfare `x * ∑ i, θ i`, the type box, the prior is the product
    of the laws, utilities `ρ θ * t - payment`.  Deps: none.  Lean: `PG.env_lo`,
    `PG.env_hi`, `PG.env_μ`, `PG.env_q`, `PG.env_c`, `PG.typeSet_eq`, `PG.mem_typeBox_iff`,
    `PG.value_eq`, `PG.prior_eq`, `PG.welfare_eq`, `PG.utility_eq`, `PG.interimSlope_eq`.

1.2 **Probabilities lie in `[0, 1]`**, with no measurability assumption.  Deps: none.
    Lean: `PG.provisionProb_nonneg`, `PG.provisionProb_le_one`,
    `PG.provisionProb_const`, `PG.interimSlope_nonneg`,
    `PG.interimSlope_le_one`.

1.3 **Integrability.**  A measurable provision rule is integrable for the prior, and so is its
    product with a measurable weight that is bounded on the type box, in particular with a
    function of one agent's value that is bounded on the agent's interval.  Deps: KP 2.2.
    Lean: `PG.measurable_coe_comp`, `PG.integrable_coe`, `PG.integrable_coe_mul`,
    `PG.integrable_coe_mul_apply`.

1.4 **Budget constraint.**  Covering a cost implies covering every smaller cost; covering the
    realized expected cost `C * ρ θ` at every profile of the type box implies covering it ex
    ante.  Deps: 1.2, 1.3.  Lean: `PG.coversCost_iff`, `PG.CoversCost.mono`,
    `PG.coversCost_of_forall_le`.

## 2. Constant mechanisms (`PublicGood/Constant.lean`)

2.1 **Constant mechanisms.**  `PG.constantMechanism F x d` provides with probability `x` and
    charges agent `i` the amount `d i`.  Interim utility `x * t - d i` whatever the report;
    incentive compatible; individually rational if `d i ≤ x * (F i).lo`; expected payment
    `d i`; provision probability `x`; covers `C` iff `C * x ≤ ∑ i, d i`.  Deps: 1.1.
    Lean: `PG.interimUtility_constantMechanism`, `PG.truthfulUtility_constantMechanism`,
    `PG.isBIC_constantMechanism`, `PG.isIR_constantMechanism`,
    `PG.expectedPayment_constantMechanism`, `PG.provisionProb_constantMechanism`,
    `PG.coversCost_constantMechanism_iff`.

2.2 **The hypotheses are satisfiable.**  Never providing the good (`PG.nullMechanism F`) is
    incentive compatible, individually rational and covers every cost.  Deps: 2.1.
    Lean: `PG.isBIC_nullMechanism`, `PG.isIR_nullMechanism`,
    `PG.coversCost_nullMechanism`, `PG.provisionProb_nullMechanism`,
    `PG.exists_isBIC_isIR_coversCost`.

2.3 **The cost must exceed the sum of the lowest values.**  If `C ≤ ∑ i, (F i).lo`, always
    providing the good and charging every agent the lowest value is incentive compatible,
    individually rational, covers `C`, and provides with probability one.  Deps: 2.1.
    Lean: `PG.exists_isBIC_isIR_coversCost_provisionProb_eq_one`.

## 3. Moments of the virtual value (`Probability/VirtualMoments.lean`)

3.1 **Bounds.**  The upper hazard term is bounded on `ℝ` (continuous, and every value is
    attained on the compact interval); the virtual value `v - α * upperHazard v` is bounded on
    the interval.  Deps: BT 2.3.  Lean: `VD.exists_abs_upperHazard_le`,
    `VD.exists_abs_virtualValue_le`, `VD.measurable_virtualValue`.

3.2 **Moments.**  The valuation, the upper hazard term and the virtual value are integrable for
    the law; the valuation and the virtual value are in every `L^p`.  Deps: 3.1.
    Lean: `VD.memLp_id_law`, `VD.integrable_id_law`, `VD.integrable_upperHazard`,
    `VD.memLp_virtualValue`, `VD.integrable_virtualValue`.

3.3 **The expected hazard term.**  `E[(1 - F v) / f v] = ∫_lo^hi (1 - F) = E[v] - lo`.
    Deps: BT 2.5, the mean through the distribution function
    (`VD.mean_eq_sub_integral_cdf`).  Lean: `VD.integral_upperHazard`.

3.4 **The expected virtual value is the lowest value.**
    `E[v - α (1 - F v) / f v] = E[v] - α (E[v] - lo)`; at `α = 1`, `E[ψ] = lo`; so `ψ - lo` has
    mean zero and is square integrable.  Deps: 3.2, 3.3.  Lean: `VD.integral_virtualValue`,
    `VD.integral_virtualValue_one`,
    `VD.integral_virtualValue_one_sub_lo`, `VD.memLp_virtualValue_one_sub_lo`.

3.5 **Variance.**  `Var[ψ] = E[(ψ - lo)²]`.  Deps: 3.4.  Lean: `VD.variance_virtualValue_one`.

## 4. Conditioning on the own type (`Mechanism/OwnType.lean`)

4.1 **The weight leaves the interim expectation.**  In any environment, for every allocation
    rule `k`, agent `i`, function `h` and type `s`: the interim expectation at `s` of
    `q_i(k θ) * h(θ i)` is `interimSlope k i s * h s`.  No measurability.  Deps: KP 1.2.
    Lean: `E.interim_q_mul_apply`.

4.2 **Tower identity.**  For measurable `k` and `h` integrable for the law of agent `i`'s type:
    `θ ↦ q_i(k θ) * h(θ i)` is integrable for the prior and
    `E[q_i(k θ) * h(θ i)] = ∫ interimSlope k i s * h s dμ_i(s)`.  Deps: 4.1, tower property
    (KP 1.3).  Lean: `E.integrable_q_mul_apply`, `E.integral_q_mul_apply`.

## 5. The revenue identity (`PublicGood/Revenue.lean`)

5.1 **Expected information rents.**  For a measurable provision rule and every agent `i`:
    `∫_lo^hi Q_i(s) (1 - F_i(s)) ds = E[ρ θ * upperHazard_i(θ i)]`, with `Q_i` the interim
    provision probability.  Deps: BT 2.5, 3.2, 4.2.
    Lean: `PG.integral_interimSlope_mul_survival`.

5.2 **Splitting the virtual value.**
    `E[ρ θ * ψ_i(θ i)] = E[ρ θ * θ i] - E[ρ θ * upperHazard_i(θ i)]`, and
    `∑ i, E[ρ θ * ψ_i(θ i)] = virtualSurplus ρ`.  Deps: 1.3, 3.1.
    Lean: `PG.integral_coe_mul_virtualValue`, `PG.sum_integral_coe_mul_virtualValue`.

5.3 **Expected utilities.**  For every mechanism, `E[U_i] = E[ρ θ * θ i] - E[payment i]`.  Under
    incentive compatibility, `E[U_i] = U_i(lo_i) + E[ρ θ * upperHazard_i(θ i)]`.
    Deps: KP 2.4 (`M.integral_truthfulUtility`), BT 3.3
    (`M.IsBIC.integral_truthfulUtility_eq_lo`), BT 2.2 (`VD.law_real_Ici`), 5.1.
    Lean: `PG.integral_truthfulUtility_eq`, `PG.integral_truthfulUtility_eq_lo`.

5.4 **Revenue identity, agent by agent.**  Under incentive compatibility,
    `E[payment i] = E[ρ θ * ψ_i(θ i)] - U_i(lo_i)`.  Deps: 5.2, 5.3.
    Lean: `PG.expectedPayment_eq`.

5.5 **Revenue identity.**  Under incentive compatibility,
    `∑ i, E[payment i] + ∑ i, U_i(lo_i) = virtualSurplus ρ`.  Deps: 5.2, 5.4.
    Lean: `PG.sum_expectedPayment_add`.

5.6 **Headline (a).**  An incentive compatible, individually rational mechanism has
    `∑ i, E[payment i] ≤ virtualSurplus ρ`; only `0 ≤ U_i(lo_i)` is used; equality holds when
    `U_i(lo_i) = 0` for every `i`.  Deps: 5.5.  Lean:
    `PG.sum_expectedPayment_le_virtualSurplus_of_nonneg`,
    `PG.sum_expectedPayment_le_virtualSurplus`, `PG.sum_expectedPayment_eq_virtualSurplus`.

## 6. Second moments (`MeasureTheory/SecondMoment.lean`)

6.1 **A weight against a square-integrable variable.**  For a measure `μ`, `ρ` with values in
    `[0, 1]`, and `ρ`, `ρ Z`, `Z²` integrable: if `D > 0` and `D ∫ρ ≤ ∫ρZ` then
    `∫ρ ≤ ∫Z² / D²`.  Pointwise `2 D ρ Z ≤ D² ρ + Z²` from `(D ρ - Z)² ≥ 0` and `ρ² ≤ ρ`.
    Deps: none.  Lean: `MT.integral_le_integral_sq_div_sq`.

6.2 **Cauchy-Schwarz for a weight.**  Under the same assumptions `(∫ρZ)² ≤ ∫ρ ∫Z²` (the
    discriminant of the quadratic in `D`).  Not needed for the headline.  Deps: none.
    Lean: `MT.sq_integral_mul_le_integral_mul_integral_sq`.

6.3 **Sums of functions of independent coordinates.**  On a finite product of probability
    spaces: a function of one coordinate is integrable when it is for the law of the coordinate;
    `E[∑ i, X_i(θ i)] = ∑ i, E[X_i]`; the sum is in `L²` when every `X_i` is;
    `Var[∑ i, X_i(θ i)] = ∑ i, Var[X_i]` (mathlib's `variance_sum_pi`, written pointwise).
    Deps: none.  Lean: `MT.integrable_comp_eval_pi`, `MT.integral_sum_comp_eval_pi`,
    `MT.memLp_sum_comp_eval_pi`, `PT.variance_sum_comp_eval_pi`.

6.4 **Second moment of a sum of independent centred variables.**  If every `X_i` is in `L²`
    with mean zero then `E[(∑ i, X_i(θ i))²] = ∑ i, E[X_i²]`.  Deps: 6.3.
    Lean: `MT.integral_sq_sum_comp_eval_pi`.

6.5 **Chebyshev below the mean.**  For a finite measure `μ`, `X` in `L²` and `a < ∫X`:
    `μ{X < a} ≤ Var[X] / (∫X - a)²` as real numbers (mathlib's Chebyshev inequality on the
    larger event `{∫X - a ≤ |X - ∫X|}`).  Used only by the efficient benchmark.  Deps: none.
    Lean: `PT.measureReal_lt_le_variance_div_sq`.

## 7. The centred sum (`PublicGood/Centred.lean`)

7.1 **Decomposition.**  `∑ i, ψ_i(θ i) = ∑ i, lo_i + Z θ`; `Z` is measurable.  Deps: none.
    Lean: `PG.centredVirtualSum_def`, `PG.sum_virtualValue_eq`,
    `PG.measurable_centredVirtualSum`.

7.2 **Bounds.**  `Z` is bounded on the type box; `Z²` and `ρ Z` (for measurable `ρ`) are
    integrable for the prior.  Deps: 3.1, 1.3.  Lean: `PG.exists_abs_centredVirtualSum_le`,
    `PG.integrable_sq_centredVirtualSum`, `PG.integrable_coe_mul_centredVirtualSum`.

7.3 **Second moment.**  `E[Z²] = ∑ i, Var[ψ_i]`.  Deps: 6.4, 3.4, 3.5.
    Lean: `PG.integral_sq_centredVirtualSum`.

7.4 **The virtual surplus, centred.**  For measurable `ρ`:
    `virtualSurplus ρ = (∑ i, lo_i) * E[ρ] + E[ρ Z]`.  Deps: 7.1, 7.2, 1.3.
    Lean: `PG.virtualSurplus_eq_add`.

7.5 **Cauchy-Schwarz form.**  `E[ρ Z]² ≤ E[ρ] * ∑ i, Var[ψ_i]`.  Not needed for the headline.
    Deps: 6.2, 7.2, 7.3.  Lean: `PG.sq_integral_coe_mul_centredVirtualSum_le`.

## 8. The bound (`PublicGood/Bound.lean`)

8.1 **From the virtual surplus to the centred sum.**  If `C * E[ρ] ≤ virtualSurplus ρ` then
    `(C - ∑ i, lo_i) * E[ρ] ≤ E[ρ Z]`.  Deps: 7.4.  Lean:
    `PG.sub_mul_provisionProb_le`.

8.2 **The bound for a provision rule.**  For measurable `ρ` with `C * E[ρ] ≤ virtualSurplus ρ`
    and `∑ i, lo_i < C`: `E[ρ] ≤ (∑ i, Var[ψ_i]) / (C - ∑ i, lo_i)²`.  Deps: 6.1, 7.2, 7.3, 8.1.
    Lean: `PG.provisionProb_le_of_le_virtualSurplus`.

8.3 **Headline (b), general cost.**  If `M` is incentive compatible and individually rational,
    covers the cost `C`, and `∑ i, lo_i < C`, then
    `E[ρ] ≤ (∑ i, Var[ψ_i]) / (C - ∑ i, lo_i)²`.  Only `0 ≤ U_i(lo_i)` is used.
    Deps: 5.6, 8.2.  Lean: `PG.provisionProb_le_of_nonneg`,
    `PG.provisionProb_le`.

8.4 **Identically distributed values, general cost.**  For `n` agents with distribution `F` and
    `n * F.lo < C`: `E[ρ] ≤ n Var[ψ] / (C - n F.lo)²`.  No assumption on `n`.  Deps: 8.3.
    Lean: `PG.provisionProb_le_iid`.

8.5 **Headline (b), per-capita cost.**  For `n ≥ 1` agents with distribution `F`, cost
    `C = n c` with `c > F.lo`: `E[ρ] ≤ Var[ψ] / (n (c - F.lo)²)`.  Deps: 8.4.
    Lean: `PG.provisionProb_le_perCapita`.

8.6 **Different distributions, bound in the number of agents.**  For a nonempty finite set of
    `N` agents: if `Var[ψ_i] ≤ V` for every `i`, `δ > 0` and `N δ ≤ C - ∑ i, lo_i`, then
    `E[ρ] ≤ V / (N δ²)`.  Indeed `∑ i, Var[ψ_i] ≤ N V` and `(N δ)² ≤ (C - ∑ i, lo_i)²`.
    Deps: 8.3.  Lean: `PG.provisionProb_le_of_variance_le`.

## 9. The limit (`PublicGood/Limit.lean`)

9.1 **Triangular array, eventual form.**  For each `n` let `F n i`, `i < n`, be the
    distributions of `n` agents, `C n` a cost and `M n` a mechanism.  If, for all large `n`,
    `M n` is incentive compatible, individually rational and covers `C n`, `Var[ψ_{n,i}] ≤ V`
    for every `i`, and `n δ ≤ C n - ∑ i, lo_{n,i}` with `δ > 0`, then `E[ρ_n] → 0`: for large
    `n`, `0 ≤ E[ρ_n] ≤ V / δ² / n`.  Deps: 8.6, 1.2.
    Lean: `PG.tendsto_provisionProb_zero_of_variance_le_of_eventually`.

9.2 **Headline (c), different distributions.**  The same with the hypotheses on the mechanisms
    and the variances at every `n` (the gap `n δ ≤ C n - ∑ i, lo_{n,i}` still for large `n`
    only, which is what `C n / n → c*` with `c*` above the limit of the average lowest value
    gives).  Deps: 9.1.  Lean: `PG.tendsto_provisionProb_zero_of_variance_le`.

9.3 **Identically distributed values, eventual form.**  If `F.lo < c` and, for all large `n`,
    the mechanism `M n` for `n` agents with distribution `F` is incentive compatible,
    individually rational and covers `n c`, then `E[ρ_n] → 0`.  This is 9.1 with
    `V = Var[ψ]`, `δ = c - F.lo`, `C n = n c`.  Deps: 9.1.  Lean:
    `PG.tendsto_provisionProb_zero_of_eventually`.

9.4 **Headline (c).**  The same with the hypotheses at every `n`.  Nothing is assumed about the
    mean value, so `c < F.mean` is covered.  Deps: 9.3.  Lean:
    `PG.tendsto_provisionProb_zero`.

## 10. The efficient benchmark (`PublicGood/Efficient.lean`; nothing above depends on it)

10.1 **The threshold rule** is measurable, maximizes the surplus `x * (∑ i, θ i - C)` at every
     profile, and its provision probability is the probability that `C ≤ ∑ i, θ i`.
     Deps: none.  Lean: `PG.thresholdRule_of_le`, `PG.thresholdRule_of_lt`,
     `PG.measurable_thresholdRule`, `PG.mul_sub_le_thresholdRule_mul_sub`,
     `PG.provisionProb_thresholdRule`.

10.2 **Mean and variance of the sum of `n` values.**  `E[∑ θ i] = n F.mean`,
     `Var[∑ θ i] = n Var[v]`.  Deps: 6.3, 3.2.  Lean: `PG.integral_sum_iid`,
     `PG.variance_sum_iid`.

10.3 **Chebyshev.**  For `n ≥ 1` and `c < F.mean`:
     `P(∑ θ i < n c) ≤ Var[v] / (n (F.mean - c)²)`, hence
     `P(n c ≤ ∑ θ i) ≥ 1 - Var[v] / (n (F.mean - c)²)`.  Deps: 10.2, 6.3, 6.5.
     Lean: `PG.measureReal_sum_lt_le`, `PG.one_sub_le_measureReal_sum_ge`.

10.4 **Efficient provision has probability tending to one** when `c < F.mean`.  Deps: 10.1,
     10.3.  Lean: `PG.tendsto_measureReal_sum_ge`, `PG.tendsto_provisionProb_thresholdRule`.

## 11. Uniform values (`Examples/UniformPublicGood.lean`)

11.1 **Virtual value, mean, variance.**  For `U` uniform on `[0, 1]`: `ψ v = 2v - 1` on the
     interval, `E[ψ] = 0`, `E[v] = 1/2`, `∫_0^1 (2u - 1)² du = 1/3`, `Var[ψ] = 1/3`.
     Deps: 3.4, 3.5.  Lean: `PG.Uniform.virtualValue_one_eq`, `PG.Uniform.mean_eq`,
     `PG.Uniform.integral_sq_two_mul_sub_one`, `PG.Uniform.variance_virtualValue_one`.

11.2 **Headline (d).**  For `n ≥ 1`, `c > 0`: every incentive compatible, individually rational
     mechanism that covers `n c` has `E[ρ] ≤ 1 / (3 n c²)`; hence `E[ρ_n] → 0` for every
     `c > 0`, while for `c < 1/2` the threshold rule provides with probability tending to one.
     Deps: 8.5, 9.4, 10.4, 11.1.  Lean: `PG.Uniform.provisionProb_le`,
     `PG.Uniform.tendsto_provisionProb_zero`,
     `PG.Uniform.tendsto_provisionProb_thresholdRule`.

11.3 **Satisfiability.**  For every `n` and `c` some mechanism for uniform values is incentive
     compatible, individually rational and covers `n c`.  Deps: 2.2.  Lean: `example`s in the
     file, including the numbers `n = 100`, `c = 1/4`, bound `4/75`.

# Part II. The printed statements, and Rob's settlement model

Additional notation: `ST.` stands for `Settlement.`; `κ` is a lower bound for the densities;
`(F i).mean` is the mean value.  In items 18 to 22 the types are the damages `x i` of the
residents, with distributions `G i`; `x̄ = G.hi`, `x̲ = G.lo`, `μ = G.mean`,
`σ² = Var[x]`, `τ² = Var[G.virtualCost 1]`, where `G.virtualCost 1 x = x + G x / g x`.
Every statement is for continuous densities (`ValueDistribution`); for densities that are not
continuous, see the note on what remains from the printed Theorem 2 at the end.

## 12. Densities bounded below (`Probability/DensityBound.lean`)

Hypothesis throughout: `0 < κ` and `κ ≤ F.pdf v` for all `v ∈ [F.lo, F.hi]` (condition (ii) of
Mailath and Postlewaite, non-strict).

12.1 **Growth of the distribution function.**  `κ (v - F.lo) ≤ F v` on the interval.  Proof:
     integrate `κ ≤ f` from `F.lo` to `v`.  Deps: none.  Lean: `VD.mul_sub_lo_le_cdf`.

12.2 **Length of the interval.**  `F.hi - F.lo ≤ 1 / κ`.  Proof: 12.1 at `v = F.hi`, where
     `F = 1`.  Deps: 12.1.  Lean: `VD.hi_sub_lo_le_of_le_pdf`.

12.3 **The virtual value is within `1 / κ` of the lowest value.**  On the interval,
     `-(1 - F v) / κ ≤ ψ v - F.lo ≤ F v / κ`, so `|ψ v - F.lo| ≤ 1 / κ`.  Proof: 12.1 and
     `0 ≤ (1 - F v) / f v ≤ (1 - F v) / κ`.  Deps: 12.1.  Lean:
     `VD.abs_virtualValue_one_sub_lo_le`.

12.4 **The variance bound.**  `Var[ψ] ≤ 1 / κ²`.  Proof: `Var[ψ] = E[(ψ - F.lo)²]` (3.5) and
     12.3.  Deps: 3.5, 12.3.  Lean: `VD.variance_virtualValue_one_le_of_le_pdf`.

12.5 **The variance of the value.**  `Var[v] ≤ ((F.hi - F.lo) / 2)²` (Popoviciu, from mathlib),
     hence `Var[v] ≤ 1 / (4 κ²)`.  Deps: 12.2.  Lean: `VD.variance_id_le`,
     `VD.variance_id_le_of_le_pdf`.

## 13. Theorem 2 as printed, first part (`PublicGood/MailathPostlewaite.lean`)

13.1 **The bound for one economy.**  `[Nonempty ι]`; `M` incentive compatible, individually
     rational, covering `C`; densities at least `κ`; `card ι * ε ≤ C - ∑ i, lo_i`, `ε > 0`.
     Then `E[ρ] ≤ 1 / κ² / (card ι * ε²)`.  Deps: 8.6, 12.4.  Lean:
     `PG.provisionProb_le_of_le_pdf`.

13.2 **The maximum provision probability.**  `PG.feasibleProvisionProbs F C` is the set of
     `E[ρ]` over incentive compatible, individually rational mechanisms covering `C`;
     `PG.maxProvisionProb F C` is its supremum, the analogue of the `r(n)` of the paper over a
     class of mechanisms that contains the paper's (payments may be negative or collected
     without provision; the paper's taxes are nonnegative and paid only on provision), so
     `r → 0` here implies the printed statement.  The set contains `0`
     (2.2) and lies in `[0, 1]` (1.1), so the supremum is attained as a least upper bound:
     `E[ρ] ≤ r` for feasible `M`; `r ≤ b` if `E[ρ] ≤ b` for every feasible `M`; `0 ≤ r ≤ 1`;
     `r` is nonincreasing in `C` (1.3); `r = 1` if `C ≤ ∑ i, lo_i` (2.3).  Deps: 1.1, 1.3, 2.2,
     2.3.  Lean: `PG.zero_mem_feasibleProvisionProbs`,
     `PG.feasibleProvisionProbs_subset_Icc`, `PG.bddAbove_feasibleProvisionProbs`,
     `PG.le_maxProvisionProb`, `PG.maxProvisionProb_le`, `PG.maxProvisionProb_nonneg`,
     `PG.maxProvisionProb_le_one`, `PG.maxProvisionProb_anti`,
     `PG.maxProvisionProb_eq_one`.

13.3 **The bound on the maximum.**  Under the hypotheses of 13.1 on `F`, `C`, `κ`, `ε`:
     `r ≤ 1 / κ² / (card ι * ε²)`.  Deps: 13.1, 13.2.  Lean:
     `PG.maxProvisionProb_le_of_le_pdf`.

13.4 **The limit along a sequence of mechanisms.**  Triangular array `F n i` with densities at
     least `κ`; eventually `∑ i, lo_i + n ε ≤ C n`.  Then `E[ρ_n] → 0` for incentive
     compatible, individually rational `M n` covering `C n`.  Deps: 9.2, 12.4.  Lean:
     `PG.tendsto_provisionProb_zero_of_le_pdf`.

13.5 **Headline (e): Theorem 2, first part, as printed.**  If `κ < f_i^n` on the intervals
     (ii) and `∑ i, lo_i + n ε < C n` (iv) for all `i` and all `n ≥ 1`, then `r(n) → 0`.  (The
     Lean hypothesis is `∀ n, 0 < n → …`: at `n = 0` condition (iv) would read `0 < C 0` and
     (v) of 16.3 would read `C 0 < 0`, so the two parts could not hold for one sequence of
     costs.)  Conditions (i)
     and (iii), nonnegative values and nonnegative taxes are not assumed.  The non-strict,
     eventual form comes first.  Proof: squeeze between `0` and `1 / κ² / ε² / n` (13.3).
     Deps: 13.2, 13.3.  Lean: `PG.tendsto_maxProvisionProb_zero_of_le_pdf`,
     `PG.tendsto_maxProvisionProb_zero_of_lt_pdf` (from the former).

## 14. Per-capita subsidies (`PublicGood/Subsidy.lean`)

A subsidy `s n` per agent, paid on provision, replaces the cost `C n` by `C n - n s n`.

14.1 **The subsidised gap.**  If eventually `s n + δ ≤ (C n - ∑ i, lo_i) / n`, then eventually
     `∑ i, lo_i + n δ ≤ C n - n s n`.  Deps: none.  Lean:
     `PG.eventually_sum_lo_add_le_sub_subsidy`.

14.2 **Provision vanishes when the subsidy stays below the gap.**  Densities at least `κ`,
     `δ > 0`, the hypothesis of 14.1: `E[ρ_n] → 0` for mechanisms covering `C n - n s n`, and
     `r*(n, s n) → 0`.  Deps: 13.4, 13.5, 14.1.  Lean: `PG.tendsto_provisionProb_zero_of_subsidy`,
     `PG.tendsto_maxProvisionProb_zero_of_subsidy`.

14.3 **Headline (f): the Corollary, first part.**  If `r*(n, s n)` does not tend to zero, then
     for every `δ > 0`, frequently `(C n - ∑ i, lo_i) / n - δ < s n`.  This is the printed
     `lim sup (s n - (C n - ∑ lo_i) / n) ≥ 0` read in the extended reals, without a `limsup`;
     it implies the inequality for mathlib's real `limsup`, not conversely.  Deps: 14.2.  Lean:
     `PG.frequently_lt_subsidy_of_not_tendsto`.

## 15. One-sided Chebyshev bounds (`MeasureTheory/Chebyshev.lean`)

15.1 **Closed events.**  For square-integrable `X` on a finite measure space:
     `μ{X ≤ a} ≤ Var[X] / (E X - a)²` if `a < E X`, and `μ{a ≤ X} ≤ Var[X] / (a - E X)²` if
     `E X < a`.  Deps: none.  Lean: `PT.measureReal_le_le_variance_div_sq`,
     `PT.measureReal_ge_le_variance_div_sq`.

15.2 **Sums of independent variables with bounded variances.**  Under a product of probability
     measures, `[Nonempty ι]`, `Var[Y i] ≤ s`, `δ > 0`: if `card ι * δ ≤ ∑ i, E[Y i] - a` then
     `P(∑ i, Y i ≤ a) ≤ s / (card ι * δ²)`; if `card ι * δ ≤ a - ∑ i, E[Y i]` then
     `P(a ≤ ∑ i, Y i) ≤ s / (card ι * δ²)`.  Deps: 6.3, 15.1.  Lean:
     `PT.sum_variance_div_sq_le`, `PT.measureReal_sum_le_le_of_variance_le`,
     `PT.measureReal_sum_ge_le_of_variance_le`.

## 16. Efficient provision, different distributions (`PublicGood/EfficientHeterogeneous.lean`)

16.1 **The bounds for one economy.**  `[Nonempty ι]`, `Var[v_i] ≤ s`, `δ > 0`,
     `card ι * δ ≤ ∑ i, mean_i - C`.  Then `P(∑ i, θ i ≤ C) ≤ s / (card ι * δ²)`,
     `P(C < ∑ i, θ i) ≥ 1 - s / (card ι * δ²)`, and the same lower bound for the provision
     probability of the threshold rule, which is at least `P(C < ∑ i, θ i)`.  Deps: 10.1, 15.2.
     Lean: `PG.measureReal_sum_le_le`, `PG.one_sub_le_measureReal_sum_gt`,
     `PG.measureReal_sum_gt_le_provisionProb_thresholdRule`,
     `PG.one_sub_le_provisionProb_thresholdRule_of_variance_le` (from the others).

16.2 **Headline (g): the limit under a variance bound.**  Triangular array with
     `Var[v_i^n] ≤ s`; eventually `C n + n δ ≤ ∑ i, mean_i`.  Then `P(C n < ∑ i, θ i) → 1` and
     the threshold rule provides with probability tending to one.  Deps: 16.1.  Lean:
     `PG.tendsto_measureReal_sum_gt_of_variance_le`,
     `PG.tendsto_provisionProb_thresholdRule_of_variance_le`.

16.3 **Headline (g'): Theorem 2, second part, as printed.**  If `κ < f_i^n` (ii) and
     `C n + n δ < ∑ i, mean_i` (v) for all `i` and all `n ≥ 1` (see 13.5), then the probability
     that the good should
     be provided, `P(C n < ∑ i, θ i)`, tends to one; also for the threshold rule.  Conditions
     (i), (iii), (iv) are not used.  Deps: 12.5, 16.2.  Lean:
     `PG.tendsto_measureReal_sum_gt_of_le_pdf`, `PG.tendsto_provisionProb_thresholdRule_of_le_pdf`,
     `PG.tendsto_measureReal_sum_gt_of_lt_pdf`, `PG.tendsto_provisionProb_thresholdRule_of_lt_pdf`
     (all four from 12.5 and 16.2).

## 17. Reflection and the virtual cost (`Probability/ReflectLaw.lean`, `Probability/VirtualCostMoments.lean`)

17.1 **The law of the reflected distribution.**  `(F.reflect c).law` is the image of `F.law`
     under `v ↦ c - v`; hence `E[g]` for the reflection is `E[g (c - v)]`, its mean is
     `c - F.mean`, and the product of the laws reflected at `0` is the image of the product
     under `x ↦ -x`.  Deps: none.  Lean: `VD.law_reflect`, `VD.integral_law_reflect`,
     `VD.mean_reflect`, `pi_law_reflect`.

17.2 **Variance under reflection.**  `Var[(F.reflect c).virtualValue α] = Var[F.virtualCost α]`.
     Deps: 17.1.  Lean: `VD.variance_virtualValue_reflect`.

17.3 **Moments of the virtual cost.**  `F v / f v` and the virtual cost are bounded on the
     interval, so the virtual cost has all moments; `E[F v / f v] = F.hi - F.mean`;
     `E[virtualCost α] = F.mean + α (F.hi - F.mean)`; `E[v + F v / f v] = F.hi` (Rob's
     `μ + λ = x̄`).  Deps: none (mirror of 3).  Lean: `VD.exists_abs_lowerHazard_le`,
     `VD.exists_abs_virtualCost_le`, `VD.measurable_virtualCost`,
     `VD.memLp_virtualCost`, `VD.integrable_virtualCost`, `VD.integrable_lowerHazard`,
     `VD.integral_lowerHazard`, `VD.integral_virtualCost`, `VD.integral_virtualCost_one`.

17.4 **The mean lies in the interval.**  `F.lo ≤ F.mean ≤ F.hi`.  Deps: 3.3, 17.3.  Lean:
     `VD.lo_le_mean`, `VD.mean_le_hi`.

## 18. The settlement model (`PublicGood/Settlement/Basic.lean`)

18.1 **The environment.**  `ST.env G : Environment ι unitInterval`: an alternative is a
     probability `p` of operating the plant, worth `-p t` to a resident with damage `t`.  For
     `S : Mechanism (ST.env G)`: `ST.compensation S i x = -S.payment i x` (Rob's `c_i`), the
     utility is `c_i(x) - p(x) t` (Rob's (2.12)), `S.IsBIC` and `S.IsIR` are Rob's (2.13) and
     (2.14), `ST.buildProb G p = E[p]`, and `ST.expectedProfit S R = R E[p] - ∑ i, E[c_i]`
     (Rob's (3.1)) `= R E[p] + ∑ i, E[payment_i] = E[p R - ∑ i, c_i]`.  Deps: none.  Lean:
     `ST.utility_eq`, `ST.buildProb_nonneg`, `ST.buildProb_le_one`, `ST.integrable_coe`,
     `ST.integrable_coe_mul`, `ST.expectedCompensation_eq_neg`, `ST.expectedProfit_eq`,
     `ST.expectedProfit_eq_integral`.

18.2 **Inaction** is incentive compatible and individually rational with zero expected profit,
     so the hypotheses of items 19 to 21 are satisfiable.  Deps: none.  Lean:
     `ST.nullMechanism`, `ST.buildProb_nullMechanism`,
     `ST.expectedProfit_nullMechanism`, `ST.interimUtility_nullMechanism`,
     `ST.isBIC_nullMechanism`, `ST.isIR_nullMechanism`,
     `ST.exists_isBIC_isIR_expectedProfit_nonneg`.

18.3 **The change of sign.**  `ST.toPublicGood S` is the mechanism `θ ↦ (S.alloc (-θ),
     S.payment i (-θ))` of the public-good environment with distributions `(G i).reflect 0`.
     Interim utilities correspond: `T.interimUtility i t s = S.interimUtility i (-t) (-s)`;
     hence incentive compatibility and individual rationality are preserved.  Deps: 17.1.  Lean:
     `ST.prior_reflect`, `ST.neg_update`, `ST.neg_mem_typeSet`, `ST.toPublicGood`,
     `ST.toPublicGood_interimUtility`, `ST.toPublicGood_truthfulUtility`,
     `ST.isBIC_toPublicGood`, `ST.isIR_toPublicGood`.

18.4 **Probabilities, payments, budget.**  The provision probability of `T` is `E[p]`; expected
     payments agree; `T` covers the cost `-R` if and only if `0 ≤ ST.expectedProfit S R`.
     Deps: 18.3.  Lean: `ST.provisionProb_toPublicGood`, `ST.expectedPayment_toPublicGood`,
     `ST.coversCost_toPublicGood_iff`.

## 19. The bound for settlements (`PublicGood/Settlement/Bound.lean`)

19.1 **General bound.**  `S` incentive compatible, individually rational,
     `0 ≤ expectedProfit S R`, `R < ∑ i, (G i).hi`.  Then
     `E[p] ≤ (∑ i, Var[(G i).virtualCost 1]) / (∑ i, (G i).hi - R)²`.  Proof: 8.3 for
     `toPublicGood S` and the cost `-R`; the lowest value of agent `i` is `-(G i).hi`.
     Deps: 8.3, 17.2, 18.3, 18.4.  Lean: `ST.buildProb_le`.

19.2 **Headline (h): identically distributed damages.**  `E[p] ≤ n τ² / (n x̄ - R)²` for
     `R < n x̄`; for `n ≥ 1`, `R = n r`, `r < x̄`: `E[p] ≤ τ² / (n (x̄ - r)²)`; hence
     `E[p_n] → 0`.  For every such mechanism; Rob's A.1, A.3, A.4 are not used.  Deps: 19.1.
     Lean: `ST.buildProb_le_iid`, `ST.buildProb_le_perCapita`, `ST.tendsto_buildProb_zero`.

19.3 **Rob's rule `p*`.**  `ST.virtualRule G R` operates when
     `∑ i, (G i).virtualCost 1 (x i) ≤ R` (Rob's (3.5)); it is measurable and its probability
     of operating is the probability of that event.  For `n ≥ 1`, `r < x̄`:
     `P(∑ i, virtualCost (x i) ≤ n r) ≤ τ² / (n (x̄ - r)²)`, by Chebyshev since the virtual
     cost has mean `x̄`; hence the probability tends to zero.  `p*` is not shown to be feasible
     or optimal.  Deps: 15.2, 17.3.  Lean: `ST.measurable_virtualRule`,
     `ST.buildProb_virtualRule`, `ST.measureReal_sum_virtualCost_le_le`,
     `ST.buildProb_virtualRule_le`, `ST.tendsto_buildProb_virtualRule_zero`.

## 20. Rob's Theorem 2 for `μ < r < x̄` (`MeasureTheory/CondReal.lean`, `PublicGood/Settlement/Efficiency.lean`)

20.1 **Conditional probabilities as real numbers.**  For a finite measure and a measurable `s`:
     `μ[t | s] = μ(s ∩ t) / μ(s) ≤ μ(t) / μ(s)` as real numbers (both sides `0` if `μ(s) = 0`).
     Deps: none.  Lean: `PT.measureReal_cond`, `PT.measureReal_cond_le_div`.

20.2 **Operating is efficient with probability tending to one.**  For `n ≥ 1`, `μ < r`:
     `P(∑ i, x i ≤ n r) ≥ 1 - σ² / (n (r - μ)²)`; hence the probability tends to one.
     Deps: 15.2.  Lean: `ST.one_sub_le_measureReal_sum_le`, `ST.tendsto_measureReal_sum_le`.

20.3 **Headline (i): Rob's Theorem 2 on `μ < r < x̄`.**
     `W¹_n = P(∑ i, virtualCost (x i) ≤ n r | ∑ i, x i ≤ n r) → 0`.  Proof: `W¹_n` is at most
     the quotient of the probabilities of 19.3 and 20.2 (20.1), that is, at most
     `τ² / (n (x̄ - r)²)` over `1 - σ² / (n (r - μ)²)` once the latter is positive.  A.1 and A.3
     are not used (on `μ < r` Rob's argument does not use A.3 either).
     Deps: 19.3, 20.1, 20.2.  Lean: `ST.tendsto_cond_virtualRule_zero`.

20.4 **Headline (i'): the same for every mechanism.**  For incentive compatible, individually
     rational `S n` with nonnegative expected profit:
     `E[p_n; ∑ i, x i ≤ n r] / P(∑ i, x i ≤ n r) → 0`.  Deps: 19.2, 20.2.  Lean:
     `ST.setIntegral_coe_le_buildProb`, `ST.tendsto_setIntegral_alloc_div_zero`.

## 21. Gains from trade (`PublicGood/Settlement/Welfare.lean`)

21.1 **Definitions.**  `ST.gains G R p = E[p (R - ∑ i, x i)]`;
     `ST.potentialGains G R = E[max (R - ∑ i, x i) 0]` (Rob's `V(n)`, (5.3));
     `ST.efficientRule R` operates when `∑ i, x i ≤ R` (Rob's (2.5)).  The surplus
     `R - ∑ i, x i` is bounded on the type box, integrable, with mean `R - ∑ i, mean_i`.
     Deps: 6.3.  Lean: `ST.measurable_efficientRule`, `ST.potentialGains_nonneg`,
     `ST.measurable_sub_sum`, `ST.exists_abs_sub_sum_le`, `ST.integrable_sub_sum`,
     `ST.integral_sub_sum`.

21.2 **The first best.**  `gains (efficientRule R) = potentialGains`; `gains p ≤ potentialGains`
     for measurable `p`; `R - ∑ i, mean_i ≤ potentialGains`.  Deps: 21.1.  Lean:
     `ST.gains_efficientRule`, `ST.gains_le_potentialGains`, `ST.sub_sum_mean_le_potentialGains`.

21.3 **Gains and the probability of operating.**  If `|R - ∑ i, x i| ≤ B` on the type box and
     `p` is measurable, `|gains p| ≤ B E[p]`.  Deps: 21.1.  Lean: `ST.abs_gains_le`.

21.4 **The welfare identity.**  `expectedProfit S R + ∑ i, E[U_i] = gains G R S.alloc`: the
     compensations cancel (Rob's `U_0 + ∑ U_i`).  Two steps: for measurable `p`,
     `gains G R p = R E[p] - ∑ i, E[p x * x_i]` (linearity), and
     `E[U_i] = E[c_i] - E[p x * x_i]` (KP 2, expected truthful utility); the identity follows
     from them.  Deps: 18.1, KP 2.  Lean: `ST.gains_eq_sub_sum`,
     `ST.integral_truthfulUtility_eq`,
     `ST.expectedProfit_add_sum_integral_truthfulUtility` (from the two).

## 22. Rob's Theorem 3 for `μ < r < x̄` (`PublicGood/Settlement/WelfareLimit.lean`)

22.1 **The surplus on the box.**  For `r ∈ [x̲, x̄]`: `|n r - ∑ i, x i| ≤ n (x̄ - x̲)`, so
     `|gains p| ≤ n (x̄ - x̲) E[p]`.  Deps: 21.3.  Lean: `ST.abs_sub_sum_le`,
     `ST.abs_gains_le_iid`.

22.2 **Potential gains are of order `n`.**  `n (r - μ) ≤ potentialGains`.  Deps: 21.2.  Lean:
     `ST.mul_sub_mean_le_potentialGains`.

22.3 **The welfare ratio.**  For `n ≥ 1`, `μ < r ≤ x̄`, measurable `p`:
     `|gains p / potentialGains| ≤ (x̄ - x̲) / (r - μ) * E[p]`.  Deps: 17.4, 22.1, 22.2.  Lean:
     `ST.abs_gains_div_potentialGains_le`.

22.4 **Headline (j): Rob's Theorem 3 on `μ < r < x̄`.**  For incentive compatible, individually
     rational `S` with nonnegative expected profit, `n ≥ 1`:
     `|W²_n| ≤ (x̄ - x̲) τ² / (n (x̄ - r)² (r - μ))`; hence `W²_n → 0` along every such
     sequence, and also for the rule `p*`.  A.4 is not used.  Deps: 19.2, 19.3, 22.3.  Lean:
     `ST.abs_gains_div_potentialGains_le_perCapita`, `ST.tendsto_gains_div_potentialGains_zero`,
     `ST.tendsto_gains_virtualRule_div_potentialGains_zero`.

## Order of the files

`MeasureTheory/SecondMoment.lean` (6), `Probability/VirtualMoments.lean` (3),
`Mechanism/OwnType.lean` (4) and `PublicGood/Basic.lean` (1) do not depend on each other.
`PublicGood/Constant.lean` (2), `PublicGood/Revenue.lean` (5), `PublicGood/Centred.lean` (7),
`PublicGood/Bound.lean` (8), `PublicGood/Limit.lean` (9), `PublicGood/Efficient.lean` (10) and
`Examples/UniformPublicGood.lean` (11) use only the statements of the earlier items.

Part II.  `Probability/DensityBound.lean` (12), `MeasureTheory/Chebyshev.lean` (15),
`MeasureTheory/CondReal.lean` (20.1), `Probability/ReflectLaw.lean` and
`Probability/VirtualCostMoments.lean` (17) do not depend on each other.
`PublicGood/MailathPostlewaite.lean` (13) uses 12; `PublicGood/Subsidy.lean` (14) uses 13;
`PublicGood/EfficientHeterogeneous.lean` (16) uses 12 and 15.  `Settlement/Basic.lean` (18) uses
17.1; `Settlement/Bound.lean` (19) uses 15, 17 and 18; `Settlement/Efficiency.lean` (20) uses
19; `Settlement/Welfare.lean` (21) uses 18; `Settlement/WelfareLimit.lean` (22) uses 19 and 21.
Each file can be proved from the statements of the files before it.

## Notes

- **The rate.**  The bound is of order `1 / n`, stronger than the `1 / √n` that the cruder
  estimate `E[ρ Z] ≤ E|Z| ≤ √(E[Z²])` gives.  The rate comes from the second-moment argument
  here (`ρ² ≤ ρ`).  Mailath and Postlewaite state the rate `n^(-1/4)` in their Appendix 1
  (p. 363), under values in a common bounded interval and a gap over quantiles, without
  densities; `1 / n` is faster where both apply, and it is not claimed to be sharp.
- **`0 < n` in 8.5.**  With no agents the constraints are vacuous for `c = 0` and the right
  side is `0` by the convention `x / 0 = 0`; 8.4 needs no such hypothesis, and the limit uses
  an eventual bound.
- **`∑ lo < C` cannot be dropped** (2.3).  In the per-capita form: the cost per agent must
  exceed the lowest value.
- **Individual rationality** is used only at the lowest type of every agent (5.6, 8.3).
- **Budget balance** is ex ante and with an inequality; the ex post version implies it (1.4), so
  the theorem covers both.
- **The virtual value** needs no regularity (monotonicity) assumption anywhere.  (Mailath and
  Postlewaite's Theorem 2 assumes it; their Appendix 1 does not.)
- **Heterogeneous agents.**  Items 1 to 8.3 and 8.6 hold for an arbitrary family of
  distributions, and the limit 9.1, 9.2 for a triangular array of distributions with a general
  sequence of costs.  The identically distributed statements 8.4, 8.5, 9.3, 9.4 are special
  cases, kept because they need no bound `V` and no gap `δ` as data.
- **Hand checks.**  For a constant mechanism (2.1), 5.4 reads `d i = x lo_i - (x lo_i - d i)`.
  For one agent with a uniform value and a posted price `p`: revenue `p (1 - p)`,
  `∫_p^1 (2v - 1) dv = p (1 - p)`, and covering the cost forces `p ≥ c`, so
  `E[ρ] = 1 - p ≤ 1 - c ≤ 1 / (3 c²)`.
- **Part II, the constant in 12.4.**  `1 / κ²` is not sharp: `F v` is uniformly distributed, and
  `E[max(U, 1 - U)²] = 7/12` would give `7 / (12 κ²)`; the uniform distribution on `[0, 1 / κ]`
  has `Var[ψ] = 1 / (3 κ²)`.
- **Part II, what remains from the printed Theorem 2.**  Densities are continuous on the closed
  interval; the step density of the paper's example (p. 356) is outside the class.  Removing
  continuity means re-proving items 5, 7 and 8 over an abstract hazard term.  This is done
  for the first part of Theorem 2 in `Auctions/PublicGood/General`: a `HazardLaw` is a value
  law with a square integrable hazard term, the bound and the limit hold for it, and
  measurable densities bounded below by `κ` (`LowerBoundedDensity`) and laws that dominate `κ`
  times Lebesgue measure on their interval (`LowerBoundedLaw`, atoms allowed) are hazard laws
  with a virtual value of variance at most `1 / κ²`
  (`General.tendsto_maxProvisionProb_zero_of_le_pdf`,
  `General.tendsto_maxProvisionProb_zero_of_smul_volume_le`).  The second part of Theorem 2
  and the first part of the Corollary remain for continuous densities only.
- **Part II, Rob.**  `0 ≤ expectedProfit` is a hypothesis; Rob has no budget constraint, and
  the inequality holds at his optimum.  His rule `p*` is bounded by Chebyshev's inequality
  directly; it is not shown to be the allocation of an incentive compatible mechanism.  The
  range `x̲ < r ≤ μ` is open: there `P(∑ x_i ≤ n r)` and the potential gains are not bounded
  below by the weak law (for `r < μ` the probability is exponentially small; at `r = μ` it
  tends to `1 / 2` by the central limit theorem, which is not used here), so a bound of order
  `1 / n` on the probability of operating does not settle the ratios.  The statements for
  every mechanism (19.2, 20.4, 22.4) extend Rob's, which concern `p*` (19.3, 20.3, 22.4); they
  apply to his mechanism only once it is shown feasible (his Theorem 1, not formalized).
- **Part II, hand checks.**  Uniform damages on `[0, 1]`: the virtual cost is `2x`, `x̄ = 1`,
  `τ² = 1/3`, so `E[p] ≤ 1 / (3 n (1 - r)²)`, the mirror image of 11.2 with `c = 1 - r`.  The
  translation 18.3 at a constant mechanism: `p = 1`, `c_i = d` gives the resident
  `d - t ≥ 0` for all `t` iff `d ≥ x̄`, and profit `R - n d ≥ 0` iff `R ≥ n x̄`, consistent
  with 19.1 needing `R < ∑ x̄_i`.
