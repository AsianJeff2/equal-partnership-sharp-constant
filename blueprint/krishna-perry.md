# Blueprint: the Krishna–Perry theorems on efficient mechanisms

Sources: V. Krishna, *Auction Theory*, 2nd ed., Section 5.3 (Propositions 5.5 and 5.6);
V. Krishna and M. Perry, *Efficient mechanism design* (1998); S. R. Williams, *A characterization
of efficient, Bayesian incentive compatible mechanisms* (1999).

The proof uses no derivatives, no densities and no almost-everywhere statements about types:
the envelope formula is replaced by the "subgradient sandwich" (Lemma 3.5).

Notation. Lean names are relative to the namespace `Auctions`; `E.` stands for
`Environment.` and `M.` for `Mechanism.`.  "Deps" lists the earlier items a proof uses.

## 0. Setting

- **Agents and types.** A finite set `ι` of agents.  Agent `i` has a real type in the interval
  `[lo i, hi i]` (`E.typeSet i`), with law `μ i`, a probability measure on `ℝ` giving the
  interval measure one.  No density, no full support; atoms are allowed.  Types are
  independent: the prior on profiles `θ : ι → ℝ` is the product measure (`E.prior`).  The *type
  box* (`E.typeBox`) is the set of profiles with every coordinate in its interval.
- **Alternatives and values.** A measurable space `A` of alternatives, not assumed finite.
  Agent `i` of type `t` values alternative `x` at `q i x * t + c i x` (`E.value`), with `q i`,
  `c i` measurable and bounded.  Not participating is worth `0`.
- **Welfare.** `E.welfare x θ` is the sum of all values; `E.othersWelfare i x θ` leaves out
  agent `i`; `E.maxWelfare θ` is the supremum of welfare over alternatives.
- **Allocation rules.** `k : (ι → ℝ) → A` is *efficient* (`E.IsEfficient k`) if `k θ` maximizes
  welfare at every profile of the type box.
- **Interim expectation.** For a function `f` of the profile, `interim μ f i s` is the integral
  of `f` over profiles whose `i`-th coordinate is replaced by `s`.  It is defined at every `s`.
- **Mechanisms.** `Mechanism E`: a measurable allocation rule and measurable payments
  `payment i θ` that are integrable for the prior and integrable with agent `i`'s own report
  frozen at any type of the interval.  Bounded payments qualify (`Mechanism.ofBounded`).
  - `M.interimUtility i t s`: interim expected utility of type `t` reporting `s`.
  - `M.truthfulUtility i t = M.interimUtility i t t`.
  - `M.IsBIC`: `interimUtility i t s ≤ truthfulUtility i t` for every `t`, `s` in the interval.
  - `M.IsIR`: `0 ≤ truthfulUtility i t` for every `t` in the interval.
  - `M.IsDSIC`: no profitable misreport at any profile of the type box.
  - `M.IsBudgetBalanced`: payments sum to zero at every profile of the type box.
  - `M.expectedPayment i`: ex ante expected payment.
- **Interim welfare and the VCG surplus.** `E.interimWelfare i s` is the interim expectation of
  maximal welfare; `E.minInterimWelfare i` its minimum over the interval, attained at
  `E.worstOffType i`; `E.expectedMaxWelfare` the ex ante expectation of maximal welfare;
  `E.vcgSurplus = ∑ i, minInterimWelfare i - (card ι - 1) * expectedMaxWelfare`.

## 1. Measure theory (`Auctions/MeasureTheory/PiUpdate.lean`, `Argmax.lean`)

1.1 **Resampling one coordinate preserves the product measure.** The map
    `(s, θ) ↦ update θ i s` pushes `μ i ⊗ π` forward to `π`.  Check on boxes.
    Deps: none.  Lean: `MeasureTheory.measurePreserving_update_prod_pi`.

1.2 **Integrable sections.** If `f` is `π`-integrable then `(s, θ) ↦ f (update θ i s)` is
    integrable for `μ i ⊗ π`.  Deps: 1.1.  Lean: `integrable_comp_update_prod`
    (also `ae_integrable_comp_update`).

1.3 **Tower property.** For integrable `f`, `∫ interim μ f i s dμ i (s) = ∫ f dπ`.
    Deps: 1.1, 1.2, Fubini.  Lean: `integral_interim`.

1.4 **Regularity of interim expectations.** `s ↦ interim μ f i s` is measurable if `f` is, and
    integrable if `f` is.  Deps: 1.2.  Lean: `stronglyMeasurable_interim`, `measurable_interim`,
    `integrable_interim`.

1.5 **Algebra of interim expectations** (proved): `interim_add`, `interim_sub`,
    `interim_const_mul`, `interim_mono`, `interim_congr`, `interim_eval`, `interim_const`.

1.6 **Measurable argmax.** Among finitely many measurable real functions one can choose a
    maximizing index measurably.  Induction on the finite index set.  Deps: none.
    Lean: `exists_measurable_argmax_finset`, `exists_measurable_argmax`.

## 2. Environments (`Auctions/Mechanism/Environment.lean`, `Value.lean`, `Welfare.lean`)

2.1 **The type box has probability one**, also after one coordinate is replaced by a type of
    the interval.  Deps: none.  Lean: `E.typeSet_nonempty`, `E.ae_mem_typeSet`,
    `E.prior_typeBox`, `E.ae_mem_typeBox`, `E.update_mem_typeBox`, `E.ae_update_mem_typeBox`.

2.2 **Bounded on the box implies integrable**, also with one coordinate frozen.  Deps: 2.1.
    Lean: `E.integrable_of_abs_le_on_typeBox`, `E.integrable_comp_update_of_abs_le_on_typeBox`.

2.3 **The `i`-th coordinate has law `μ i` under the prior.**  Deps: none.
    Lean: `E.integral_eval_prior`.

2.4 **Welfare is affine in each coordinate.** `welfare x (update θ i t) = welfare x (update θ i s)
    + q i x * (t - s)`; value plus others' welfare is welfare; the others' welfare ignores
    coordinate `i`; summing the others' welfare over agents gives `(card ι - 1) * welfare`.
    Deps: none.  Lean: `E.welfare_update`, `E.value_add_othersWelfare`,
    `E.value_add_othersWelfare_eq_welfare_update`, `E.othersWelfare_update`,
    `E.sum_othersWelfare`.

2.5 **Bounds and measurability along a rule.** Values, welfare and others' welfare are bounded
    on the box uniformly in the alternative, and measurable along a measurable rule; the slope
    `q i (k θ)` is integrable with any coordinate frozen.  Deps: none.
    Lean: `E.exists_abs_value_le`, `E.exists_abs_welfare_le`, `E.exists_abs_othersWelfare_le`,
    `E.measurable_value_comp`, `E.measurable_welfare_comp`, `E.measurable_othersWelfare_comp`,
    `E.integrable_q_comp_update`.

2.6 **Maximal welfare dominates welfare, with equality under an efficient rule on the box.**
    Deps: 2.5 (boundedness above).  Lean: `E.bddAbove_range_welfare`, `E.welfare_le_maxWelfare`,
    `E.IsEfficient.welfare_eq_maxWelfare`.

2.7 **Maximal welfare is Lipschitz**, hence continuous and measurable, although it is a
    supremum over a possibly uncountable set; it is Lipschitz in each coordinate.  Deps: 2.6.
    Lean: `E.exists_welfare_le_welfare_add`, `E.exists_lipschitzWith_maxWelfare`,
    `E.continuous_maxWelfare`, `E.measurable_maxWelfare`,
    `E.exists_abs_maxWelfare_update_sub_le`.

2.8 **Maximal welfare is integrable**, also with one coordinate frozen at any real number.
    Deps: 2.2, 2.5, 2.7.  Lean: `E.exists_abs_maxWelfare_le`, `E.integrable_maxWelfare`,
    `E.integrable_maxWelfare_update`.

2.9 **Pointwise subgradient inequality.** For every alternative `x`,
    `welfare x (update θ i s) + q i x * (t - s) ≤ maxWelfare (update θ i t)`.
    Deps: 2.4, 2.6.  Lean: `E.welfare_add_le_maxWelfare_update` (proved).

2.10 **Expected welfare under an efficient rule** is `expectedMaxWelfare`; the agents' expected
    values add up to it; the others' expected welfare is the difference.  Deps: 2.1, 2.2, 2.5,
    2.6.  Lean: `E.integral_welfare_of_isEfficient`, `E.sum_integral_value_of_isEfficient`,
    `E.integral_othersWelfare_of_isEfficient`.

## 3. Payoff equivalence (`Analysis/SubgradientSandwich.lean`, `Mechanism/Basic.lean`,
`InterimWelfare.lean`, `PayoffEquivalence.lean`)

3.1 **Interim welfare is Lipschitz and attains its minimum on the interval.**  Deps: 2.7, 2.8.
    Lean: `E.exists_lipschitzWith_interimWelfare`, `E.continuous_interimWelfare`,
    `E.exists_isMinOn_interimWelfare`, `E.worstOffType_mem`, `E.isMinOn_worstOffType`,
    `E.interimWelfare_eq_minInterimWelfare`, `E.interimWelfare_worstOffType`,
    `E.minInterimWelfare_le`, `E.le_minInterimWelfare`.

3.2 **Averaging interim welfare gives expected maximal welfare.**  Deps: 1.3, 2.8.
    Lean: `E.integral_interimWelfare` (proved).

3.3 **Efficiency gives the subgradient inequality for interim welfare.** For a measurable
    efficient rule `k` with interim slope `Q i s = interim (q i ∘ k) i s`:
    `interimWelfare i s + Q i s * (t - s) ≤ interimWelfare i t` for `s` in the interval.
    Integrate 2.9 at `x = k (update θ i s)`.  Deps: 2.1, 2.5, 2.6, 2.8, 2.9.
    Lean: `E.IsEfficient.interimWelfare_add_interimSlope_mul_le`; corollaries
    `E.IsEfficient.interimWelfare_eq` and the first-order criterion for a worst-off type
    `E.IsEfficient.interimWelfare_eq_minInterimWelfare`.

3.4 **Incentive compatibility gives the same inequality for truthful utility.** Interim utility
    is affine in the true type with slope `Q i s` at the report `s`; type `t` can report `s`.
    Deps: 2.5.  Lean: `M.integrable_utility_update`, `M.interimUtility_eq_add`,
    `M.IsBIC.truthfulUtility_add_le`.

3.5 **Subgradient sandwich** (pure real analysis). If `U s + Q s (t - s) ≤ U t` and
    `w s + Q s (t - s) ≤ w t` for all `s`, `t` in an interval, then `U - w` is constant there.
    Both increments lie in `[Q s (t - s), Q t (t - s)]`; `Q` is monotone; subdivide into `N`
    parts and telescope.  Deps: none.  Lean: `sub_mem_Icc_of_subgradient`,
    `monotoneOn_of_subgradient`, `abs_sub_sub_le_of_subgradient`,
    `abs_sub_sub_le_div_of_subgradient`, `sub_eq_sub_of_subgradient`,
    `exists_eq_add_of_subgradient`.

3.6 **Payoff equivalence.** In an efficient BIC mechanism, `truthfulUtility i t =
    interimWelfare i t + C i` at every type of the interval.  Deps: 3.3, 3.4, 3.5.
    Lean: `M.exists_truthfulUtility_eq_interimWelfare_add` (proved from its dependencies);
    the general revenue-equivalence form is `M.IsBIC.exists_truthfulUtility_eq_add`.

3.7 **Expected payment from the constant.** Ex ante, truthful utility is expected value minus
    expected payment, so `expectedPayment i = E[value i] - expectedMaxWelfare - C i`.
    Deps: 1.3, 1.4, 2.1, 2.2, 3.2.  Lean: `M.integrable_utility_self`,
    `M.integral_truthfulUtility`, `M.expectedPayment_eq_of_truthfulUtility_eq`.

3.8 **Individual rationality bounds the constant:** `C i ≥ - minInterimWelfare i`, and
    conversely.  Deps: 3.1.  Lean: `M.IsIR.neg_minInterimWelfare_le`,
    `M.isIR_of_truthfulUtility_eq`.

3.9 **Payment bounds.** In an efficient, BIC, IR mechanism `expectedPayment i ≤ E[value i]
    - expectedMaxWelfare + minInterimWelfare i`, and total expected payments are at most
    `vcgSurplus`.  Deps: 2.10, 3.6, 3.7, 3.8.  Lean: `M.expectedPayment_le`,
    `M.sum_expectedPayment_le_vcgSurplus`.

3.10 **Necessity.** Budget balance makes total expected payments zero, so an efficient, BIC,
    IR, budget balanced mechanism forces `0 ≤ vcgSurplus`.  Deps: 2.1, 3.9.
    Lean: `M.IsBudgetBalanced.sum_expectedPayment`, `M.vcgSurplus_nonneg` (proved from its
    dependencies).

## 4. The VCG mechanism (`Auctions/Mechanism/VCG.lean`)

4.1 **VCG payments with a basis `θ₀`** are measurable and bounded on the box, so they define a
    mechanism.  Deps: 2.5, 2.7, 2.8.  Lean: `E.measurable_vcgPayment`,
    `E.exists_abs_vcgPayment_le`, `E.vcgMechanism`.

4.2 **Ex post utility in VCG** is the welfare of the chosen alternative at the true type minus
    a term independent of the report.  Deps: 2.4.  Lean: `E.utility_vcgMechanism` (proved).

4.3 **VCG of an efficient rule is DSIC, hence BIC.**  Deps: 4.2, 2.1 (for DSIC implies BIC),
    3.4.  Lean: `E.vcgMechanism_isDSIC`, `M.IsDSIC.isBIC`, `E.vcgMechanism_isBIC`.

4.4 **Truthful utility in VCG** is `interimWelfare i t - interimWelfare i (θ₀ i)`; so VCG is IR
    when every `θ₀ i` minimizes interim welfare.  Deps: 4.2, 3.3 (corollary), 2.8.
    Lean: `E.truthfulUtility_vcgMechanism`, `E.vcgMechanism_isIR`.

4.5 **Expected VCG payments.** `interimWelfare i (θ₀ i) - expectedMaxWelfare + E[value i]` per
    agent; the total is `∑ i, interimWelfare i (θ₀ i) - (card ι - 1) * expectedMaxWelfare`.
    Deps: 2.8, 2.10.  Lean: `E.expectedPayment_vcgMechanism`,
    `E.sum_expectedPayment_vcgMechanism`.

## 5. The expected-externality mechanism (`Auctions/Mechanism/AGV.lean`, `Balanced.lean`)

5.1 **Counting identity.** With at least two agents, `∑ i, (∑ j ≠ i, f j) / (card ι - 1)
    = ∑ j, f j`.  Deps: none.  Lean: `sum_sum_erase_div_card_sub_one`.

5.2 **AGV payments** `(∑ j ≠ i, e j (θ j)) / (card ι - 1) - e i (θ i)`, with `e i s` the interim
    expectation of the others' welfare, are measurable and bounded on the box.
    Deps: 1.4, 2.1, 2.5.  Lean: `E.measurable_expectedExternality`,
    `E.exists_abs_expectedExternality_le`, `E.measurable_agvPayment`,
    `E.exists_abs_agvPayment_le`, `E.agvMechanism`.

5.3 **AGV balances the budget** (at least two agents).  Deps: 5.1.
    Lean: `E.sum_agvPayment`, `E.agvMechanism_isBudgetBalanced`.

5.4 **Interim AGV payment** is a constant minus the expected externality of the report.
    Deps: 1.3, 2.2, 2.3, 5.2.  Lean: `E.integral_expectedExternality_eval`,
    `E.interim_agvPayment`.

5.5 **Interim utility in AGV** is the interim expectation of the welfare of the chosen
    alternative at the true type, minus the constant; at the truth, under an efficient rule,
    it is `interimWelfare i t - agvConstant k i`.  Deps: 2.4, 3.3 (corollary), 5.4.
    Lean: `E.interimUtility_agvMechanism`, `E.truthfulUtility_agvMechanism`.

5.6 **AGV of an efficient rule is BIC.** A misreport replaces maximal welfare by the welfare
    of some alternative.  Deps: 2.6, 2.8, 5.5.  Lean: `E.agvMechanism_isBIC`.

5.7 **The AGV constants add up** to `(card ι - 1) * expectedMaxWelfare` (at least two agents,
    efficient rule).  Deps: 2.10, 5.1.  Lean: `E.sum_agvConstant`.

5.8 **Lump-sum adjustments.** `agvShift k i = minInterimWelfare i - agvConstant k i
    - vcgSurplus / card ι` sums to zero; the adjusted mechanism has truthful utility
    `interimWelfare i t - minInterimWelfare i + vcgSurplus / card ι`, so it is IR when
    `0 ≤ vcgSurplus`; it remains efficient, BIC and budget balanced.  Deps: 3.1, 5.3, 5.5, 5.6,
    5.7.  Lean: `E.sum_agvShift`, `E.balancedMechanism`, `E.truthfulUtility_balancedMechanism`,
    `E.balancedMechanism_isIR`, `E.balancedMechanism_isBIC`,
    `E.balancedMechanism_isBudgetBalanced`, `M.interimUtility_addPayment`,
    `M.IsBIC.addPayment`, `M.IsBudgetBalanced.addPayment`.

## 6. Headline theorems (`Auctions/Mechanism/KrishnaPerry.lean`, `Finite.lean`)

6.1 **The generalized VCG mechanism** (basis: worst-off types) of an efficient rule is
    efficient, DSIC, BIC and IR; its expected payment from agent `i` is `minInterimWelfare i
    - expectedMaxWelfare + E[value i]`, and its total expected payment is `vcgSurplus`.
    Deps: 3.1, 4.3, 4.4, 4.5.  Lean: `E.generalizedVCG`, `E.generalizedVCG_isBIC`,
    `E.generalizedVCG_isIR`, `E.expectedPayment_generalizedVCG`,
    `E.sum_expectedPayment_generalizedVCG` (all proved from their dependencies).

6.2 **Headline, Proposition 5.5.** Every efficient, BIC, IR mechanism collects at most as much
    as the generalized VCG mechanism in total, and at most as much from each agent whose
    expected value is at most the expected value in the generalized VCG mechanism (in
    particular if the values agree almost surely, or if it uses the same allocation rule).
    Deps: 3.9, 6.1.  Lean: `E.expectedPayment_le_generalizedVCG_of_integral_le`,
    `E.expectedPayment_le_generalizedVCG_of_ae_eq`, `M.expectedPayment_le_generalizedVCG`,
    `E.generalizedVCG_maximizes_expectedPayment` (all proved from their dependencies).

6.2a **Headline, Proposition 5.5 without ties.** Say that ties do not affect agent `i`
    (`E.HasUniqueEfficientValue i`) if at almost every profile any two welfare-maximizing
    alternatives give agent `i` the same value; this holds if the welfare-maximizing
    alternative is almost surely unique.  Then any two efficient rules give agent `i` the same
    value almost surely (2.5 and 2.2), so by 6.2 the generalized VCG mechanism maximizes the
    expected payment of agent `i` among all efficient, BIC, IR mechanisms.  Deps: 2.2, 2.5, 6.2.
    Lean: `E.HasUniqueEfficientValue`, `E.hasUniqueEfficientValue_of_ae_unique`,
    `HasUniqueEfficientValue.ae_value_eq`,
    `E.expectedPayment_le_generalizedVCG_of_hasUniqueEfficientValue`,
    `E.generalizedVCG_maximizes_expectedPayment_of_hasUniqueEfficientValue` (all proved from
    their dependencies).

6.2b **Single object, atomless laws** (`Auctions/Mechanism/SingleObject.lean`).  Alternatives
    are the agents; agent `i` values alternative `x` at the own type if `x = i` and at `0`
    otherwise, so welfare of `x` at `θ` is `θ x`.  Under a product of atomless probability
    laws two coordinates almost surely differ (apply the measure-preserving update map 1.2 and
    integrate the measure of a singleton), so the profile is almost surely injective and the
    welfare maximizer is almost surely unique.  Hence 6.2a applies to every agent.
    Deps: 1.2, 6.2a.  Lean: `MeasureTheory.ae_pi_apply_ne`, `MeasureTheory.ae_injective_pi`,
    `Environment.singleObject`, `Environment.hasUniqueEfficientValue_singleObject`,
    `Environment.singleObject_generalizedVCG_maximizes_expectedPayment`.

6.3 **Sufficiency.** With at least two agents, a measurable efficient rule and
    `0 ≤ vcgSurplus`, the adjusted AGV mechanism is efficient, BIC, IR and budget balanced.
    Deps: 5.8.  Lean: `E.exists_isEfficient_isBIC_isIR_isBudgetBalanced` (proved from its
    dependencies).

6.4 **Headline, Proposition 5.6.** With at least two agents and a measurable efficient rule
    `k`: an efficient, BIC, IR, ex post budget balanced mechanism exists if and only if the
    generalized VCG mechanism of `k` has nonnegative total expected payment; equivalently, if
    and only if a measurable efficient rule exists and `0 ≤ vcgSurplus`.  Deps: 3.10, 6.1, 6.3.
    Lean: `E.exists_isEfficient_isBIC_isIR_isBudgetBalanced_iff`,
    `E.exists_isEfficient_isBIC_isIR_isBudgetBalanced_iff_vcgSurplus` (proved from their
    dependencies).

6.5 **Finite alternatives.** If `A` is finite and nonempty a measurable efficient rule exists,
    so 6.2 and 6.4 hold with no hypothesis on rules.  Deps: 1.6, 2.5, 6.2, 6.4.
    Lean: `E.exists_measurable_isEfficient`,
    `E.exists_mechanism_maximizing_expectedPayment` (total and per-agent bounds as in 6.2),
    `E.exists_mechanism_maximizing_expectedPayment_of_hasUniqueEfficientValue` (as in 6.2a),
    `E.exists_isEfficient_isBIC_isIR_isBudgetBalanced_iff_of_finite`.

## Remarks

- **Ties.** Whenever two efficient rules differ with positive probability, an agent's expected
  value, hence expected payment, can differ between their VCG mechanisms.  This is why the
  agent-by-agent comparison in 6.2 asks that the agent's expected value be no larger than under
  the reference rule, while the comparison of totals needs nothing.  Ties of positive
  probability occur with atoms (two agents with deterministic types, two alternatives worth
  `(1, 0)` and `(0, 1)`), and also for atomless laws: two alternatives with the same welfare at
  every profile that split it differently between the agents (`q ≡ 1`, intercepts `(0, 1)` and
  `(1, 0)`) give two efficient rules whose VCG mechanisms differ by `1` in the first agent's
  expected payment.  The sources assume that ties have probability zero; 6.2a is the statement
  under that assumption.
- **Relation to the sources.** This is the one-dimensional form of the Krishna–Perry theorems
  (as in Williams and in Krishna's book): Krishna and Perry allow types in a compact convex
  subset of `ℝ ^ K` with a full-support density and finitely many alternatives.  The outside
  option is worth `0` at every type, as in Krishna's book; Krishna and Perry allow a
  type-dependent break-even payoff, and an affine one can be folded into the values (as the
  partnership environment does).  Incentive compatibility and individual rationality are
  required at every type of the interval, also outside the support of the law when it has
  gaps, and the worst-off type minimizes over the whole interval; mechanisms have measurable
  payments that are integrable for the prior and with the own report frozen.
- **Fewer than two agents.** Necessity (3.10) and everything in Sections 1 to 4 hold for any
  finite number of agents.  Sufficiency is stated for at least two agents, where the AGV shares
  `1 / (card ι - 1)` make sense.
- **Convexity.** Interim welfare is convex (a supremum of affine functions, integrated), but
  the proof only uses its Lipschitz continuity and the subgradient inequality 3.3.
- **Use for partnership dissolution.** Take `A` the standard simplex of share vectors and
  `q i x = x i - r i`, `c i = 0`; the first-order criterion in 3.3 identifies the worst-off type
  as the type at which the interim expected share equals the initial share `r i`.
