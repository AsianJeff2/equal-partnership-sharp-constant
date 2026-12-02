# How the proofs work

This document explains, in plain language, what the library proves and how the proofs
go. It follows the Lean files in order. Lean names are given so that each step can be
looked up; `blueprint/` has the same material as a full list of lemmas.

## 1. What is proved

**The setting.** A group of agents must agree on one alternative out of a set of
possible alternatives: who gets an object, whether a public project is built, how a
jointly owned firm is divided. Each agent privately knows a number, the agent's *type*,
that says how much the alternatives are worth to that agent. Types are drawn
independently, each from a known probability distribution on an interval. A *mechanism*
asks every agent to report a type, then picks an alternative and charges each agent a
payment (possibly negative).

Four properties of a mechanism matter here.

- **Efficient**: it always picks an alternative with the highest total value.
- **Incentive compatible**: no type of any agent can gain, on average over the others'
  types, by misreporting.
- **Individually rational**: every type of every agent expects at least as much as from
  walking away, which is worth zero.
- **Budget balanced**: the payments add up to exactly zero at every profile of reports.
  No outside money comes in and none is left over.

**The Krishna–Perry theorem** answers the question "when can all four hold at once?"
For each efficient rule there is a distinguished mechanism, the *generalized VCG
mechanism*, which is efficient, incentive compatible and individually rational but
usually not budget balanced. Its total expected payment is the same whichever efficient
rule is used. The theorem says:

1. No efficient, incentive compatible, individually rational mechanism collects more
   expected payments in total than the generalized VCG mechanism
   (`generalizedVCG_maximizes_expectedPayment`).
2. With at least two agents, and given an efficient rule that is measurable (a
   technical condition explained below), a mechanism with all four properties exists if
   and only if the generalized VCG mechanism collects a nonnegative total in
   expectation, that is, runs an expected surplus rather than a deficit
   (`exists_isEfficient_isBIC_isIR_isBudgetBalanced_iff`). The same holds with zero or one
   agent (section 8).

So a single number, the *VCG surplus*, decides whether efficient trade without outside
subsidies is possible.

**The partnership theorem** (Cramton, Gibbons and Klemperer) applies this to a firm
owned by `n` partners with shares `r₁, …, rₙ` adding up to one. Each partner privately
knows the value per unit of the firm to them. Dissolving the partnership efficiently
means giving the whole firm to the partner who values it most, with side payments that
balance, in a way every partner agrees to join and has no reason to lie in. The theorem
gives an explicit formula in the shares and the value distribution that is nonnegative
exactly when this is possible (`Partnership.isDissolvable_iff`). Two consequences:

- With equal shares it is always possible (`isDissolvable_of_share_eq`).
- When one partner owns everything it is never possible
  (`not_isDissolvable_of_share_eq_one`). This is the classic impossibility of efficient
  trade between a seller and a buyer, here for traders with the same value distribution.

For two partners with values uniform on `[0, 1]` the formula evaluates to
`1/3 - (r² + (1 - r)²)/2`: this is `1/12` for equal shares and `-1/6` for a single
owner (`Auctions/Examples/UniformPartnership.lean`).

**The second-best mechanism for bilateral trade** (Myerson and Satterthwaite) starts
where that impossibility ends. A seller owns an object and a buyer may buy it; the seller
privately knows the cost, the buyer the value. If efficient trade is impossible, what is
the most that can be achieved? The library proves their two theorems:

1. A rule that says how likely trade is at each pair of reports can be carried out by an
   incentive compatible, individually rational, budget balanced mechanism if and only if
   the seller's chance of trade does not rise with the cost, the buyer's does not fall
   with the value, and a single number, the *virtual surplus* of the rule, is nonnegative
   (`BilateralTrade.implementable_iff`).
2. No such mechanism has larger expected gains from trade than the rule "trade exactly
   when the seller's virtual cost is at most the buyer's virtual value", with a weight `α`
   in the virtual types chosen so that the virtual surplus of the rule is exactly zero
   (`gains_le_of_virtualSurplus_eq_zero`). Such a weight, and a mechanism that uses this
   rule and so attains the bound, exist when the virtual types are monotone and the lowest
   value is at most the highest cost (`exists_secondBest`); when the intervals of costs
   and values overlap, `α` lies strictly between 0 and 1 (`exists_secondBest_of_overlap`).

For costs and values uniform on `[0, 1]`, a best mechanism trades exactly when the value
exceeds the cost by at least `1/4`, and its expected gains from trade are `9/64`, against
`1/6` if trade took place whenever the value exceeds the cost. The double auction of
Chatterjee and Samuelson, in which the object changes hands at the average of the ask and
the bid when the ask does not exceed the bid, attains `9/64` in its linear equilibrium
(`Auctions/Examples/UniformDoubleAuction.lean`).

**The free-rider theorem for public goods** (Mailath and Postlewaite; Rob has an analogous
result for pollution claims) is about a project that serves every agent at once, paid for
by the agents. Each agent privately knows what the project is worth to them. A mechanism
decides how likely the project is to be carried out and what each agent pays. Instead of
exact budget balance, the payments must cover the cost on average. The library proves:

1. An incentive compatible, individually rational mechanism collects in expectation at most
   the *virtual surplus* of its rule for providing the good
   (`PublicGood.sum_expectedPayment_le_virtualSurplus`).
2. If the cost exceeds the sum of the agents' lowest possible values, the good is provided
   with probability at most the sum of the variances of the agents' virtual values divided
   by the square of the excess (`provisionProb_le`). With `n` agents whose values have the
   same distribution, lowest value `lo`, and a cost of `c > lo` per agent, this is
   `Var ψ / (n (c - lo)²)` (`provisionProb_le_perCapita`).
3. So the probability of provision tends to zero as the number of agents grows
   (`tendsto_provisionProb_zero`), also for agents with different distributions whose
   virtual values have bounded variances, when the cost exceeds the sum of the lowest values
   by a fixed amount per agent (`tendsto_provisionProb_zero_of_variance_le`). This
   holds even when the cost per agent is below the mean value, where the efficient rule
   provides the good with probability tending to one (`tendsto_provisionProb_thresholdRule`).

For values uniform on `[0, 1]` the bound is `1/(3 n c²)`: with 100 agents and a cost of
`1/4` each, at most `4/75`, about 5% (`Auctions/Examples/UniformPublicGood.lean`).

Closer to the printed statements, for continuous densities: a density bounded below by `κ`
gives a virtual value of variance at most `1/κ²`, so Mailath and Postlewaite's Theorem 2 holds
as printed, both parts, without their regularity condition and without a common bound on the
values (`tendsto_maxProvisionProb_zero_of_lt_pdf`, `tendsto_measureReal_sum_gt_of_lt_pdf`), and
the first part of their Corollary on per-capita subsidies follows
(`frequently_lt_subsidy_of_not_tendsto`). The first part of Theorem 2 also holds for
measurable densities bounded below that need not be continuous, and for value laws that give
every set at least `κ` times its length in the interval, atoms allowed
(`Auctions/PublicGood/General`: `General.tendsto_maxProvisionProb_zero_of_le_pdf`,
`General.tendsto_maxProvisionProb_zero_of_smul_volume_le`). Rob's settlement problem becomes a public-good
problem by a change of sign, which gives his Theorems 2 and 3 when the firm's profit per
resident lies between the mean and the highest damage, for mechanisms with nonnegative
expected profit (`Auctions/PublicGood/Settlement/`; section 6).

**Auctions with affiliated signals** (Milgrom and Weber) are about selling one object to
several bidders whose private information may be related. Each bidder observes a signal, the
value of the object may depend on everybody's signals, and the signals are *affiliated*: a high
signal for one bidder makes high signals for the others more likely. Unlike in the rest of the
library, the signals are not independent. In the reduced form of Krishna's textbook, which
follows one bidder's own signal and the highest rival signal, the library proves:

1. When the value rises strictly with the own signal, bidding `v(x, x)`, the value of the
   object if the highest rival had the same signal, is an equilibrium of the second-price
   auction (`SymmetricAuction.isEquilibrium_secondPrice`). Affiliation is not needed.
2. Under affiliation, and again when the value rises strictly with the own signal, Krishna's bid
   `∫ v(y, y) dL(y | x)` is an equilibrium of the first-price auction
   (`isEquilibrium_firstPrice`).
3. Under affiliation, every type of bidder expects to pay at least as much in the
   second-price auction as in the first-price auction, so the second-price auction earns at
   least as much expected revenue (`firstPricePayment_le_secondPricePayment`,
   `firstPriceRevenue_le_secondPriceRevenue`). With independent signals the two are equal;
   under strict affiliation, with a value rising strictly in the own signal, the second-price
   auction earns strictly more.

The equilibrium statements are about one bidder's best reply. They describe the whole game for two
bidders with a symmetric density; the reduction from `n` bidders to this form is not
formalized, and uniqueness of the equilibria is not claimed (section 7). For the density
`1 + xy` on the unit square with private values, the strict ranking is a Lean theorem; a bidder
with the top signal expects to pay `2√6/9 ≈ 0.544` in the first-price auction and `5/9 ≈ 0.556`
in the second-price auction (`Example.firstPriceBid_one`, `Example.firstPriceBid_one_lt`, in
`Auctions/Examples/AffiliatedClosedForm.lean`).

**How far the second best falls short of the first best** (after Liu, Qin, Ren and Wang)
returns to bilateral trade. The *first best* is the expected gains from trade when trade
happens whenever the value exceeds the cost; the *second best* is the most that an incentive
compatible, individually rational, budget balanced mechanism achieves. The library proves:

1. `0 ≤ SB ≤ FB`, and letting the mechanism keep money (weak budget balance) does not raise
   the second best (`BilateralTrade.secondBest_le_firstBest`, `weakFeasibleGains_eq`).
2. For every weight `α` between 0 and 1, `(1 - α) SB` is at most the expected positive part of
   the virtual gain at `α`, with no regularity (`one_sub_mul_secondBest_le`).
3. One half cannot be improved: for every `ε > 0` there are a seller and a buyer with
   continuous positive densities on `[0, 1]` for which `FB > 0` and `SB ≤ (1/2 + ε) FB`
   (`exists_secondBest_le_mul_firstBest`), also for weakly budget balanced mechanisms.
4. The paper's other part, `SB ≥ FB / 2`, for every seller whose virtual cost is
   nondecreasing (the usual regularity condition on the seller) and every buyer, both with
   continuous positive densities (`half_firstBest_le_secondBest_of_monotoneOn`). The proof
   reduces the bound to a statement about finitely many masses on a grid, the certificate
   property `Discrete.HasCertificate` (`half_firstBest_le_secondBest_of_hasCertificate`), and
   then proves that statement (`Discrete.hasCertificate`).
5. The same bound for every pair of a seller and a buyer with continuous positive densities,
   with no regularity (`half_firstBest_le_secondBest`). The reduction is repeated for rules
   that may also trade with sellers above the buyer
   (`half_firstBest_le_secondBest_of_hasGeneralCertificate`), and the certificate is proved
   without weak regularity (`Discrete.hasGeneralCertificate`, and in the form of item 4,
   `Discrete.hasCertificate_of_nonneg`) by applying the regular case once to an auxiliary
   seller on a finer grid.

Exchanging the two traders and reflecting their values (the seller's cost becomes `c` minus
the buyer's value and conversely) leaves the first and second best unchanged
(`secondBest_mirror`), so item 4 also gives the bound for every buyer whose virtual value is
nondecreasing and every seller (`half_firstBest_le_secondBest_of_monotoneOn_virtualValue`).
These two regular cases are special cases of item 5 with their own, shorter proofs.
The paper states the lower bound for every pair of distributions; here it is proved for every
pair with continuous positive densities, not for distributions without densities. Neither the
reduction nor the proof of the certificate follows the paper's route (section 9).

**Dissolving a two-person partnership with different value distributions** returns to the
partnership, now with two partners whose values per unit have different distributions `D₀`
and `D₁`; partner `0` owns the share `r`, partner `1` the share `1 - r`. The first best
`FB(r)` and the second best `SB(r)` are defined as for bilateral trade. The library proves
that `SB` is concave in `r` on `[0, 1]`; that `SB(r) = FB(r)` at a share `r` for which some
point `m` has `D₁.cdf m = r` and `D₀.cdf m = 1 - r`, and that such a share exists for every
pair; and, for every share, with `R = max r (1 - r)`, the bound
`2 √(1 - R) / (1 + √(1 - R)) · FB(r) ≤ SB(r)`, which is `(2 √2 - 2) FB ≤ SB` at equal shares
and uses no lower bound for bilateral trade. With the bilateral bound for all pairs it also
proves `FB(r) / 2 ≤ SB(r)` at every share for every pair, and `FB(r) / (2R) ≤ SB(r)` when
`R ≥ 3/4` (section 10). Concavity, the efficient shares, posted prices and the uniform bound
also hold for arbitrary laws of the two values on compact intervals, atoms and gaps allowed,
and the library defines the worst-case ratio `rho(r)` over all such pairs and proves
`2 √(1 - R) / (1 + √(1 - R)) ≤ rho(r) ≤ 1`; at equal shares it proves `7/8 · FB ≤ SB` for
every pair of laws, so `rho(1/2) ≥ 7/8` (section 10, Steps 7 and 8), and from an explicit family
of pairs of laws it proves `rho(1/2) ≤ 0.968582` (Step 9). It proves the value at equal shares,
`rho(1/2) = B(1/2)` with `968579669716/10^12 ≤ rho(1/2) ≤ 968579669717/10^12`, where `B(1/2)`
is the least bound of that family (Steps 25 and 26). The steps of that proof are the following.
For finite instances at equal
shares it proves the duality step that reduces lower bounds on the second best to lower bounds
on a Lagrangian (Step 10), and, for the sharp constant `rho(1/2)`, the virtual values and the
inverse kernel of the finite-type dual (Step 11), the ironing of a finite weighted sequence
(Step 12), an interval arithmetic the Lean kernel can evaluate (Step 13), the budget surplus of
a rule for arbitrary laws (Step 14), and the inequality of the scalar problem outside a bounded
box (Step 15), with series bounds, a closed form and a reduction to the diagonal for the scalar
problem (Step 9), the bound of the potential of a threshold law by a mixture of the
potentials of the power laws (Step 22), the inequality for a dual point at which both
virtual values are nondecreasing (Step 23), the same inequality for an arbitrary dual point with
the ironed virtual values (Step 24), the comparison of a finite instance with the pair
of laws of its two sides (Step 19), the reduction from all pairs of laws to pairs of laws with
finite support (Step 20), and, combining the two, that a lower bound on the ratio of every
finite instance is a lower bound on `rho(1/2)` (Step 21). Step 25 evaluates the Lagrangian of
Step 10 at one rule for each dual point and Step 26 assembles the value.

## 2. The model in Lean

`Auctions/Mechanism/Environment.lean`, `Value.lean`, `Basic.lean`.

- An *environment* has a finite set of agents, an interval of types for each agent, a
  probability measure on each interval, and a set of alternatives. Agent `i` of type
  `t` values alternative `x` at `q i x * t + c i x`: a slope times the type plus a
  constant. The slopes and constants are bounded. The set of alternatives may be
  infinite, which is needed for the partnership (an alternative is a division of the
  firm).
- The joint distribution of types is the product of the individual ones. This is how
  independence is expressed.
- "On average over the others' types" is written without ever forming the list of the
  other agents' types. For a quantity `f` that depends on the whole type profile, the
  *interim expectation* at report `s` is the average of `f` over all profiles in which
  agent `i`'s entry has been overwritten by `s`. Because types are independent this
  plays the role of the expectation given one's own type, and it is defined for every
  `s`, not just for almost every `s`.
- Incentive compatibility and individual rationality are required for **every** type in
  the interval, including types the distribution gives probability zero. For
  distributions with gaps this is a stronger requirement than one imposed only on the
  types that can occur (see `FINDINGS.md`).

No density is assumed for the Krishna–Perry theorem. Types may have atoms. The partnership,
bilateral trade and public-good results assume a continuous positive density on the interval
(`Probability/ValueDistribution.lean`).

The auctions with affiliated signals of section 7 do not use this model. They have their own
setting in two variables, described in section 7, Step 1.

## 3. The Krishna–Perry theorem, step by step

### Step 1. Averaging over one coordinate (`MeasureTheory/PiUpdate.lean`)

If you draw a type profile and then redraw agent `i`'s entry independently, the result
has the same distribution as the original profile
(`measurePreserving_update_prod_pi`). From this follows the *tower property*: the
overall average of `f` equals the average, over agent `i`'s type, of the interim
expectation (`integral_interim`). Every later step that passes from "expected given my
type" to "expected overall" uses this.

### Step 2. Welfare (`Mechanism/Welfare.lean`, `InterimWelfare.lean`)

The *maximal welfare* at a type profile is the supremum of total value over all
alternatives. As a function of one agent's type it is a supremum of straight lines with
bounded slopes, so it cannot change faster than the largest slope. Agent `i`'s *interim
welfare* `wᵢ(t)` is the interim expectation of maximal welfare. It inherits this bound,
so it is continuous and has a lowest point on the interval. A type where it is lowest is
called a *worst-off type* (`worstOffType`).

The VCG surplus is defined from these two ingredients only:

`vcgSurplus = Σᵢ (minimum of wᵢ) - (n - 1) × (expected maximal welfare)`.

### Step 3. Two inequalities with the same slope

Fix an efficient, incentive compatible mechanism and an agent `i`. Let `U(t)` be the
expected utility of type `t` when telling the truth, and let `Q(s)` be the expected
slope of agent `i`'s value at the alternative chosen when `i` reports `s`.

- *From incentive compatibility* (`IsBIC.truthfulUtility_add_le`): type `t` could
  pretend to be `s`. That would give exactly what `s` gets, plus the difference `t - s`
  times the slope `Q(s)`, because values are straight lines in the type. Truth-telling
  must be at least as good: `U(t) ≥ U(s) + Q(s)(t - s)`.
- *From efficiency* (`IsEfficient.interimWelfare_add_interimSlope_mul_le`): at type `t`
  the best alternative does at least as well as the alternative that was best at `s`,
  whose total value moves with slope `Q(s)`: `wᵢ(t) ≥ wᵢ(s) + Q(s)(t - s)`.

Both `U` and `wᵢ` lie above the same family of lines.

### Step 4. The subgradient sandwich (`Analysis/SubgradientSandwich.lean`)

This is the one piece of pure analysis, and it replaces the calculus argument
("envelope theorem") of the textbooks.

*Claim.* If two functions `U` and `w` on an interval both satisfy
`f(t) ≥ f(s) + Q(s)(t - s)` with the same `Q`, then `U - w` is constant.

*Why.* Applying the inequality in both directions shows that, for `s < t`, both
`U(t) - U(s)` and `w(t) - w(s)` lie between `Q(s)(t - s)` and `Q(t)(t - s)`. So the two
increments differ by at most `(Q(t) - Q(s))(t - s)`. Now cut `[s, t]` into `N` equal
pieces and add up: the differences of `Q` telescope, each piece has length `(t - s)/N`,
and the total discrepancy is at most `(Q(t) - Q(s))(t - s)/N`. Letting `N` grow shows
the discrepancy is zero (`sub_eq_sub_of_subgradient`).

No derivative is taken and no "almost everywhere" appears. This is why the theorem
holds for arbitrary type distributions and for every type.

### Step 5. Payoff equivalence (`Mechanism/PayoffEquivalence.lean`)

Steps 3 and 4 together give: in every efficient, incentive compatible mechanism,

`U(t) = wᵢ(t) + Cᵢ` for every type `t`,

for some constant `Cᵢ` (`exists_truthfulUtility_eq_interimWelfare_add`). All such
mechanisms give agent `i` the same utility up to one number per agent. Two things
follow.

- Individual rationality says `U(t) ≥ 0` for all `t`, which is the same as
  `Cᵢ ≥ -(minimum of wᵢ)`. The constraint bites exactly at the worst-off type.
- Expected payment is expected value minus expected utility. So a larger `Cᵢ` means a
  smaller expected payment, and the most that can be collected from all agents together
  is obtained when every `Cᵢ` is as small as allowed. Adding up gives: total expected
  payments are at most `vcgSurplus` (`sum_expectedPayment_le_vcgSurplus`).

### Step 6. The generalized VCG mechanism attains the bound (`Mechanism/VCG.lean`, `KrishnaPerry.lean`)

The generalized VCG mechanism picks an efficient alternative and charges agent `i` the
maximal welfare the group would have had if `i` were of the worst-off type, minus the
value everyone else actually gets. Each agent then receives the whole group's welfare
minus something that does not depend on the agent's own report, so truth-telling is
optimal whatever the others do. Its constant is `Cᵢ = -(minimum of wᵢ)`, the smallest
allowed, so it is individually rational and its total expected payment equals
`vcgSurplus`. This proves part 1 of the theorem.

### Step 7. Necessity

If a mechanism is budget balanced, its payments sum to zero at every profile, so its
total expected payment is zero. By Step 5 that total is at most `vcgSurplus`. Hence
`vcgSurplus ≥ 0` (`Mechanism.vcgSurplus_nonneg`).

### Step 8. Sufficiency (`Mechanism/AGV.lean`, `Balanced.lean`)

Suppose `vcgSurplus ≥ 0` and there are at least two agents. Start from the
*expected-externality mechanism*: pick an efficient alternative and pay each agent the
expected total value of the *other* agents given that agent's own report, financed in
equal parts by the other agents. Then:

- Payments sum to zero by construction: each agent's reward is exactly what the others
  are charged for it.
- It is incentive compatible: an agent's report affects their payoff only through their
  own value plus the others' expected value, which is the group's expected welfare, and
  the efficient rule already maximizes that.

A direct computation shows that each agent's expected utility in this mechanism is
interim welfare minus a constant. It may fail individual rationality. Fix that by adding
to each agent's payment a fixed sum that depends on nobody's report. The sums are chosen
to add up to zero and to leave every agent the same slack, `vcgSurplus / n`, at the
worst-off type. This keeps efficiency, incentives and budget balance, and since
`vcgSurplus ≥ 0` the adjusted mechanism (`balancedMechanism`) is individually rational.
This proves part 2.

### Finite sets of alternatives (`MeasureTheory/Argmax.lean`, `Mechanism/Finite.lean`)

The general theorem assumes an efficient rule that is *measurable*, a technical
condition needed to take expectations. When there are finitely many alternatives such a
rule always exists: break ties by a fixed order (`exists_measurable_argmax`). So for a
finite, nonempty set of alternatives and at least two agents the theorem needs no
measurability condition: a mechanism with all four properties exists if and only if
`vcgSurplus ≥ 0`
(`exists_isEfficient_isBIC_isIR_isBudgetBalanced_iff_of_finite`).

### A point the formalization brought out: ties

As we read it, Krishna states part 1 agent by agent ("VCG collects the most from each
agent") for a single object whose values have densities (this reading has not been compared with the
printed text). In that setting two agents tie with probability zero. In the library's more
general setting, with atoms or with several alternatives, the agent-by-agent statement
needs a condition. If two alternatives are both efficient with positive probability but
split the value differently between agents, a different efficient mechanism can collect
more from one agent (and less from another) than the VCG mechanism built on a particular
tie-breaking rule. The total is never larger. The library therefore proves:

- the bound on the total, with no condition;
- the agent-by-agent bound whenever ties almost surely do not change the agent's value
  (`..._of_hasUniqueEfficientValue`), which covers the textbook case of a single object
  with continuous distributions (`Mechanism/SingleObject.lean`).

Section 8 shows that the condition cannot simply be dropped: it characterizes when the
agent-by-agent bound holds and gives two examples, as Lean theorems, in which it fails.

## 4. The partnership theorem, step by step

### Step 1. A partnership is an environment (`Partnership/Basic.lean`, `TradingMechanism.lean`)

An alternative is a vector of final shares, nonnegative and adding up to one. A partner
with value `v` per unit who starts with share `rᵢ` and ends with share `sᵢ` gains
`v × (sᵢ - rᵢ)`: a slope `sᵢ - rᵢ` times the type, as the general model requires.
Giving the whole firm to a partner with the highest value is efficient, and maximal
welfare is

`(highest value) - Σᵢ rᵢ × (value of partner i)`.

A mechanism stated in the paper's terms (final shares, transfers that sum to zero, net
utility `vᵢ(sᵢ - rᵢ) + tᵢ`) is shown to be the same thing as a mechanism of the general
model (`isDissolvable_iff_exists_mechanism`). So the Krishna–Perry theorem applies:
the partnership can be dissolved efficiently if and only if its VCG surplus is
nonnegative. The remaining work is to compute that surplus.

### Step 2. The highest of several independent values (`Probability/`)

All partners' values have the same distribution, with distribution function `F` and a
continuous positive density `f` on an interval. The chance that `m` independent values
are all below `u` is `F(u)ᵐ` (`MaxExpectation.lean`; the calculus of `Fᵐ` is in
`MaxDistribution.lean`). Expectations of the highest
value are computed from this by the "layer-cake" formula, which expresses the average of
a bounded quantity through its distribution function (`MeasureTheory/LayerCake.lean`).
In particular, a partner of value `s` facing `n - 1` rivals expects the highest value
in the group to be `hi - ∫ from s to hi of G`, where `G = Fⁿ⁻¹` is the distribution
function of the best rival.

### Step 3. The worst-off valuation (`Partnership/WorstOffType.lean`)

Partner `i`'s interim welfare is, up to a constant, the expected highest value minus
`rᵢ × s`. Raising `s` by a little raises the first term at rate `G(s)` (the chance of
being the highest) and lowers the second at rate `rᵢ`. So the lowest point is where

`G(vᵢ*) = rᵢ`:

the valuation at which the partner expects to end up, on average, with exactly the
share they started with, and so expects to be neither a buyer nor a seller. Such a
point exists and is unique because `G` rises continuously and strictly from 0 to 1
(`worstOffValue`, `rivalCdf_worstOffValue`).

### Step 4. The formula (`Partnership/Condition.lean`)

Substituting the worst-off valuations into the VCG surplus and rewriting with
integration by parts gives the sum in the paper (`vcgSurplus_env`):

`Σᵢ [ ∫ from vᵢ* to hi of (1 - F(u)) u g(u) du - ∫ from lo to vᵢ* of F(u) u g(u) du ]`,

where `g = (n - 1) Fⁿ⁻² f` is the density of `G`. Together with Step 1 this is
Theorem 1 (`isDissolvable_iff`, and with every definition written out,
`exists_tradingMechanism_iff`).

### Step 5. Equal shares and a single owner (`Partnership/SpecialCases.lean`)

- *Equal shares.* All worst-off valuations coincide at one point `v*`. In the first
  integral `u ≥ v*` and in the second `u ≤ v*`, so the sum is at least `v*` times the
  same expression without the factor `u`. That expression is exactly zero, because
  `G(v*) = 1/n`. Hence the sum is nonnegative.
- *A single owner.* The owner's worst-off valuation is the top of the interval and
  everyone else's is the bottom. The sum becomes `(n - 1)` times (expected best of
  `n - 1` values minus expected best of `n` values), which is strictly negative.

### Step 6. The set of dissolvable share vectors (`Partnership/DissolvableSet.lean`)

The paper's Proposition 1 also says that the share vectors for which dissolution is
possible form a convex, symmetric set around equal shares. The proof shows that the sum
of Step 4 is the minimum, over all choices of thresholds, of expressions that are
straight-line functions of the shares; a minimum of such functions is concave, and the set where a
concave function is nonnegative is convex
(`dissolvableShares_subset_convex_symmetric`).

## 5. The second-best mechanism for bilateral trade, step by step

The second-best trade rule is not efficient, so the results of section 3, which are about
efficient rules, do not apply to it. What carries over is the envelope argument of
section 3, now for an arbitrary trade rule. Following Myerson and Satterthwaite, the
seller's quantities carry the index 1 and the buyer's the index 2; in Lean the seller is
agent `0` and the buyer agent `1`.

### Step 1. The model (`BilateralTrade/Basic.lean`)

Bilateral trade is an environment of the general model with two agents. The seller's type
is the cost `v₁` of giving up the object, drawn from a distribution `F₁` with density `f₁`
on `[a₁, b₁]`; the buyer's type is the value `v₂`, drawn independently from `F₂` with
density `f₂` on `[a₂, b₂]`. In Lean these intervals are `[S.lo, S.hi]` and
`[B.lo, B.hi]`. An alternative is a *probability of trade* `x` between 0 and 1. It is worth
`-x × v₁` to the seller and `x × v₂` to the buyer: a slope times the type, as the general
model requires. A *trade rule* `p` gives the probability of trade at each pair of reports;
randomized rules are allowed. Each agent makes a payment, and the seller's payment is minus
what the seller receives. Incentive compatibility, individual rationality and budget
balance are the library's notions of sections 1 and 2, unchanged: incentive compatibility
and individual rationality at every type, budget balance ex post (at every pair of types
the seller receives exactly what the buyer pays).

Two functions summarize a trade rule. `p̄₁(s)` is the seller's chance of trade when
reporting the cost `s`, averaged over the buyer's value, and `p̄₂(s)` is the buyer's chance
of trade when reporting the value `s` (`sellerTradeProb`, `buyerTradeProb`). They are the
interim slopes of section 3, with a minus sign for the seller. The expected gains from trade
of `p` are the average of `(v₂ - v₁) × p` (`gains`).

### Step 2. Virtual cost and virtual value (`Probability/VirtualType.lean`)

For a weight `α`, the seller's *virtual cost* and the buyer's *virtual value* are

`c₁(v, α) = v + α F₁(v)/f₁(v)` and `c₂(v, α) = v - α (1 - F₂(v))/f₂(v)`

(`virtualCost`, `virtualValue`). At `α = 0` both are the type itself. At `α = 1` they say
what a type is worth to the designer once the rents needed for truth-telling are paid: to
trade with a seller of cost `v`, the mechanism must also pay more to every seller of lower
cost, since each of them could claim to have cost `v`, and `F₁(v)/f₁(v)` measures how many
such sellers there are per unit of probability at `v`. The buyer's side is the mirror image.

The ratios `F/f` and `(1 - F)/f` (the *hazard terms*) are computed after moving `v` to the
nearest point of the interval (`Set.IccExtend`); the virtual types are `v` plus or minus
`α` times these clamped terms. The reason is that in Lean the density is a function on the
whole real line that is constrained only on the interval. Outside it the density may be
zero, or not even measurable, and the ratio would mean nothing. Clamping leaves every value
on the interval unchanged and makes both hazard terms continuous on the whole line. The
later steps need this: the set where the rule `p^α` of Step 6 trades is closed, hence
measurable, and the virtual types depend continuously on `(α, v)` (Step 7). Types lie in
the intervals, so only values there enter expectations. A statement about every pair of
reports, inside the intervals or not, can still see the difference, and the uniform example
in Step 8 does.

In the identity of Step 4 the densities enter in one place only: an integral against the
distribution function is an average of the hazard term,
`∫ from lo to hi of h(s) F(s) ds = E[h(v) F(v)/f(v)]`, because the law has density `f`
(`integral_mul_cdf`, `integral_mul_one_sub_cdf`).

### Step 3. The envelope formula at every type (`Analysis/MonotonePrimitive.lean`, `MeasureTheory/PrimitiveExpectation.lean`, `Mechanism/Envelope.lean`)

This step holds in every environment of the library, not only for bilateral trade. Take an
incentive compatible mechanism and an agent with truthful utility `U` and interim slope `Q`.
The first inequality of section 3, Step 3, uses incentive compatibility only:
`U(t) ≥ U(s) + Q(s)(t - s)` for all types `s` and `t`.

- Applying it in both directions and adding shows that `Q` is nondecreasing
  (`IsBIC.monotoneOn_interimSlope`).
- For a nondecreasing `Q`, the primitive `W(t) = ∫ from c to t of Q` lies above the same
  lines, `W(t) ≥ W(s) + Q(s)(t - s)`, because `Q ≥ Q(s)` to the right of `s` and
  `Q ≤ Q(s)` to the left (`primitive_add_le_of_monotoneOn`).
- The subgradient sandwich of section 3, Step 4, then says that `U - W` is constant:

  `U(t) = U(c) + ∫ from c to t of Q` at every type `t`

  (`IsBIC.truthfulUtility_eq_add_integral`). This is the envelope formula. No derivative
  is taken, and it holds at every type, not almost every type.

Conversely, a mechanism whose interim slopes are nondecreasing and whose utilities have
this form is incentive compatible (`isBIC_of_truthfulUtility_eq`).

Averaging the formula over the agent's own type and exchanging the order of integration
once expresses the expected utility through the utility of the lowest or the highest type:

`E[U] = U(lo) + ∫ Q(s) P(type ≥ s) ds = U(hi) - ∫ Q(s) P(type < s) ds`

(`IsBIC.integral_truthfulUtility_eq_lo`, `…_eq_hi`; the exchange is
`integral_primitive_left`, `…_right`). No density is needed and atoms are allowed, which is
why one formula has `≥` and the other `<`.

In bilateral trade the seller's slope is `-p̄₁` and the buyer's is `p̄₂`. So under incentive
compatibility `p̄₁` is nonincreasing and `p̄₂` nondecreasing; the seller's utility `U₁` is
nonincreasing in the cost and the buyer's utility `U₂` nondecreasing in the value. The seller of the
highest cost `b₁` and the buyer of the lowest value `a₂` are the worst-off types, and
individual rationality comes down to `U₁(b₁) ≥ 0` and `U₂(a₂) ≥ 0`
(`BilateralTrade/WorstOff.lean`, `isIR_iff`).

### Step 4. The virtual surplus identity (`BilateralTrade/VirtualSurplus.lean`, `Identity.lean`)

The *virtual surplus* `VS(p)` of a trade rule `p` is the average of
`(c₂(v₂, 1) - c₁(v₁, 1)) × p` (`virtualSurplus`). It is the expected gains from trade minus
the two expected information rents `E[(F₁/f₁)(v₁) × p]` and `E[((1 - F₂)/f₂)(v₂) × p]`
(`virtualSurplus_eq_gains_sub`).

*The identity* (`virtualSurplus_eq`). For every incentive compatible mechanism with trade
rule `p`,

`U₁(b₁) + U₂(a₂) + E[seller's payment] + E[buyer's payment] = VS(p)`.

*Why.* Step 3 for the seller, with `P(v₁ < s) = F₁(s)`, gives
`E[U₁] = U₁(b₁) + ∫ p̄₁(s) F₁(s) ds`. By Step 2 the integral is
`E[p̄₁(v₁) F₁(v₁)/f₁(v₁)]`, and since `p̄₁` is the average of `p` over the buyer's value,
this is `E[(F₁/f₁)(v₁) × p]` (the tower property of section 3, Step 1). The buyer's side is
the same with `1 - F₂`. On the other hand, the two expected utilities add up to the expected
gains from trade minus the expected payments, by definition. Subtracting gives the identity.
No integration by parts is used.

Under budget balance the payments cancel, so `VS(p) = U₁(b₁) + U₂(a₂)`
(`virtualSurplus_eq_of_isBudgetBalanced`), and under individual rationality `VS(p) ≥ 0`
(`virtualSurplus_nonneg`). The virtual surplus is what is left for the two worst-off types
once the information rents are paid.

### Step 5. Theorem 1: the implementable trade rules (`BilateralTrade/EnvelopeMechanism.lean`, `Implementable.lean`)

*Theorem 1* (`implementable_iff`). A measurable trade rule `p` is the trade rule of an
incentive compatible, individually rational, budget balanced mechanism if and only if
`p̄₁` is nonincreasing on `[a₁, b₁]`, `p̄₂` is nondecreasing on `[a₂, b₂]`, and
`VS(p) ≥ 0`.

Necessity is Steps 3 and 4. For sufficiency the library builds the *envelope mechanism*
(`envelopeMechanism`). For each side on its own, Step 3 says which interim payment a type
must make for its utility to follow the envelope formula from the worst-off type: `g₁(s)`
for a seller who reports `s`, with base point `b₁`, and `g₂(s)` for a buyer, with base
point `a₂`. The envelope mechanism uses the rule `p`, and
at the reported pair the buyer pays the seller `g₂(v₂) - g₁(v₁) - E[g₂]`. What one pays,
the other receives, so the budget balances at every pair of reports. Averaged over the
other side's report, the seller's payment is exactly `g₁` and the buyer's is `g₂` minus a
constant, so by the converse in Step 3 the mechanism is incentive compatible. The
highest-cost seller gets exactly zero, so by the identity the lowest-value buyer gets
exactly `VS(p)`, and the mechanism is individually rational when `VS(p) ≥ 0`
(`exists_mechanism_of_virtualSurplus_nonneg`).

### Step 6. Theorem 2: optimality (`BilateralTrade/TradeRule.lean`, `SecondBest.lean`)

For a weight `α` the *virtual gain* is
`c₂(v₂, α) - c₁(v₁, α) = (v₂ - v₁) - α × (information rent)`, and the rule `p^α` trades,
with probability one, exactly when the virtual gain is nonnegative (`tradeRule`). At
`α = 0` this is the efficient rule, "trade if and only if the cost is at most the value".
A larger `α` trades less (`tradeRule_anti`), and for `α` up to 1, `VS(p^α)` grows with `α`
(`virtualSurplus_tradeRule_mono`).

*The Lagrangian inequality* (`lagrangian_le`). The virtual gain is linear in `α`, so for
every rule `p` the average of (virtual gain at `α`) × `p` equals
`(1 - α) gains(p) + α VS(p)`. At each pair of types, `p^α` makes (virtual gain) ×
(probability of trade) as large as possible: trade for sure when the virtual gain is
nonnegative, never otherwise. So for `α` in `[0, 1]` and every measurable `p`,

`(1 - α) gains(p) + α VS(p) ≤ (1 - α) gains(p^α) + α VS(p^α)`.

*Theorem 2, optimality* (`gains_le_of_virtualSurplus_eq_zero`). If `α` is in `[0, 1]` and
`VS(p^α) = 0`, then every incentive compatible, individually rational, budget balanced
mechanism has expected gains from trade at most `gains(p^α)`.

*Why.* Take such a mechanism, with rule `p`. By Step 4, `VS(p) ≥ 0`. For `α < 1` the
Lagrangian inequality with `VS(p^α) = 0` gives `(1 - α) gains(p) ≤ (1 - α) gains(p^α)`;
divide by `1 - α`. (The paper's Lagrange multiplier is `λ = α/(1 - α)`.) For `α = 1` the
factor `1 - α` is zero and a limit is needed. For `β < 1`, `VS(p^β) ≤ VS(p^1) = 0`, which is
all the argument for `β` uses, so `gains(p) ≤ gains(p^β)`. As `β` rises to 1 the sets where
`p^β` trades shrink to the closed set where `p^1` trades, so `gains(p^β)` tends to
`gains(p^1)` by dominated convergence (`continuousWithinAt_gains_tradeRule`).

*No regularity.* The paper assumes that both virtual types are increasing (*regularity*).
Nothing in this argument uses that. Without it the theorem is still a valid upper bound,
but it does not say that some mechanism attains it: the trade probabilities of `p^α` need
not be monotone, and then Theorem 1 rules out `p^α` itself. Step 7 uses regularity for
exactly this point.

The paper's form of the statement is also proved (`gains_le_of_alloc_eq_tradeRule`): an
incentive compatible, budget balanced mechanism whose rule agrees with `p^α` on the type
box (the product of the two intervals), and in which the highest-cost seller and the
lowest-value buyer get exactly zero, has expected gains at least those of every incentive
compatible, individually rational, budget balanced mechanism. By the identity its rule has
virtual surplus zero, so this follows from the theorem above.

### Step 7. Existence of the weight (`BilateralTrade/Continuity.lean`, `Pivot.lean`, `Existence.lean`, `Overlap.lean`)

It remains to find `α` in `[0, 1]` with `VS(p^α) = 0`. The library applies the intermediate
value theorem to `α ↦ VS(p^α)` on `[0, 1]`, using three facts.

- *Continuity* (`continuousOn_virtualSurplus_tradeRule`). As `α` changes, `p^α` can jump
  only at pairs of types where the virtual gain is exactly zero, a *tie*. Assume the
  seller's virtual cost `c₁(·, 1)` is nondecreasing on `[a₁, b₁]`. For `α < 1`,
  `c₁(v, α) = (1 - α) v + α c₁(v, 1)` is then strictly increasing in `v`, so for each value
  of the buyer at most one cost ties. The cost has a density, so ties have probability zero
  (`prior_tieSet`), and dominated convergence gives continuity at every `α < 1`. At `α = 1`
  continuity from the left is enough, and that always holds (as in Step 6). Only the
  seller's side is used.
- *At `α = 0`* (`virtualSurplus_tradeRule_zero_nonpos`). The *pivot mechanism*
  (`pivotMechanism`) trades exactly when the reported cost is at most the reported value.
  The buyer then pays `max(v₁, a₂)`, the lowest value at which they would still trade, and
  the seller receives `min(v₂, b₁)`, the highest cost at which they would still trade. As in
  a second-price auction, telling the truth is best whatever the other agent reports
  (`isDSIC_pivotMechanism`), and the two worst-off types get exactly zero. If `a₂ ≤ b₁`
  (`B.lo ≤ S.hi` in Lean), the buyer never pays more than the seller receives: when trade
  happens, `v₁ ≤ v₂`, `v₁ ≤ b₁`, `a₂ ≤ v₂` and `a₂ ≤ b₁`, so `max(v₁, a₂) ≤ min(v₂, b₁)`.
  The pivot mechanism uses the efficient rule `p^0`, so the identity of Step 4 reads
  `VS(p^0) = 0 + 0 + (expected payments) ≤ 0`. This replaces the explicit integral of the
  paper, and it is the Myerson–Satterthwaite impossibility in another form: the efficient
  rule cannot be paid for.
- *At `α = 1`* (`virtualSurplus_tradeRule_one_nonneg`). `p^1` trades exactly when its own
  integrand `c₂ - c₁` is nonnegative, so `VS(p^1) ≥ 0`.

So if the seller's virtual cost is monotone and `a₂ ≤ b₁`, some `α` in `[0, 1]` has
`VS(p^α) = 0` (`exists_virtualSurplus_tradeRule_eq_zero`).

*Theorem 2, existence* (`exists_secondBest`). If both virtual types are monotone and
`a₂ ≤ b₁`, there are an `α` in `[0, 1]` and an incentive compatible, individually rational,
budget balanced mechanism whose trade rule is exactly `p^α`, in which the highest-cost
seller and the lowest-value buyer get zero, and whose expected gains from trade are at
least those of every incentive compatible, individually rational, budget balanced
mechanism. The buyer's regularity is used only here: with both virtual types monotone,
`p^α` trades more at a lower cost and at a higher value, so `p̄₁` is nonincreasing, `p̄₂`
is nondecreasing, and the envelope mechanism of Step 5 implements `p^α`.

*Overlap* (`exists_secondBest_of_overlap`). If moreover `a₂ < b₁` and `a₁ < b₂`, then
`0 < α < 1`, so the second-best mechanism is not the efficient one. Both strict signs come
from the corner of the type box where costs are low and values high. The hazard terms
vanish at the lowest cost `a₁` and at the highest value `b₂`, so the virtual gain at
`α = 1` is positive on a rectangle of low costs and high values, which has positive
probability: `VS(p^1) > 0`. And for a number `m`
strictly between `max(a₁, a₂)` and `min(b₁, b₂)`, the pivot mechanism strictly loses money
whenever `v₁ < m < v₂`, which also has positive probability: `VS(p^0) < 0`. The weight alone
already lies in `(0, 1)` under the seller's regularity
(`exists_virtualSurplus_tradeRule_eq_zero_of_overlap`).

### Step 8. The double auction and the uniform example (`BilateralTrade/DoubleAuction.lean`, `Examples/`)

In the double auction of Chatterjee and Samuelson the seller names an ask and the buyer a
bid. If the ask is at most the bid, the object is sold at the average of the two; otherwise
nothing happens. A *Bayesian Nash equilibrium* is a pair of strategies, the ask as a
function of the cost and the bid as a function of the value, such that no type of either
agent gains, on average over the other agent's type, by naming any other real number
(`IsBayesNash`). The strategies are also required to be measurable and bounded on the
intervals (`IsAdmissible`), so that these averages are genuine expectations.

*From equilibrium to mechanism* (`IsBayesNash.isBIC`, `IsBayesNash.isIR`,
`isBudgetBalanced_mechanism`). An equilibrium defines a direct mechanism: each agent reports
a type and the mechanism names that type's ask or bid. Reporting another type is one
particular deviation, so the mechanism is incentive compatible. Each agent can avoid trade
by an extreme ask or bid, which is worth zero, so in equilibrium every type gets at least
zero: the mechanism is individually rational. The buyer pays the seller the price, so the
budget balances at every pair of reports.

*The uniform example* (`Examples/UniformBilateralTrade.lean`). Let cost and value be
uniform on `[0, 1]`. The hazard terms are `v` and `1 - v`, so on `[0, 1]` the virtual cost
is `(1 + α) v` and the virtual value is `(1 + α) v - α`. Both increase, and on the type box
the rule `p^(1/3)` trades exactly when the value exceeds the cost by at least `1/4`
(`tradeRule_third_eq_one_iff`).

*The linear equilibrium* (`UniformLinearStrategies.lean`, `UniformBuyerBestResponse.lean`,
`UniformSellerBestResponse.lean`). The strategies of Chatterjee and Samuelson are

`ask = 2/3 × cost + 1/4` and `bid = 2/3 × value + 1/12`,

and the ask is at most the bid exactly when value − cost ≥ 1/4. They form an equilibrium
(`isBayesNash`). For a buyer of value `v` who bids `b` against the linear ask, the proof
computes the expected payoff as a function of `b` (three polynomial pieces) and shows that
it is at most `max(v - 1/4, 0)²/2`, with equality at the linear bid. The seller's side is
the same with `max(3/4 - v, 0)²/2` for a seller of cost `v`. Deviations to every real
number are covered, not only to the bids of other types.

*The second best* (`UniformDoubleAuction.lean`). So the induced mechanism
(`linearMechanism`) is incentive compatible, individually rational and budget balanced,
its trade rule is `p^(1/3)` on the type box, and its worst-off types, the seller of cost 1
and the buyer of value 0, get exactly zero. By the identity, `VS(p^(1/3)) = 0`
(`virtualSurplus_tradeRule_third`), and Theorem 2 with `α = 1/3` applies: no incentive
compatible, individually rational, budget balanced mechanism has larger expected gains
from trade (`gains_le`). The gains need no double integral. Under budget balance they are
the sum of the two expected utilities,

`∫ from 0 to 1 of max(3/4 - v, 0)²/2 dv + ∫ from 0 to 1 of max(v - 1/4, 0)²/2 dv = 9/128 + 9/128 = 9/64`

(`gains_linearMechanism`, `gains_tradeRule_third`). `linearMechanism_isSecondBest` collects
all of this in one statement. For comparison, trading whenever the value is at least the
cost gives `E[max(value - cost, 0)] = 1/6`, and no trade rule gives more
(`gains_tradeRule_zero`, `gains_le_one_sixth`, in `Examples/UniformFirstBest.lean`). The
second best achieves `27/32`, about 84%, of it (`gains_linearMechanism_div`,
`gains_le_mul_firstBest`).

### Where the Lean statements differ from the paper

- *Optimality needs no regularity.* `gains_le_of_virtualSurplus_eq_zero` assumes only that
  `α` is in `[0, 1]` and `VS(p^α) = 0`. It is an upper bound; that a mechanism attains it is
  proved under regularity (`exists_secondBest`).
- *Existence under weaker hypotheses.* The weight `α` exists under the seller's regularity
  alone and `a₂ ≤ b₁` (`exists_virtualSurplus_tradeRule_eq_zero`); the mechanism needs the
  buyer's regularity as well (`exists_secondBest`). The condition `a₂ ≤ b₁` allows
  intervals that only touch, and then `α = 0` is possible. Strict overlap of the intervals
  is used only to get `0 < α < 1`.
- *The double auction equals `p^(1/3)` on the type box only.* `linearMechanism_isSecondBest`
  states that the equilibrium rule and `p^(1/3)` agree at every pair of types in
  `[0, 1] × [0, 1]`. Outside the box the virtual types are not given by the formulas above
  (Step 2) and the two rules can differ; the box has probability one, so no expectation is
  affected.
- *Uniqueness is not claimed.* The library shows that `p^α` is optimal, not that it is the
  only optimal rule.
- *Direct mechanisms.* As in the paper's Theorem 2, the comparison is with incentive
  compatible direct mechanisms. That this also covers the equilibria of every bargaining
  game (the revelation principle) is proved only for the double auction (Step 8).
- *The model.* Incentive compatibility and individual rationality hold at every type;
  budget balance is ex post on the type box; randomized trade rules are allowed; densities
  are continuous and positive on the intervals; equilibrium strategies are measurable and
  bounded.
- *Impossibility.* The impossibility of efficient trade under overlap follows from
  `VS(p^0) < 0` and Theorem 1, but it is not stated as a separate theorem.

## 6. The free-rider theorem for public goods, step by step

A public good, such as a bridge or a park, serves every agent at once. Building it costs
money, which has to come from the agents' payments. Each agent privately knows what the good
is worth to them, and nobody can be made to pay more than it is worth to them. Theorem 2 of
Mailath and Postlewaite (1990, p. 357) says the following. Suppose the cost exceeds the sum
of the lowest possible values by at least a fixed amount per agent (their condition (iv)),
and the distributions are regular, with densities bounded below and values bounded above
(conditions (i) to (iii)). Then the largest probability that the good is provided, over all
incentive compatible, individually rational mechanisms whose payments cover the cost in
expectation, tends to zero as the number of agents grows. Rob (1989, Theorems 2 and 3)
studied a firm that must compensate residents for pollution: under his assumptions, for the
firm's profit-maximizing settlement mechanism, the probability of building when building is
efficient, and the ratio of realized to potential welfare, tend to zero.

The library proves a quantitative form: a bound on the provision probability for every
number of agents, of order `1/n`, from which the limit follows. The proof reuses the
envelope formula of section 5 for each agent, adds one fact about the mean of the virtual
value, and ends with one pointwise inequality. The subsection "Closer to the printed
statements" then proves their Theorem 2 as printed, for continuous densities, the first part
of their Corollary, and, by a change of sign, Rob's Theorems 2 and 3 when the firm's profit per
resident lies between the mean and the highest damage.

### Step 1. The model (`PublicGood/Basic.lean`)

There is a finite set of agents; the statements about `n` agents use `Fin n`. The value
`θᵢ` of agent `i` is drawn independently from a distribution `Fᵢ` with a continuous positive
density `fᵢ` on an interval `[loᵢ, hiᵢ]`. The distributions may differ between agents. An
alternative is a *provision probability* `x` between 0 and 1, worth `x × t` to an agent of
value `t`, so a public good is an environment of the general model of section 2
(`PublicGood.env`). A *provision rule* `ρ` gives the probability of provision at each
profile of reports; randomized rules are allowed. Agent `i` pays `tᵢ(θ)`, which depends on
the reports only, not on whether the good is in the end provided, so the agent's utility is
`ρ(θ) × θᵢ - tᵢ(θ)`. Incentive compatibility and individual rationality are the library's
notions, at every type of the interval. As everywhere in the library, the provision rule and
the payments are measurable and the payments integrable, so that expected payments exist;
the payments need not be bounded.

Write `P = E[ρ]` for the probability that the good is provided (`provisionProb`), and
`Qᵢ(s)` for the probability of provision when agent `i` reports `s` and the others tell the
truth (the interim slope of section 3).

*The cost.* The good costs `C`, which is incurred only when the good is provided. The cost
is not part of the environment. It enters through the budget constraint `CoversCost M C`:

`C × P ≤ E[t₁] + … + E[tₙ]`,

that is, expected payments cover the expected cost. This is *ex ante* budget balance, and
with an inequality: the mechanism may run a deficit at some profiles if it makes up for it
at others, and it may keep money left over. Ex post budget balance asks more: at every
profile the payments cover the cost incurred there on average, `C × ρ(θ) ≤ t₁(θ) + … + tₙ(θ)`
(for a rule that either provides the good or not, the cost itself whenever it is provided).
Averaging over profiles turns this into `CoversCost` (`coversCost_of_forall_le`). So the ex
ante constraint is weaker than ex post balance and implied by it, and a bound proved under
the weaker constraint applies to every mechanism that balances its budget ex post. The
library's `IsBudgetBalanced` (payments adding up to zero) is a different notion and is not
used here.

### Step 2. The virtual value and its mean (`Probability/VirtualMoments.lean`)

The *virtual value* of agent `i` is the buyer's virtual value of section 5 at `α = 1`:

`ψᵢ(v) = v - (1 - Fᵢ(v))/fᵢ(v)`

(`(F i).virtualValue 1`). It is what an agent of value `v` is worth to the designer once the
rent that keeps the higher types truthful is subtracted. Its key property is

`E[ψᵢ] = loᵢ`

(`integral_virtualValue_one`). *Why.* By the identity of section 5, Step 2, the average of
the hazard term is an integral of the survival function,
`E[(1 - F(v))/f(v)] = ∫ from lo to hi of (1 - F(s)) ds`, and that integral is `E[v] - lo`
(the mean through the distribution function). So `E[ψ] = E[v] - (E[v] - lo) = lo`. In words:
from an agent who is served for sure, a designer can collect on average no more than the
value of the lowest type. No integration by parts is used, and no regularity: `ψ` need not be
increasing.

The hazard term is continuous, so `ψᵢ` is bounded on the interval and has moments of every
order. Its variance is `Var ψᵢ = E[(ψᵢ - loᵢ)²]` (`variance_virtualValue_one`). The bound of
Step 5 is made of these variances.

### Step 3. Payments are at most the virtual surplus (`Mechanism/OwnType.lean`, `PublicGood/Revenue.lean`)

The argument is that of section 5, Step 4, with `n` agents who are each in the position of
the buyer there.

The envelope formula at every type (section 5, Step 3), averaged over the agent's own value,
gives the expected utility of agent `i` under an incentive compatible mechanism:

`E[Uᵢ] = Uᵢ(loᵢ) + ∫ from loᵢ to hiᵢ of Qᵢ(s) (1 - Fᵢ(s)) ds`.

Because the law has a density, the integral is `E[Qᵢ(θᵢ) (1 - Fᵢ(θᵢ))/fᵢ(θᵢ)]`. And `Qᵢ` is
the average of `ρ` over the other agents' values, so conditioning on the own value turns this
into an expectation over whole profiles, `E[ρ(θ) (1 - Fᵢ(θᵢ))/fᵢ(θᵢ)]`
(`Environment.integral_q_mul_apply`, a general lemma: the slope of an allocation rule weighted
by a function of the own type has the same expectation as the interim slope weighted by that
function). On the
other hand `E[Uᵢ] = E[ρ(θ) θᵢ] - E[tᵢ]` by definition. Subtracting,

`E[tᵢ] = E[ρ(θ) ψᵢ(θᵢ)] - Uᵢ(loᵢ)`

(`expectedPayment_eq`). Adding up over the agents,

`E[t₁] + … + E[tₙ] + U₁(lo₁) + … + Uₙ(loₙ) = VS(ρ)`

(`sum_expectedPayment_add`), where `VS(ρ) = E[ρ(θ) (ψ₁(θ₁) + … + ψₙ(θₙ))]` is the *virtual
surplus* of the provision rule (`virtualSurplus`). Individual rationality of the lowest types
gives the first headline theorem,

`E[t₁] + … + E[tₙ] ≤ VS(ρ)`

(`sum_expectedPayment_le_virtualSurplus`), with equality when every lowest type gets exactly
zero (`sum_expectedPayment_eq_virtualSurplus`). Only the lowest type of each agent is used
(`sum_expectedPayment_le_virtualSurplus_of_nonneg`); as for the buyer in section 5, it is the
worst-off type. No derivative is taken, and nothing holds only almost everywhere.

### Step 4. Centring the virtual values (`PublicGood/Centred.lean`)

Each `ψᵢ` has mean `loᵢ`, so split it as `loᵢ + (ψᵢ - loᵢ)` and write

`Z(θ) = (ψ₁(θ₁) - lo₁) + … + (ψₙ(θₙ) - loₙ)`

(`centredVirtualSum`). Then

`VS(ρ) = (lo₁ + … + loₙ) × P + E[ρ Z]`

(`virtualSurplus_eq_add`): every agent contributes its lowest value whenever the good is
provided, and anything more must come from providing the good when `Z` is high. `Z` is a sum
of independent terms with mean zero, so the cross terms of its square average to zero and

`E[Z²] = Var ψ₁ + … + Var ψₙ`

(`integral_sq_centredVirtualSum`). In Lean this is mathlib's formula for the variance of a
sum over a product of probability spaces (`variance_sum_pi`), restated pointwise
(`variance_sum_comp_eval_pi`).

### Step 5. The bound on the provision probability (`MeasureTheory/SecondMoment.lean`, `PublicGood/Bound.lean`)

Take an incentive compatible, individually rational mechanism with rule `ρ` that covers a
cost `C` larger than the sum of the lowest values. Steps 3 and 4 give

`C × P ≤ E[t₁] + … + E[tₙ] ≤ VS(ρ) = (lo₁ + … + loₙ) × P + E[ρ Z]`,

that is, `D × P ≤ E[ρ Z]` with `D = C - (lo₁ + … + loₙ) > 0`.

*The pointwise inequality.* Since `ρ` lies between 0 and 1, `ρ² ≤ ρ`, so at every profile

`0 ≤ (D ρ - Z)² = D² ρ² - 2 D ρ Z + Z² ≤ D² ρ - 2 D ρ Z + Z²`, that is, `2 D ρ Z ≤ D² ρ + Z²`.

Averaging gives `2 D E[ρ Z] ≤ D² P + E[Z²]`, and with `D P ≤ E[ρ Z]` this becomes
`2 D² P ≤ D² P + E[Z²]`. So

`P ≤ (Var ψ₁ + … + Var ψₙ) / (C - lo₁ - … - loₙ)²`

(`MeasureTheory.integral_le_integral_sq_div_sq` for the general step, `provisionProb_le` for
the headline). No square root and no Hölder inequality are needed. The same pointwise
inequality with a free multiplier gives the Cauchy–Schwarz bound `E[ρ Z]² ≤ P × E[Z²]`; it is
proved (`sq_integral_coe_mul_centredVirtualSum_le`) but not used.

*Per capita.* With `n` agents whose values all have the distribution `F`, with lowest value
`lo`, and a cost of `c > lo` per agent, `C = n c`, the sum of the variances is `n Var ψ` and
`D = n (c - lo)`, so

`P ≤ n Var ψ / (n (c - lo))² = Var ψ / (n (c - lo)²)`

(`provisionProb_le_perCapita`). This statement assumes `n ≥ 1`. With no agents the cost
`n c` is zero, providing the good for sure costs nothing and meets every hypothesis, while
the right side is `0` by Lean's convention `x / 0 = 0`. The form with a general cost
`C > n lo`, `P ≤ n Var ψ / (C - n lo)²`, needs no such hypothesis (`provisionProb_le_iid`).

*The rate.* The bound is of order `1/n`. The cruder estimate
`E[ρ Z] ≤ E|Z| ≤ √E[Z²] = √(n Var ψ)` would give only `1/√n`. The gain comes from `ρ² ≤ ρ`:
the weight `ρ`, which must be large for the good to be provided often, also multiplies `Z`.
Mailath and Postlewaite's Theorem 2 states no rate; their Appendix 1 (p. 363) proves the rate
`n^(-1/4)` under different hypotheses (no densities, values in a common bounded interval, a
gap over quantiles). The `1/n` here comes from the argument above; where both results apply
it is the faster rate, and it is not claimed to be sharp.

*Different distributions* (`provisionProb_le_of_variance_le`). If there are `N ≥ 1` agents,
every `Var ψᵢ` is at most `V`, and the cost exceeds the sum of the lowest values by at least
`N δ` with `δ > 0`, then `P ≤ V / (N δ²)`.

*The condition on the cost cannot be dropped* (`PublicGood/Constant.lean`). If `C` is at most
the sum of the lowest values, provide the good for sure and charge every agent `loᵢ`, whatever
the reports. The reports do not matter, so the mechanism is incentive compatible; every type
gets `θᵢ - loᵢ ≥ 0`; the payments add up to at least `C`; and `P = 1`
(`exists_isBIC_isIR_coversCost_provisionProb_eq_one`). In the per-capita form: the cost per
agent must exceed the lowest value. At the other extreme, never providing the good and
charging nothing meets all the hypotheses, for every cost (`exists_isBIC_isIR_coversCost`).

### Step 6. The limit theorem (`PublicGood/Limit.lean`)

*The free-rider theorem* (`tendsto_provisionProb_zero`). Fix a distribution `F` with lowest
value `lo` and a cost `c > lo` per agent. For each `n` take any mechanism for `n` agents with
values drawn independently from `F` that is incentive compatible, individually rational and
covers the cost `n c`. Then the probability that the good is provided tends to zero as `n`
tends to infinity.

*Why.* For `n ≥ 1`, Step 5 gives `0 ≤ Pₙ ≤ (Var ψ / (c - lo)²) / n`, and the right side tends
to zero.

Nothing is assumed about the mean value. In particular the theorem covers costs `c` below the
mean value `E[v]`, where providing the good is worth its cost with probability tending to one
(Step 7).

*Different distributions* (`tendsto_provisionProb_zero_of_variance_le`). The distributions may
differ between agents and change with `n`: for each `n` let the `n` agents have distributions
`F_{n,1}, …, F_{n,n}` and let the good cost `Cₙ`. Suppose every virtual value has variance at
most one constant `V`, and that for all large `n` the cost exceeds the sum of the lowest values
by at least `n δ`, for one `δ > 0`. Then for any sequence of incentive compatible,
individually rational mechanisms that cover the costs, the provision probability tends to
zero. The identically distributed theorem is the case `V = Var ψ`, `δ = c - lo`, `Cₙ = n c`,
and is proved that way. Versions in which the mechanisms need to have the three properties
only for large `n` are also proved (`tendsto_provisionProb_zero_of_variance_le_of_eventually`,
`tendsto_provisionProb_zero_of_eventually`).

### Step 7. The efficient benchmark (`PublicGood/Efficient.lean`)

This file says what efficient provision would achieve. None of the steps above depends on it.

- *The threshold rule* (`thresholdRule C`) provides the good exactly when the sum of the
  values is at least the cost. At every profile it makes the surplus
  `x × (θ₁ + … + θₙ - C)` as large as possible among all provision probabilities `x`
  (`mul_sub_le_thresholdRule_mul_sub`), and the probability that it provides the good is the
  probability that `θ₁ + … + θₙ ≥ C` (`provisionProb_thresholdRule`).
- *Chebyshev's inequality* (`measureReal_sum_lt_le`). With `n ≥ 1` values drawn independently
  from `F` and a cost `c` per agent below the mean `E[v]`, the probability that the sum of the
  values falls short of `n c` is at most `Var v / (n (E[v] - c)²)`.
- *The weak law of large numbers* (`tendsto_provisionProb_thresholdRule`). Hence, if
  `c < E[v]`, the threshold rule for the cost `n c` provides the good with probability tending
  to one.

So when `lo < c < E[v]`, efficient provision becomes almost certain, while by Step 6 every
incentive compatible, individually rational mechanism that covers the cost provides the good
with probability tending to zero. The library proves the two limits separately. It does not
state their comparison, or the resulting loss of expected surplus, as one theorem; nor does it
state the consequence that for all large `n` no such mechanism uses the threshold rule.

### Step 8. Uniform values (`Examples/UniformPublicGood.lean`)

Let every value be uniform on `[0, 1]`. Then `F(v) = v` and `f(v) = 1`, the hazard term is
`1 - v`, and on `[0, 1]`

`ψ(v) = v - (1 - v) = 2v - 1`

(`virtualValue_one_eq`). Its mean is `0`, the lowest value, as Step 2 says, and its variance
is

`Var ψ = ∫ from 0 to 1 of (2u - 1)² du = 1/3`

(`variance_virtualValue_one`; the substitution `x = 2u - 1` turns the integral into half of
`∫ from -1 to 1 of x² dx`). With `n ≥ 1` agents and a cost `c > 0` per agent, Step 5 gives

`P ≤ (1/3) / (n c²) = 1/(3 n c²)`

(`Uniform.provisionProb_le`). For example, with 100 agents and a cost of `1/4` each, every
incentive compatible, individually rational mechanism that covers the cost provides the good
with probability at most `4/75`, about 5% (an `example` in the file). The mean value is `1/2`
(`mean_eq`), so for `c < 1/2` the threshold rule provides the good with probability tending to
one (`Uniform.tendsto_provisionProb_thresholdRule`). At 100 agents and `c = 1/4`, Chebyshev's
inequality of Step 7, with the variance `1/12` of a uniform value, puts that probability at
`1 - 1/(12 n (1/2 - c)²) = 1 - 1/75 = 74/75` or more, above 98%
(`Uniform.provisionProb_thresholdRule_hundred`, `…_hundred_gt`, in
`Examples/UniformPublicGoodBound.lean`).
Never providing the good meets the hypotheses for every `n` and every `c` (an `example`).

### Closer to the printed statements (`Probability/DensityBound.lean`, `PublicGood/MailathPostlewaite.lean`, `PublicGood/Subsidy.lean`, `PublicGood/EfficientHeterogeneous.lean`, `PublicGood/Settlement/`)

Steps 1 to 8 assume a bound on the variances of the virtual values and speak of one mechanism
at a time. Mailath and Postlewaite state their theorem with a lower bound on the densities
and with the largest provision probability over all mechanisms. The files of this subsection
bring the statements to that form, add their Corollary and the second part of their theorem
for different distributions, and carry the bound over to Rob's model.

*The density bound* (`variance_virtualValue_one_le_of_le_pdf`). Suppose the density is at
least `κ > 0` on the whole interval (their condition (ii)). Then the distribution function
climbs at least at the rate `κ`, so `F(v) ≥ κ (v - lo)` (`mul_sub_lo_le_cdf`); at `v = hi`,
where `F = 1`, this says that the interval has length at most `1/κ`
(`hi_sub_lo_le_of_le_pdf`). The hazard term `(1 - F(v))/f(v)` is at most `(1 - F(v))/κ`.
Together, at every value `v` of the interval,

`-(1 - F(v))/κ ≤ ψ(v) - lo ≤ F(v)/κ`,

so the virtual value stays within `1/κ` of the lowest value (`abs_virtualValue_one_sub_lo_le`).
Since `lo` is the mean of `ψ` (Step 2), the variance of `ψ` is at most `1/κ²`. No monotonicity
of `ψ` is used, and nothing about where the interval lies. The same length bound gives the
value itself a variance of at most `1/(4κ²)` (`variance_id_le_of_le_pdf`, by Popoviciu's
inequality from mathlib). The constant `1/κ²` is not sharp: the uniform distribution on
`[0, 1/κ]` has `Var ψ = 1/(3κ²)`.

*Theorem 2 in supremum form* (`maxProvisionProb`, `tendsto_maxProvisionProb_zero_of_lt_pdf`).
Their `r(n)` is the supremum of the provision probability over the incentive compatible,
individually rational mechanisms of the `n`-agent economy that cover the cost. The library's
`maxProvisionProb F C` is the same supremum. The set of these probabilities is never empty,
since never providing the good is always allowed, and it lies in `[0, 1]`, so the supremum
exists. The library's class of mechanisms is larger than theirs (their taxes are nonnegative
and paid only on provision), so its supremum is at least theirs, and a limit of zero here
gives theirs. With the density bound, Step 5 applies to every such mechanism with
`V = 1/κ²`: if the cost exceeds the sum of the lowest values by at least `n ε` (their
condition (iv)), then

`r(n) ≤ 1/(κ² ε² n)`

(`maxProvisionProb_le_of_le_pdf`), so `r(n)` tends to zero. Only (ii) and (iv) are assumed,
for every `n ≥ 1`: not (i), an increasing virtual value, and not (iii), a common upper bound on
the values. Conversely, if the cost is at most the sum of the lowest values, then `r = 1`
(`maxProvisionProb_eq_one`), so the gap in (iv) cannot be dropped.

*The Corollary, first part* (`frequently_lt_subsidy_of_not_tendsto`). A subsidy of `s` per
agent, paid when the good is provided, lowers the cost of the `n`-agent economy from `Cₙ` to
`Cₙ - n s` (Mailath and Postlewaite, p. 358). Write `gₙ = (Cₙ - lo₁ - … - loₙ)/n` for the gap
between the cost per agent and the average lowest value. If the subsidy stays below `gₙ` by a
fixed `δ > 0`, the subsidised cost still exceeds the sum of the lowest values by `n δ`, and the
supremum `r*(n, sₙ)` tends to zero as above. Turned around: if `r*(n, sₙ)` does not tend to
zero, then for every `δ > 0` the subsidy exceeds `gₙ - δ` for infinitely many `n`. This is
their `lim sup (sₙ - gₙ) ≥ 0`, written without a `lim sup`. Only (ii) is assumed. The second
part of the Corollary, that the efficient rule can be paid for with a subsidy close to `gₙ`,
needs the sufficiency half of their Theorem 1 (a provision rule with nondecreasing interim
provision probabilities whose expected virtual surplus covers the cost can be paid for) and
is not proved.

*Efficient provision for different distributions*
(`tendsto_provisionProb_thresholdRule_of_variance_le`, `tendsto_measureReal_sum_gt_of_lt_pdf`).
Step 7 used identically distributed values. Chebyshev's inequality works as well for a sum of
independent values with different distributions, as long as every variance is at most one
constant `s`: if the sum of the means exceeds the cost by at least `n δ`, the sum of the values
is at most the cost with probability at most `s/(n δ²)` (`measureReal_sum_le_le`, from the
one-sided bounds of `MeasureTheory/Chebyshev.lean`). So efficient provision has probability
tending to one. Under their condition (ii) one can take `s = 1/(4κ²)`, and their condition (v)
is the gap: this is the second part of their Theorem 2, again without (i), (iii) and (iv).
Their efficient rule provides the good when the sum of the values exceeds the cost, the
library's threshold rule when it is at least the cost; both are covered.

*Rob's settlement model* (`Settlement/Basic.lean`). A firm earns `R` if it operates a plant.
Operating causes the damage `xᵢ` to resident `i`; each resident knows their own damage, and
the damages are independent with distributions `Gᵢ` on intervals `[x̲ᵢ, x̄ᵢ]`. A mechanism
decides how likely the plant is to operate, `p(x)`, and pays each resident a compensation
`cᵢ(x)`, so the resident's utility is `cᵢ(x) - p(x) xᵢ` (Rob's (2.12)). Incentive
compatibility and individual rationality are his (2.13) and (2.14), and the firm's expected
profit is `E[p R - c₁ - … - cₙ]` (`expectedProfit`, his (3.1)). `Settlement.env` is this model
as an environment of section 2: an alternative is a probability of operating.

*The change of sign* (`toPublicGood`). Write `θᵢ = -xᵢ`. A damage is then a negative value, a
compensation a negative payment, and the profit `R` a negative cost `-R`. The values `-xᵢ` have
the reflected distributions, with lowest value `-x̄ᵢ`. Incentive compatibility and individual
rationality carry over, the probability of operating becomes the provision probability, and
nonnegative expected profit becomes `CoversCost` at the cost `-R` (`isBIC_toPublicGood`,
`isIR_toPublicGood`, `provisionProb_toPublicGood`, `coversCost_toPublicGood_iff`). The virtual
value of `-x` is minus Rob's *virtual cost* `x + G(x)/g(x)`, whose mean is `x̄`
(`Probability/ReflectLaw.lean`, `Probability/VirtualCostMoments.lean`).

*What follows* (`Settlement/Bound.lean`, `Efficiency.lean`, `Welfare.lean`,
`WelfareLimit.lean`). Step 5 now reads: with `n ≥ 1` residents whose damages all have the
distribution `G`, with highest damage `x̄`, and a profit of `r < x̄` per resident, every
incentive compatible, individually rational mechanism with nonnegative expected profit
operates the plant with probability at most

`τ² / (n (x̄ - r)²)`,

where `τ²` is the variance of the virtual cost (`buildProb_le_perCapita`); so that
probability tends to zero (`tendsto_buildProb_zero`). Rob's rule `p*`, which operates when
the sum of the virtual costs is at most `R` (his (3.5)), obeys the same bound, by Chebyshev's
inequality directly (`buildProb_virtualRule_le`). When `r` lies above the mean damage `μ`,
operating is efficient (`x₁ + … + xₙ ≤ n r`) with probability at least
`1 - σ²/(n (r - μ)²)`, with `σ²` the variance of a damage (`one_sub_le_measureReal_sum_le`).
For `μ < r < x̄` this gives:

- *Rob's Theorem 2* (`tendsto_cond_virtualRule_zero`): the probability that `p*` operates the
  plant, given that operating is efficient, tends to zero, since it is at most the
  probability of operating divided by the probability that operating is efficient. The same
  holds for every incentive compatible, individually rational mechanism with nonnegative
  expected profit (`tendsto_setIntegral_alloc_div_zero`).
- *Rob's Theorem 3* (`abs_gains_div_potentialGains_le_perCapita`,
  `tendsto_gains_div_potentialGains_zero`): the realized gains from trade, the firm's profit
  plus the residents' expected utilities (`expectedProfit_add_sum_integral_truthfulUtility`),
  are at most `n (x̄ - x̲)` times the probability of operating, while the potential gains are
  at least `n (r - μ)`. So the ratio of realized to potential gains is at most
  `(x̄ - x̲) τ² / (n (x̄ - r)² (r - μ))` in absolute value and tends to zero, for every such
  mechanism and for `p*` (`tendsto_gains_virtualRule_div_potentialGains_zero`).

Rob's assumptions A.1 (an increasing virtual cost), A.3 and A.4 are not used.

*What does not follow.* Rob places no budget constraint on the firm; here nonnegative
expected profit is a hypothesis of every statement about all mechanisms (it holds for his
optimal mechanism, since the firm can choose not to operate, p. 318). The statements about
`p*` need no such hypothesis, but the library does not show that `p*` is incentive compatible
or optimal (his Theorem 1). When `r` is at most the mean damage, the probability that
operating is efficient, and the potential gains per resident, are not bounded below by the
weak law, and a bound of order `1/n` on the probability of operating says nothing about the
ratios; his Theorems 2 and 3 in that range are not covered. Nor is his Theorem 4, on the
firm's share of the surplus. The densities are continuous and positive on the closed
interval, as everywhere in the library; of Rob's family `F(x) = x^θ` only the uniform case
`θ = 1` qualifies.

### Where the Lean statements differ from the paper

The comparison below was made against the original articles (Mailath and Postlewaite, Review
of Economic Studies 57 (1990) 351-367; Rob, Journal of Economic Theory 47 (1989) 307-333).

- *Mailath and Postlewaite's Theorem 2* (p. 357) has five conditions: (i) an increasing
  virtual value, (ii) densities bounded below by one constant, (iii) values bounded above by
  one constant, (iv) a cost above the sum of the lowest values by a fixed amount per agent,
  and (v), for its second part, a cost below the sum of the mean values by a fixed amount per
  agent. Distributions may differ across agents and change with `n`.
- *What the library covers.* `tendsto_provisionProb_zero_of_variance_le` implies the first
  part of Theorem 2 for continuous densities, without (i) and (iii), with (ii) replaced by a
  bound on the variances of the virtual values, which (ii) implies, and with (iv) needed only
  for large `n`. The printed statement itself, with (ii) and the supremum `r(n)`, is
  `tendsto_maxProvisionProb_zero_of_lt_pdf`; the second part, under (ii) and (v) and for
  different distributions, is `tendsto_measureReal_sum_gt_of_lt_pdf`; the first part of the
  Corollary (p. 358) is `frequently_lt_subsidy_of_not_tendsto` (previous subsection). All
  three are for continuous densities and do not assume (i) or (iii).
- *Densities that are not continuous.* Their densities need not be continuous (their own
  example on p. 356 uses a step density). The modules `Auctions/PublicGood/General` repeat
  the revenue identity, the bound and the limit for a value law with a square integrable
  *hazard term*, a function whose expectations give the integrals against the survival
  function (`HazardLaw`); no density or continuity is assumed. Measurable densities bounded
  below by `κ` (`LowerBoundedDensity`) and laws that give every set at least `κ` times its
  length in the interval, atoms allowed (`LowerBoundedLaw`), are hazard laws whose virtual
  value has variance at most `1/κ²`, so the first part of Theorem 2 holds for them
  (`General.tendsto_maxProvisionProb_zero_of_le_pdf`,
  `General.tendsto_maxProvisionProb_zero_of_smul_volume_le`).
- *What it does not cover.* The second part of Theorem 2 and the first part of the
  Corollary are proved for continuous densities only; and the second part of their
  Corollary, on implementing the efficient rule with a subsidy, is not proved.
- *Their Appendix 1* (p. 363) drops regularity and densities and gives the rate `n^(-1/4)`,
  under values in a common bounded interval and a gap over quantiles.
- *A bound at every `n`.* The library proves an explicit bound on the provision probability
  for every number of agents, of order `1/n`, and derives the limit from it. The rate comes
  from the argument of Step 5 (see the rate paragraph there for the comparison with Appendix 1).
- *The budget.* The budget constraint is ex ante and an inequality (`CoversCost`), as in
  Mailath and Postlewaite's Theorem 2 (their condition (BB), p. 354). It is implied by
  covering the cost at every profile (`coversCost_of_forall_le`), so the theorems apply to
  mechanisms that balance the budget ex post. Their values and taxes are nonnegative and
  taxes are paid only on provision (p. 353); here values may be negative and payments are
  arbitrary. The cost is paid by the designer and
  enters only through this constraint; payments depend on the reports only.
- *Individual rationality* is used only for the lowest type of each agent
  (`provisionProb_le_of_nonneg`); the headline statements assume it at every type. Under
  incentive compatibility the two are equivalent, as Mailath and Postlewaite note (p. 355).
- *No regularity.* No statement assumes that the virtual value is increasing. Mailath and
  Postlewaite's Theorem 2 assumes it (condition (i)); their Appendix 1 does not.
- *Different distributions.* The bound holds for any finite family of distributions. The
  limit holds for distributions that change with `n` and a cost that need not be proportional
  to `n`, provided the variances of the virtual values are bounded and the cost exceeds the sum
  of the lowest values by a fixed amount per agent.
- *`n ≥ 1`* is assumed in the per-capita bound; without it the statement is false in Lean
  (Step 5).
- *The model.* Incentive compatibility and individual rationality hold at every type;
  densities are continuous and positive on the intervals; randomized provision rules are
  allowed; provision rules and payments are measurable and payments integrable, not
  necessarily bounded. The comparison is with direct mechanisms; the revelation principle is
  not formalized for public goods.
- *The efficient benchmark* and the free-rider limit are proved separately (Step 7); their
  comparison is not stated as one theorem.
- *Rob's setting*, the settlement of pollution claims, is formalized as an environment
  (`Settlement.env`) and turned into a public-good problem by the change of sign of the
  previous subsection: values `-x` (minus the damage), payments equal to minus the
  compensations and the cost `-n r` (minus the firm's profit). The statements about every
  mechanism assume nonnegative expected profit, which Rob does not impose. His Theorems 2
  and 3 are proved when the profit per resident `r` lies between the mean and the highest
  damage, without his assumptions A.1, A.3 and A.4, and not when `r` is at most the mean
  damage; his Theorem 4, and the incentive compatibility and optimality of his rule `p*`
  (his Theorem 1), are not formalized.

## 7. Auctions with affiliated signals, step by step

One object is sold to several bidders. Before bidding, each bidder privately observes a
*signal*, a number that carries information about what the object is worth. Unlike in the
previous sections, the value of the object to a bidder may depend on the other bidders'
signals as well (a tract of land with oil under it is worth about the same to everybody, and
each bidder's survey is one estimate of it), and the signals need not be independent. Milgrom
and Weber assume that the signals are *affiliated*: roughly, a high signal for one bidder makes
high signals for the others more likely. They show that bidding a certain value is an
equilibrium of the second-price auction, give an equilibrium of the first-price auction, and
prove that the second-price auction brings the seller at least as much expected revenue as the
first-price auction.

The library follows the presentation in Krishna's *Auction Theory*, Chapter 6, which looks at
the auction from the position of one bidder and needs only two variables: the bidder's own
signal `X` and the highest of the rivals' signals `Y`. It proves:

1. Under affiliation, a higher own signal makes the highest rival signal larger, in the sense
   of the reverse hazard rate and in the sense of first-order stochastic dominance
   (`SignalDensity.IsAffiliated.revHazard_mono`, `IsAffiliated.condCdf_anti`).
2. If the value is strictly increasing in the own signal, bidding `v(x, x)` is an equilibrium
   of the second-price auction (`SymmetricAuction.isEquilibrium_secondPrice`). This does not
   need affiliation.
3. Under affiliation, and if the value is strictly increasing in the own signal, Krishna's bid
   `b₁(x) = ∫ from 0 to x of v(y, y) dL(y | x)` is an equilibrium of the first-price auction
   (`isEquilibrium_firstPrice`).
4. Under affiliation, every type of bidder expects to pay at least as much in the second-price
   auction as in the first-price auction, so the expected revenue is at least as high
   (`firstPricePayment_le_secondPricePayment`, `firstPriceRevenue_le_secondPriceRevenue`).
   With independent signals the payments are equal
   (`firstPricePayment_eq_secondPricePayment`, `firstPriceRevenue_eq_secondPriceRevenue`).
   Under strict affiliation, with a value strictly increasing in the own signal, the
   inequalities are strict (`firstPricePayment_lt_secondPricePayment`,
   `firstPriceRevenue_lt_secondPriceRevenue`).

The proofs use one fact from calculus: a function that is continuous on a closed interval and
whose derivative has a sign on the open interval is monotone. No derivative of the value or of
the density is taken, there are no Stieltjes integrals, and every statement holds at every
signal, endpoints included, not only almost everywhere.

### Step 1. The setting (`Affiliation/Density.lean`, `Conditional.lean`, `SymmetricAuction/Basic.lean`)

*Signals.* Signals lie in an interval `[0, w]` with `w > 0`. A `SignalDensity` is a function
`h(x, y)` on the square `[0, w] × [0, w]`, the joint density of the own signal `X` and the
highest rival signal `Y`. It is continuous on the closed square and positive at every point
with `y > 0`. It need not integrate to one: every quantity below is a ratio, unchanged when `h`
is multiplied by a positive constant.

*Why positivity is asked only for `y > 0`.* With three or more bidders, `Y` is the highest of
two or more rival signals, and the density of such a maximum vanishes at the bottom of the
interval. For three bidders with independent signals uniform on `[0, 1]`, the higher of the
two rival signals is at most `y` with probability `y²`, so `h(x, y) = 2y`, which is zero at
`y = 0`. A density required to be positive on the whole closed square would leave room for two
bidders only. On the edge `y = 0` the density is nonnegative by continuity (`pdf_nonneg`).

*Conditional distribution.* Write `H(x, y) = ∫ from 0 to y of h(x, t) dt` (`cum`). Given
`X = x`, the highest rival signal has the distribution function `G(y | x) = H(x, y)/H(x, w)`
(`condCdf`) and the density `g(y | x) = h(x, y)/H(x, w)` (`condPdf`). Their ratio
`g(y | x)/G(y | x) = h(x, y)/H(x, y)` is the *reverse hazard rate* (`revHazard`): the density
of `Y` at `y` relative to the probability that `Y` is at most `y`. Its value on the diagonal,
`s(t) = g(t | t)/G(t | t)` (`diagHazard`), drives the first-price bid. At `y = 0` the rate is
`0/0`, which Lean sets to `0`; statements about it are made for `y > 0`.

*Values.* `v(x, y)` is the expected value of the object to a bidder with signal `x` when the
highest rival signal is `y` (`SignalValue`). The library asks that `v` be continuous on the
square, nondecreasing in each argument, and that `v(0, 0) = 0`. Private values are the case
`v(x, y) = x`; values that depend on the rivals' signals are covered too. Strict increase in the
own signal is a separate hypothesis (`SignalValue.IsStrictMono`), assumed only where stated.
That `v` is a conditional expectation in some underlying model is not part of the statements:
`v` is any function with these properties.

*Auctions.* All rivals use the same strategy `b`, which names a bid for each signal. A bid `β`
wins against the rival types `y` in `[0, w]` with `b(y) < β` (`winSet`): ties lose. For the
strategies below, which are continuous and strictly increasing, ties have probability zero, so
this convention affects no payoff. A bidder with signal `x` who bids `β` gets

- in the second-price auction, `∫ over the win set of (v(x, y) - b(y)) g(y | x) dy`, since
  the winner pays the highest rival bid (`secondPricePayoff`);
- in the first-price auction, `∫ over the win set of (v(x, y) - β) g(y | x) dy`, since the
  winner pays the own bid (`firstPricePayoff`).

*Equilibrium.* `IsEquilibrium` says that for every signal `x` in `[0, w]` and every real number
`β`, bidding `β` gives at most the payoff of bidding `b(x)` when the rivals use `b`. Deviations
to any real number count, including bids that no type makes. This is the best-reply condition
of one bidder. In a symmetric model every bidder faces the same condition, and then `b` is a
symmetric equilibrium. With two bidders `Y` is the other bidder's signal and the symmetry needed
is `h(x, y) = h(y, x)` (`SignalDensity.IsSymmetric`). No theorem assumes it, because the
best-reply property of one bidder does not need it.

### Step 2. Affiliation (`Affiliation/LogSupermodular.lean`, `Density.lean`)

The signals are *affiliated* (`IsAffiliated`) when the density is log-supermodular on the
square. For two variables this is the same as the inequality

`h(x, y') h(x', y) ≤ h(x, y) h(x', y')` whenever `x ≤ x'` and `y ≤ y'`

(`logSupermodularOn_uncurry_iff_tp2On`, `isAffiliated_iff`), called *total positivity of order
two*. In words: for two own signals and two rival signals, pairing low with low and high with
high is at least as likely as the mixed pairing. Independent signals, where
`h(x, y) = α(x) β(y)` (`IsProduct`), satisfy it with equality (`IsProduct.isAffiliated`).
*Strict affiliation* (`IsStrictlyAffiliated`) asks for strict inequality when `x < x'` and
`y < y'`, for rival signals `y, y'` in `(0, w]`. The edge `y = 0` is left out because the density
may vanish there, and then no strict inequality can hold. Strict affiliation implies affiliation
(`IsStrictlyAffiliated.isAffiliated`).

Affiliation is a hypothesis of each theorem rather than part of the definition of a density, so
every statement shows whether it uses it.

### Step 3. What affiliation gives (`Affiliation/StochasticOrder.lean`)

Everything affiliation contributes comes from one inequality between integrals
(`IsAffiliated.pdf_mul_cum_le`): for `x ≤ x'` and `0 ≤ y ≤ s ≤ w`,

`h(x, s) H(x', y) ≤ h(x', s) H(x, y)`.

*Why.* For `t ≤ s` the affiliation inequality reads `h(x, s) h(x', t) ≤ h(x', s) h(x, t)`.
Integrate in `t` from `0` to `y`.

Two consequences follow.

- *Reverse hazard rate order* (`IsAffiliated.revHazard_mono`). Take `s = y` and divide:
  `g(y | x)/G(y | x) ≤ g(y | x')/G(y | x')`. In words: a bidder with a higher signal, told that
  the highest rival signal is at most `y`, puts more weight close to `y`.
- *First-order stochastic dominance* (`IsAffiliated.condCdf_anti`). Integrate the inequality
  over `s` from `y` to `w` (`integral_pdf_mul_cum_le`), add `H(x, y) H(x', y)` to both sides and
  divide: `G(y | x') ≤ G(y | x)`. A higher own signal makes the highest rival signal
  stochastically larger.

No derivative is taken and no two integrals are exchanged. At `y = 0` the first statement
compares `0` with `0`; its content is for `y > 0`.

### Step 4. The second-price equilibrium (`MeasureTheory/SignChange.lean`, `SymmetricAuction/SecondPrice.lean`)

The equilibrium bid is `b₂(x) = v(x, x)`: what the object would be worth if the highest rival
had the same signal.

*The sign argument.* Let the rivals bid `v(y, y)`. A bidder with signal `x` who wins against a
rival of type `y` pays `v(y, y)` and so gains `v(x, y) - v(y, y)`. Since `v` is nondecreasing in
the own signal, this gain is nonnegative for `y ≤ x` and nonpositive for `y ≥ x`. So among all
measurable sets `S` of rival types to win against, `[0, x]` is best
(`setIntegral_le_secondPriceDev`, from `setIntegral_le_intervalIntegral_of_sign`):

`∫ over S of (v(x, y) - v(y, y)) g(y | x) dy ≤ ∫ from 0 to x of (v(x, y) - v(y, y)) g(y | x) dy`.

The win set of any bid is one such `S`, so no bid, and no rule for breaking ties, does better
than winning against exactly the types below `x`. When `v` is strictly increasing in the own
signal, `v(y, y) < v(x, x)` exactly when `y < x`, so the bid `v(x, x)` wins against exactly
those types (`winSet_eq_Ico`, `secondPricePayoff_diag`), and it is a best reply
(`isEquilibrium_secondPrice`). Bidding as another type `z` is a special case
(`secondPriceDev_le`).

No derivative is used. Neither affiliation, nor monotonicity of `v` in the rival signal, nor
`v(0, 0) = 0` is used. Strict monotonicity in the own signal is used only to identify the win
set of the bid `v(x, x)`.

### Step 5. The first-price bid (`Analysis/IntegratingFactor.lean`, `Analysis/FactorAverage.lean`, `Affiliation/DiagonalHazard.lean`, `SymmetricAuction/FirstPriceBid.lean`)

Krishna's formula for the first-price equilibrium bid is

`b₁(x) = ∫ from 0 to x of v(y, y) dL(y | x)`, where `L(y | x) = exp(-∫ from y to x of s(t) dt)`

and `s` is the diagonal reverse hazard rate of Step 1. In the library `dL` is written with its
density: `b₁(x) = ∫ from 0 to x of v(y, y) s(y) L(y | x) dy` (`firstPriceBid`,
`firstPriceBid_eq`). So `b₁(x)` is an average of `v(y, y)` over the rival types `y` below `x`,
with weights given by `L(· | x)`.

*Why `L(· | x)` is a distribution function on `[0, x]`.* As a function of `y`, `L(y | x)` is
positive, increasing, equal to `1` at `y = x`, and has derivative `s(y) L(y | x)`
(`hasDerivAt_integratingFactor`). To be a distribution function on `[0, x]` with no mass at `0`
it must tend to `0` as `y` tends to `0`; that is, `s` must not be integrable at `0`. The library
proves this from affiliation alone (`IsAffiliated.integratingFactor_diagHazard_le`,
`IsAffiliated.tendsto_integratingFactor_diagHazard`). By the reverse hazard rate order of
Step 3, `s(t)` is at least the reverse hazard rate `g(t | 0)/G(t | 0)` of the lowest type, whose
integral from `y` to `w` is `-log G(y | 0)`. So `L(y | w) ≤ G(y | 0)`, which tends to `0`. No
lower bound on the density is used, which is why the density may vanish on the edge `y = 0`
(Step 1). The weights then add up to one: `∫ from 0 to x of s(y) L(y | x) dy = 1`
(`integral_diagHazard_mul_integratingFactor`).

*The differential equation.* `L` is the integrating factor of the linear equation

`b'(x) = (v(x, x) - b(x)) s(x)`.

To differentiate `b₁`, write it as a quotient, `b₁(x) = B(x)/L(x | w)` with
`B(x) = ∫ from 0 to x of v(y, y) s(y) L(y | w) dy` (`factorAverage_eq_div`), and differentiate
the numerator and the denominator separately. So `b₁` solves the equation at every point of the
open interval `(0, w)` (`hasDerivAt_factorAverage`, `hasDerivAt_firstPriceBid`). The equation is
singular at `0`, where `s` is not integrable. No derivative is taken at `0` or at `w`.

*Bounds.* An average of the nondecreasing function `v(y, y)` over `y ≤ x` lies between
`v(0, 0) = 0` and `v(x, x)`: `0 ≤ b₁(x) ≤ v(x, x)` (`firstPriceBid_nonneg`, `firstPriceBid_le`),
and `b₁(x) < v(x, x)` for `x > 0` when `v` is strictly increasing in the own signal
(`firstPriceBid_lt`). The first-price bid shades the second-price bid.

*The endpoint `0`.* `b₁(0) = 0`, because an integral from `0` to `0` is zero
(`firstPriceBid_zero`). For `x > 0` the bounds squeeze `b₁(x)` between `v(0, 0)` and `v(x, x)`,
so `b₁(x)` tends to `v(0, 0)` as `x` tends to `0`. Hence `b₁` is continuous on the closed
interval `[0, w]` (`continuousWithinAt_factorAverage_zero`, `continuousOn_firstPriceBid`)
because `v(0, 0) = 0`. Apart from the bound `0 ≤ b₁`, which no headline theorem uses, this is
the only use of `v(0, 0) = 0`.

*Monotonicity.* By the differential equation and the bounds, the slope of `b₁` is nonnegative on
`(0, w)`, and positive when `v` is strictly increasing in the own signal. With continuity on
`[0, w]`, the calculus fact gives that `b₁` is nondecreasing (`monotoneOn_firstPriceBid`), and
strictly increasing in the strict case (`strictMonoOn_firstPriceBid`).

### Step 6. The first-price equilibrium (`Analysis/DeviationPayoff.lean`, `SymmetricAuction/FirstPrice.lean`, `FirstPriceEquilibrium.lean`)

*Bidding as another type.* Let the rivals use `b₁`. A bidder with signal `x` who bids `b₁(z)`,
as type `z` would, wins against the rival types below `z` and pays `b₁(z)`:

`Π(x, z) = ∫ from 0 to z of (v(x, y) - b₁(z)) g(y | x) dy`

(`firstPriceDev`). Up to the positive factor `1/H(x, w)` this is a *deviation value*

`D(z) = ∫ from 0 to z of a(t) dt - b₁(z) × ∫ from 0 to z of k(t) dt`, with `a(t) = v(x, t) h(x, t)`
and `k(t) = h(x, t)`

(`deviationValue`, `firstPriceDev_eq_div`). One lemma about deviation values serves both the
equilibrium and the revenue ranking (`monotoneOn_deviationValue`, `antitoneOn_deviationValue`,
`strictMonoOn_deviationValue`). If `a` and `k` are continuous on `[0, w]`, and `b` is continuous
on `[0, w]` with derivative `b'` on the open interval, then

`D'(z) = a(z) - (b'(z) × ∫ from 0 to z of k(t) dt + b(z) k(z))`;

if this is nonnegative on `(0, x)`, then `D` is nondecreasing on `[0, x]` (strictly increasing if
it is positive), and if it is nonpositive on `(x, w)`, then `D` is nonincreasing on `[x, w]`.

*The sign of the slope* (`firstPrice_slope_le`, `firstPrice_le_slope`). With
`b₁'(z) = (v(z, z) - b₁(z)) s(z)` from Step 5,

`D'(z) = v(x, z) h(x, z) - [(v(z, z) - b₁(z)) s(z) H(x, z) + b₁(z) h(x, z)]`.

The inequality of Step 3 with `y = s = z` compares the diagonal rate with the rate of type `x`
(`IsAffiliated.diagHazard_mul_cum_le`, `IsAffiliated.pdf_le_diagHazard_mul_cum`):
`s(z) H(x, z) ≤ h(x, z)` for `z ≤ x`, and the reverse for `z ≥ x`. Since `v(z, z) - b₁(z) ≥ 0`,
for `z < x` the bracket is at most `v(z, z) h(x, z)`, which is at most `v(x, z) h(x, z)` because
`v` is nondecreasing in the own signal; so `D'(z) ≥ 0`. For `z > x` both comparisons turn around
and `D'(z) ≤ 0`. Hence `Π(x, ·)` rises up to `x` and falls after it: `Π(x, z) ≤ Π(x, x)` for all
`x` and `z` in `[0, w]`, endpoints included (`firstPriceDev_le`). Only weak monotonicity of `v`
is used here.

*Every real bid* (`firstPricePayoff_le`, `isEquilibrium_firstPrice`). When `v` is strictly
increasing in the own signal, `b₁` is continuous and strictly increasing on `[0, w]` with
`b₁(0) = 0`. So a real bid `β` is of one of three kinds (`winSet_trichotomy`):

- `β ≤ 0`: it wins against nobody, since ties lose, and the payoff is `0 = Π(x, 0) ≤ Π(x, x)`;
- `β = b₁(z)` for a type `z`: it wins against the types below `z`, and the payoff is `Π(x, z)`;
- `β > b₁(w)`: it wins against every type but pays more than `b₁(w)`, so the payoff is at most
  `Π(x, w)`.

In each case the payoff is at most `Π(x, x)`, so `b₁` is an equilibrium of the first-price
auction in the sense of Step 1.

### Step 7. The revenue ranking (`SymmetricAuction/RevenueRanking.lean`)

*Payments.* In the second-price equilibrium a bidder with signal `x` wins when `Y < x` and then
pays `v(Y, Y)`. In the first-price equilibrium the bidder wins with probability `G(x | x)` and
pays `b₁(x)`. The expected payments are

`m₂(x) = ∫ from 0 to x of v(y, y) g(y | x) dy` and `m₁(x) = b₁(x) G(x | x)`

(`secondPricePayment`, `firstPricePayment`). They are defined by these formulas. That they are
what the equilibrium payoffs subtract from the expected value of winning is proved separately
(`secondPriceDev_self`, `firstPriceDev_self`). The *revenue* is the ex ante expected payment of
one bidder, `∫ from 0 to w of m(x) f(x) dx`, where `f` is the marginal density of the own signal
(`secondPriceRevenue`, `firstPriceRevenue`, `marginalPdf`). In a symmetric model with `n`
bidders the seller's expected revenue is `n` times this, so it is ranked the same way.

*Type by type* (`firstPricePayment_le_secondPricePayment`). For every signal `x` in `[0, w]`,
`m₁(x) ≤ m₂(x)`. *Why.* Fix `x` and take the deviation value of Step 6 with
`a(t) = v(t, t) h(x, t)` in place of `v(x, t) h(x, t)`. This is the *payment gap*

`P(z) = ∫ from 0 to z of v(y, y) h(x, y) dy - b₁(z) H(x, z)`

(`paymentGap`). At `z = x` it is `H(x, w)` times `m₂(x) - m₁(x)`
(`secondPricePayment_sub_firstPricePayment`). It is `0` at `z = 0`, and on `(0, x)` its slope is

`(v(z, z) - b₁(z)) (h(x, z) - s(z) H(x, z)) ≥ 0`,

a product of two nonnegative factors, by the bounds of Step 5 and the comparison of rates of
Step 6 (`paymentGap_slope_le`). So the same lemma about deviation values shows that `P` is
nondecreasing on `[0, x]` (`monotoneOn_paymentGap`), and `P(x) ≥ P(0) = 0`.

*Ex ante* (`firstPriceRevenue_le_secondPriceRevenue`). Multiply by the marginal density and
integrate. Both payments are continuous in `x` (`continuousOn_secondPricePayment`,
`continuousOn_firstPricePayment`), so the integrals exist.

Neither ranking assumes that `v` is strictly increasing in the own signal. The formulas are
equilibrium payments when the equilibrium theorems of Steps 4 and 6 apply, that is, when `v` is
strictly increasing in the own signal.

### Step 8. Independent signals and strict affiliation (`SymmetricAuction/Independent.lean`, `StrictRanking.lean`)

*Independence* (`firstPricePayment_eq_secondPricePayment`,
`firstPriceRevenue_eq_secondPriceRevenue`). If `h(x, y) = α(x) β(y)` on the square, the
comparison of rates holds with equality (`IsProduct.diagHazard_mul_cum_eq`), the slope of the
payment gap is zero (`paymentGap_slope_eq`), and the gap, both nondecreasing and nonincreasing,
stays at its value `0` (`paymentGap_eq_zero`). So every type expects to pay the same in both
auctions, and the revenues are equal. This holds for every value `v` with the properties of
Step 1, also for values that depend on the rivals' signals. Dividing by `G(x | x)` gives, for
`x > 0`, the first-price bid as the expected second-price payment given a win:
`b₁(x) = (∫ from 0 to x of v(y, y) g(y | x) dy)/G(x | x)` (`firstPriceBid_eq_condExp`).

*Strict affiliation* (`firstPricePayment_lt_secondPricePayment`,
`firstPriceRevenue_lt_secondPriceRevenue`). If the signals are strictly affiliated and `v` is
strictly increasing in the own signal, both factors of the slope are positive for `0 < z < x`:
`b₁(z) < v(z, z)` (Step 5) and `s(z) H(x, z) < h(x, z)`
(`IsStrictlyAffiliated.diagHazard_mul_cum_lt`). So the gap is strictly increasing
(`strictMonoOn_paymentGap`), and every type `x` in `(0, w]` expects to pay strictly more in the
second-price auction; at `x = 0` both payments are `0`. Integrating, the second-price auction
has strictly higher expected revenue.

### Step 9. Examples (`Examples/AffiliatedExample.lean`)

*A strictly affiliated density.* On the unit square let `h(x, y) = 1 + xy` and `v(x, y) = x`
(private values). The density is continuous, positive and symmetric (`density_isSymmetric`), so
with two bidders it describes a symmetric two-bidder auction. It is strictly affiliated because

`(1 + xy)(1 + x'y') - (1 + xy')(1 + x'y) = (x' - x)(y' - y)`

(`density_isStrictlyAffiliated`). So all the hypotheses can hold at once, and both equilibria and
the strict ranking, type by type and ex ante, are stated for this example
(`Example.isEquilibrium_secondPrice`, `Example.isEquilibrium_firstPrice`,
`Example.firstPricePayment_lt_secondPricePayment`,
`Example.firstPriceRevenue_lt_secondPriceRevenue`). Three closed forms are proved:
`H(x, y) = y + xy²/2` (`cum_eq`), `H(x, 1) = 1 + x/2` (`marginal_eq`), and the second-price
payment `m₂(x) = (x²/2 + x⁴/3)/(1 + x/2)` (`secondPricePayment_eq`).

The following closed forms are proved in `Examples/AffiliatedClosedForm.lean`. The diagonal
rate is `s(t) = 1/t + t/(2 + t²)`, the logarithmic derivative of `t √(2 + t²)`
(`Example.diagHazard_eq`), so `L(y | x) = y √(2 + y²)/(x √(2 + x²))`
(`Example.exp_neg_integral_diagHazard`) and

`b₁(x) = x - ((2 + x²)^(3/2) - 2√2)/(3x √(2 + x²))` (`Example.firstPriceBid_eq`).

A bidder with the top signal `x = 1` wins for sure in both auctions, and expects to pay
`b₁(1) = 2√6/9 ≈ 0.544` in the first-price auction against `m₂(1) = 5/9 ≈ 0.556` in the
second-price auction (`Example.firstPriceBid_one`, `Example.secondPricePayment_one`,
`Example.firstPriceBid_one_lt`). Ex ante, the expected payment of one bidder is
`14/75 ≈ 0.187` in the second-price auction (`Example.secondPriceRevenue_eq`) and about
`0.184` in the first-price auction; the last number is a hand computation and is not stated
in Lean. The strict ranking in Lean comes from the general theorem of Step 8, not from these
formulas.

*Independent signals.* For the constant density `1` on the unit square and `v(x, y) = x`, every
type pays the same in expectation in both auctions
(`uniform_firstPricePayment_eq_secondPricePayment`); by hand, `b₁(x) = x/2` and both payments are
`x²/2`. For three bidders with independent uniform signals the reduced density is
`h(x, y) = 2y` (Step 1; that it is the density of the own signal and the higher of two uniform
rival signals is a hand computation). It vanishes at `y = 0` and is a product, and with
`v(x, y) = x` the first-price bid is an equilibrium (`threeBidder_isEquilibrium_firstPrice`) and
the payments are equal (`threeBidder_firstPricePayment_eq_secondPricePayment`). By hand,
`b₁(x) = 2x/3` and both payments are `2x³/3`.

### Where the Lean statements differ from the sources

The theorem numbers of Milgrom and Weber below are those of the published paper. Krishna's
proposition numbers have not been checked against the book and are not cited.

- *Reduced form.* Milgrom and Weber state their Theorems 6 (second-price auction), 14
  (first-price auction) and 15 (ranking) for `n` bidders whose joint density is symmetric in
  the rivals' signals. The library proves the best-reply condition of one bidder in the two
  variables `(X, Y)`. For two bidders with a symmetric density this is the game itself; the
  two-bidder game is not stated as a separate theorem. For three or more bidders, the passage
  from the joint distribution of all signals to `h` and `v` (the highest rival signal as an
  order statistic, the affiliation of `X` and `Y`, the monotonicity of `v`) is not formalized.
  The hypotheses on `h` allow the densities this passage produces, which vanish at `y = 0`, and
  the three-bidder example is given in reduced form only.
- *Values.* `v` is any continuous function, nondecreasing in both signals, with `v(0, 0) = 0`.
  Milgrom and Weber derive the monotonicity of `v` from affiliation; here it is assumed. The
  normalization `v(0, 0) = 0` is removed in section 8.
- *Uniqueness* of the equilibria is not claimed.
- *Equilibrium* is required at every signal, including `x = 0` and `x = w`, and against every
  real bid; ties lose. In the second-price auction the bound holds for every measurable set of
  rival types won against, so it covers every tie rule.
- *Revenue.* Milgrom and Weber compare expected selling prices. The library compares the
  expected payments of one bidder, type by type and ex ante; in a symmetric model with `n`
  bidders the expected selling price is `n` times the ex ante payment of one bidder. The
  payments are given by formulas, tied to the equilibrium payoffs by `secondPriceDev_self` and
  `firstPriceDev_self`.
- *Regularity.* Signals lie in a bounded interval, the density is continuous on the closed
  square and positive for `y > 0`, and `v` is continuous. Milgrom and Weber allow more general
  supports and treat a first-price strategy that may be discontinuous; that case is excluded.
  In the other direction, no differentiability of `v` or of the density is assumed.
- *Where affiliation is used.* The second-price equilibrium does not use it. The first-price
  bid uses it for `L(y | x) → 0` as `y → 0`; the first-price equilibrium and the rankings use
  it also for the comparison of rates.
- *Where strict monotonicity of `v` is used.* To identify win sets (both equilibria against all
  real bids) and in the strict ranking. Type deviations and the weak rankings need only weak
  monotonicity.
- *Additions.* Milgrom and Weber state no strict ranking; the strict ranking under strict
  affiliation is added here.

## 8. Extensions: fewer assumptions, ties, and numbers made theorems

The sections above follow the sources. This section collects what the library adds on top:
three statements with fewer assumptions, a precise account of what ties among efficient
alternatives do to Proposition 5.5, and the numbers of the examples that used to be hand
computations. None of it is claimed as new; `FINDINGS.md` says, entry by entry, what is known.
The informal proofs are in `blueprint/findings.md`.

### Proposition 5.6 for any number of agents (`Mechanism/FewAgents.lean`)

The balanced mechanism of section 3, Step 8, spreads each agent's expected externality over
the other agents, so it divides by their number; that is why part 2 assumed at least two
agents. With one agent a simpler mechanism works: choose an efficient alternative and charge
nothing (`zeroPaymentMechanism`).

- *Budget balance* is automatic: there are no payments.
- *Incentive compatibility.* With one agent, welfare is that agent's own value
  (`welfare_eq_value_of_subsingleton`). A misreport leads to an alternative that is efficient
  for another type, which is worth at most the efficient alternative for the true type
  (`value_update_le_of_subsingleton`, `zeroPaymentMechanism_isBIC`).
- *Individual rationality.* The agent's utility is the interim welfare `w(t)`, which is at
  least its minimum; and with one agent the VCG surplus is exactly that minimum, because the
  term `(n - 1) × expected maximal welfare` vanishes
  (`vcgSurplus_eq_minInterimWelfare_of_subsingleton`, `zeroPaymentMechanism_isIR`). So a
  nonnegative VCG surplus is enough.

With no agent at all the VCG surplus is the expected maximal welfare, which is `0`, and the
same mechanism works. Necessity never used the number of agents. Together:
`exists_isEfficient_isBIC_isIR_isBudgetBalanced_iff_sum_expectedPayment_nonneg`,
`…_iff_vcgSurplus_nonneg` and `…_iff_vcgSurplus_nonneg_of_finite` are Proposition 5.6 with no
lower bound on the number of agents. The statements with at least two agents are unchanged.

### Ties and the agent-by-agent payment bound (`Mechanism/Ties.lean`, `Mechanism/Favorite.lean`, `Examples/TiedAuction.lean`, `Examples/TiedAuctionPayments.lean`)

Section 3 noted that the agent-by-agent form of part 1 needs a condition on ties. The library
now says exactly when the bound holds and shows, with two examples, that it can fail.

*Payments move with expected values.* By Steps 5 and 6 of section 3, agent `i` pays in
expectation, in the generalized VCG mechanism of an efficient rule `k`,

`(minimum of wᵢ) - (expected maximal welfare) + (agent i's expected value under k)`

(`expectedPayment_generalizedVCG`). Only the last term depends on `k`. So the payments of
agent `i` under two efficient rules differ by the difference of the agent's expected values
(`expectedPayment_generalizedVCG_sub`), while the totals agree.

*When the bound holds.* The generalized VCG mechanism of `k` collects at least as much from
agent `i` as every efficient, incentive compatible, individually rational mechanism if and
only if `k` gives agent `i` the largest expected value among measurable efficient rules
(`forall_expectedPayment_le_generalizedVCG_iff`). One direction is Step 5 applied to the
other mechanism's own rule; the other applies the bound to the VCG mechanism of another rule.

*No mechanism can be best for everyone.* If two efficient rules `k` and `k'` give some
agent `i` different expected values, say less under `k'`, then no efficient, incentive
compatible, individually rational mechanism collects from every agent at least as much as
every other such mechanism (`not_exists_forall_expectedPayment_le_of_integral_lt`). Such a
mechanism would collect from everyone at least what the VCG mechanism of `k'` collects, and in
total at most the VCG surplus, which is what that mechanism collects; so it would collect
exactly the same from every agent, in particular from agent `i`, and so less from `i` than the
VCG mechanism of `k`. In such an environment ties do affect agent `i`'s value
(`not_hasUniqueEfficientValue_of_integral_lt`), so this does not contradict the positive
statement of section 3.

*Example 1: a single object, and the two bidders tie for sure* (`TiedAuction`). Two bidders,
reports in `[0, 1]`, and each value equals `1` with probability one. Every expectation is the
value at the profile `(1, 1)`. The rules "the higher report wins, ties to bidder 0" and "…, ties
to bidder 1" are both efficient. Maximal welfare is the larger report, so expected maximal
welfare is `1`; a bidder of any type `s` in `[0, 1]` faces a rival of value `1`, so interim
welfare is `max(s, 1) = 1` at every type, its minimum is `1`, and the VCG surplus is
`1 + 1 - 1 = 1` (`expectedMaxWelfare_env`, `interimWelfare_env`, `minInterimWelfare_env`,
`vcgSurplus_env`). By the formula above, the VCG mechanism of the first rule collects `1` from
bidder 0 and `0` from bidder 1, and that of the second rule collects `0` and `1`. The library
also writes out an explicit mechanism, the second-price auction with ties to bidder 0
(`secondPrice`): bidder 0 pays the rival's report when winning, ties included, and bidder 1
pays bidder 0's report when winning outright (`payment_secondPrice_zero`,
`payment_secondPrice_one`). It is efficient, incentive compatible in dominant strategies and
individually rational, and at `(1, 1)` it collects `1` from bidder 0
(`expectedPayment_secondPrice`). So it collects more from bidder 0 than the VCG mechanism
of the second rule (`expectedPayment_generalizedVCG_lt_secondPrice`), and no mechanism
maximizes both bidders' payments (`not_exists_forall_expectedPayment_le`).

*Example 2: every alternative efficient* (`Environment.favorite`). One alternative per agent;
agent `i` of type `t` values alternative `x` at `t + 1` if `x = i` (the agent's favorite) and at
`t` otherwise. Every alternative has welfare `θ₁ + … + θₙ + 1`, so every allocation rule is
efficient, whatever the type laws (`isEfficient_favorite`). Interim welfare is
`wᵢ(s) = s - E[θᵢ] + (expected maximal welfare)`, least at the lowest type `loᵢ`
(`favorite_interimWelfare`, `favorite_minInterimWelfare`), and under the constant rule `x` agent
`i` expects `E[θᵢ] + 1` if `x = i` and `E[θᵢ]` otherwise. So the VCG mechanism of the constant
rule `x` charges agent `i` exactly `loᵢ + 1` if `x = i` and `loᵢ` otherwise
(`expectedPayment_generalizedVCG_favorite`). With two or more agents no mechanism maximizes
every agent's payment (`not_exists_forall_expectedPayment_le_favorite`). With two agents of
uniform types the payments are `1` and `0`
(`TiedAuction.exists_expectedPayment_generalizedVCG_lt_favoriteUniform`): continuous positive
densities do not help when there are several alternatives.

*What this says about the sources*, as we read them (this reading has not been compared with
the printed texts). Krishna's Proposition 5.5 is about a single object with values that have densities.
There ties have probability zero, and the library proves the agent-by-agent statement
(`singleObject_generalizedVCG_maximizes_expectedPayment`), so nothing here contradicts it.
The examples concern the two directions in which the library generalizes it: type laws with
atoms (Example 1) and several alternatives with one-dimensional types (Example 2). The
observation is elementary and is not claimed as new. `docs/notes/ties.tex` is a short note
with the same results and every number of the two examples.

### Partnerships for any law of the valuations (`Probability/ValueLaw.lean`, `Partnership/General.lean`, `Partnership/Atomless.lean`)

Section 4 assumed a continuous positive density. A second form of the partnership theorem
allows any probability law of the valuations on `[lo, hi]`, atoms included, and any number of
partners, one included (`LawPartnership`).

- *What the density was used for.* The computations of section 4, Step 2, never use the density:
  with `F` the distribution function, the mean is `hi - ∫ F`, the expected highest of `n`
  valuations is `hi - ∫ Fⁿ`, and with one valuation fixed at `s` it is `hi - ∫ from s to hi of
  Fⁿ⁻¹` (`ValueLaw.mean_eq_sub_integral_cdf`, `ValueLaw.integral_iSup`,
  `ValueLaw.integral_iSup_update`). The density was needed only to write the paper's integrals
  against `dG` and to find the worst-off valuation as the solution of `G(v) = rᵢ`, with
  `G = Fⁿ⁻¹`.
- *The worst-off valuation.* With atoms `G` can jump over `rᵢ`, so the equation may have no
  solution. The quantile, the least valuation `v` with `rᵢ ≤ G(v)`, takes its place
  (`worstOffValue`). It has `G ≤ rᵢ` below it and `G ≥ rᵢ` above it, and that is all the
  proof needs: the interim welfare at `t` exceeds that at `v` by the integral from `v` to `t` of
  `G - rᵢ`, which is nonnegative on either side (`IsWorstOff.isMinOn_interimWelfare`).
- *The theorem.* For such valuations `vᵢ` the VCG surplus is
  `∑ᵢ (hi - vᵢ rᵢ - ∫ from vᵢ to hi of G) - (n - 1)(hi - ∫ from lo to hi of Fⁿ)`
  (`vcgSurplus_env_of_isWorstOff`), and by Proposition 5.6 for any number of agents an efficient,
  incentive compatible, individually rational, budget balanced mechanism exists if and only if
  this number is nonnegative (`LawPartnership.exists_mechanism_iff`).
- *Without atoms* `F` is continuous, so the quantile solves `G(vᵢ) = rᵢ` and the condition reads
  as in the paper, still without a density (`rivalCdf_worstOffValue`,
  `exists_mechanism_iff_of_rivalCdf_eq`). The density case of section 4 is an instance
  (`Partnership.cdfSurplus_toLawPartnership`). The paper's form with integrals against `dG` is
  not stated for general laws.

### The first-price auction without `v(0, 0) = 0` (`SymmetricAuction/Unnormalized.lean`)

Section 7 assumed `v(0, 0) = 0`, which the library used for the continuity of the first-price
bid at the lowest signal. The normalization is harmless: if every value and every bid move up
by the same constant `a`, nobody's win set changes and every payoff difference stays the same.
So for a value `u` with no condition at `(0, 0)` (`UnnormalizedSignalValue`) the first-price bid
is the bid of the normalized value `u - u(0, 0)` raised by `u(0, 0)`. At the lowest signal it
is `u(0, 0)`, and under affiliation, at every positive signal, it is Krishna's formula
`∫ from 0 to x of u(y, y) dL(y | x)` (`Unnormalized.firstPriceBid_eq`), since the weights
`dL(y | x)` add up to one. The deviation bound, the weak ranking of payments and revenues, and,
for a value strictly increasing in the own signal, the equilibrium against every real bid carry
over (`Unnormalized.firstPriceDev_le`,
`Unnormalized.firstPricePayment_le_secondPricePayment`,
`Unnormalized.firstPriceRevenue_le_secondPriceRevenue`, `Unnormalized.isEquilibrium_firstPrice`).
For a value that is already normalized nothing changes
(`Unnormalized.firstPriceBid_toUnnormalized`).

### Numbers made theorems (`Examples/UniformFirstBest.lean`, `Examples/UniformPublicGoodBound.lean`, `Examples/AffiliatedClosedForm.lean`)

- *First-best gains in uniform bilateral trade.* With cost and value independent and uniform on
  `[0, 1]`, trading whenever the value is at least the cost gives
  `E[max(v - c, 0)] = ∫ from 0 to 1 of v²/2 dv = 1/6` (`gains_tradeRule_zero`), and no trade
  rule gives more (`gains_le_one_sixth`). The second best `9/64` is the fraction
  `(9/64)/(1/6) = 27/32` of it (`gains_linearMechanism_div`), and no incentive compatible,
  individually rational, budget balanced mechanism does better (`gains_le_mul_firstBest`).
- *Efficient provision of a public good with uniform values.* A uniform value has variance
  `1/12` (`Uniform.variance_id`). By Chebyshev's inequality, with `n` agents and a cost
  `c < 1/2` per agent, the efficient rule provides the good with probability at least
  `1 - 1/(12 n (1/2 - c)²)` (`one_sub_le_provisionProb_thresholdRule`). For `n = 100` and
  `c = 1/4` this is `1 - 1/75 = 74/75`, above 98% (`provisionProb_thresholdRule_hundred`,
  `provisionProb_thresholdRule_hundred_gt`), while every incentive compatible, individually
  rational mechanism that covers the cost provides it with probability at most `4/75`
  (section 6, Step 8).
- *Closed forms in the affiliated example* (density `1 + xy`, private values). The bid at the
  top signal is `b₁(1) = 2√6/9`, below the second-price payment `5/9`
  (`Example.firstPriceBid_one`, `Example.firstPriceBid_one_lt`), and the expected payment of
  one bidder in the second-price auction is `14/75` (`Example.secondPriceRevenue_eq`); the
  derivation is in section 7, Step 9. The first-price revenue (about `0.184`) is not stated.

## 9. How far is the second best from the first best? Tightness of one half, and the lower bound

Section 5 found the best that an incentive compatible, individually rational, budget balanced
mechanism can do in bilateral trade. How much is lost compared with trading whenever the value
exceeds the cost? Liu, Qin, Ren and Wang (*Second-Best Bilateral Trade is 1/2 Efficient*, 2026)
state that at least half of the possible gains from trade can always be kept, for every pair of
distributions, and that one half cannot be improved. The library formalizes the second part, the
*tightness* of one half, together with the two benchmarks it is about (Steps 1 to 5). The proof
of tightness given here is not the paper's: it takes a different, shorter route and does not
formalize the paper's exact formulas. The first part, the lower bound, is proved for every
pair of a seller and a buyer with continuous positive densities (the subsections after Step 5).
The proof has two parts, neither of them the paper's: the lower bound is reduced to a statement
about finitely many numbers, the certificate property, and that statement is then proved, first
by an induction on the number of seller types for sellers whose virtual cost is nondecreasing,
and then for all sellers by reducing to that case on a finer grid.
By the mirror symmetry of bilateral trade (`secondBest_mirror`), the case of sellers whose
virtual cost is nondecreasing also gives the bound for every buyer whose virtual value is
nondecreasing and every seller (`half_firstBest_le_secondBest_of_monotoneOn_virtualValue`), a
special case of the bound for all pairs with a shorter proof.

The notation is that of section 5: the seller's cost `v₁` has distribution `F₁` and density
`f₁`, the buyer's value `v₂` has `F₂` and `f₂`, and `c₁(v, α)`, `c₂(v, α)` are the virtual cost
and the virtual value at the weight `α`.

### Step 1. The two benchmarks (`HalfEfficiency/Benchmarks.lean`)

The *first best* `FB` is the expected gains from trade when the object changes hands exactly
when the value exceeds the cost: the average of `max(v₂ - v₁, 0)` (`firstBest`). No trade rule
does better (`gains_le_firstBest`), and the efficient rule `p^0` of section 5 attains it
(`firstBest_eq_gains_tradeRule_zero`).

The *second best* `SB` is the most that incentive compatible, individually rational, budget
balanced mechanisms can achieve: the supremum of their expected gains from trade
(`secondBest`). This is a genuine supremum, not a placeholder value: never trading is allowed,
so the set of attainable gains is not empty, and no mechanism exceeds `FB`, so the set is
bounded. Hence `0 ≤ SB ≤ FB` (`secondBest_nonneg`, `secondBest_le_firstBest`). By Theorem 1 of
section 5, `SB` is also the supremum of the gains of the measurable trade rules whose chances of
trade are monotone and whose virtual surplus is nonnegative (`feasibleGains_eq`). Under
regularity, when the lowest value is at most the highest cost, Theorem 2 shows that the
supremum is attained, by the rule `p^α` whose virtual surplus is zero
(`exists_secondBest_eq_gains_tradeRule`).

*Weak budget balance.* A mechanism might be allowed to keep money: the buyer pays at least
what the seller receives (`IsWeaklyBudgetBalanced`). This does not help. The payments then add
up to a nonnegative amount on average, so the virtual surplus identity of section 5 (Step 4)
gives a nonnegative virtual surplus, and by Theorem 1 the same trade rule is carried out with an
exactly balanced budget (`exists_isBudgetBalanced_of_isWeaklyBudgetBalanced`). So the second
best is the same (`weakFeasibleGains_eq`), and every upper bound on `SB` also bounds the gains of
weakly budget balanced mechanisms (`gains_le_secondBest_of_isWeaklyBudgetBalanced`).

### Step 2. The first best as an area (`Probability/CdfTail.lean`, `HalfEfficiency/FirstBest.lean`)

For a buyer, the expected amount by which the value exceeds a threshold `s` is the area under
`1 - F₂` to the right of `s` (`integral_max_sub_law`). Averaging this over the seller's cost and
exchanging the two integrals gives the layer-cake formula

`FB = ∫ F₁(t) (1 - F₂(t)) dt`, from the lowest cost to the highest value
(`firstBest_eq_integral_cdf`).

At each level `t`, the term `F₁(t) (1 - F₂(t))` is the probability that the cost is below `t`
and the value above it, that is, that trade crosses the level `t`. Two consequences: `FB > 0`
exactly when the lowest cost is below the highest value (`firstBest_pos_iff`), and the integral
over any part of that range is a lower bound for `FB` (`integral_cdf_mul_le_firstBest`). The
tightness proof uses the second.

### Step 3. An upper bound without the optimal mechanism (`HalfEfficiency/DualBound.lean`)

To show that `SB` is small for some pair of distributions, one would seem to need the best
mechanism for that pair. The library avoids this with a *weak-duality* bound, which comes from
the Lagrangian inequality of section 5.

Fix any weight `α` between 0 and 1, and take an incentive compatible, individually rational,
budget balanced (or only weakly budget balanced) mechanism with trade rule `p`. Its virtual
surplus is nonnegative (section 5, Step 4, and Step 1 above), so

`(1 - α) gains(p) ≤ (1 - α) gains(p) + α VS(p)`,

and the right side is the average of (virtual gain at `α`) × `p`, with virtual gain
`c₂(v₂, α) - c₁(v₁, α)`. A probability of trade lies between 0 and 1, so this average is at
most the average of the positive part `max(virtual gain at α, 0)`. Taking the supremum over
mechanisms,

`(1 - α) SB ≤ E[max(c₂(v₂, α) - c₁(v₁, α), 0)]` (`one_sub_mul_secondBest_le`).

Nothing here uses regularity, and `α` need not be the weight of the optimal rule: every `α`
gives a valid bound. The right side depends only on the two distributions, so it can be
computed, or bounded, for an explicit pair. One simple way to bound it: if the virtual gain at
`α` is at most 1 on the type box and at most 0 outside some measurable set `R`, then the right
side is at most the probability of `R` (`integral_max_virtualGain_le_prior_real`).

### Step 4. A family where the bound is almost one half (`HalfEfficiency/TightFamily.lean`, `TightPair.lean`, `Probability/Reflect.lean`, `Analysis/PositivePartSq.lean`)

The family has three parameters: a weight `a` between 0 and 1, a small shift `η > 0` and a
small width `d` below `1/2` (`TightParams`). It starts from the function

`Φ(s) = (η / (η + 1 - s))^a` on `[0, 1]` (`tightPhi`).

`Φ` rises from `Φ(0) = (η / (1 + η))^a` to `Φ(1) = 1`, so it is the distribution function of a
cost with an atom of size `Φ(0)` at 0. It is chosen so that the virtual cost at the weight `a`
is the same at every cost: `Φ'(s) = a Φ(s) / (η + 1 - s)`, so
`s + a Φ(s) / Φ'(s) = s + (η + 1 - s) = 1 + η`.

The library's distributions have continuous positive densities and no atoms, so the atom is
spread out: on `[0, d]` it is replaced by a triangular density of total mass `Φ(0)`, highest
at 0 and vanishing at `d` (`tightCdf`, `tightPdf`); from `d` on nothing changes. The seller of
the family (`TightParams.seller`) has this continuous positive density on `[0, 1]`
(`continuousOn_tightPdf`, `tightPdf_pos`, `integral_tightPdf_one`). The one point of calculus
that needs care is the kink of the triangle at `d`: the square of a positive part,
`max(d - s, 0)²`, is differentiable everywhere, kink included (`hasDerivAt_sq_max_zero`). On
`[d, 1]` the seller's virtual cost at the weight `a` is still `1 + η`
(`TightParams.virtualCost_seller`), above every possible value.

The buyer is the mirror image: the value is `1 - s`, where `s` is drawn like the seller's cost
(`TightParams.buyer`, built with the reflection `ValueDistribution.reflect`). Reflection turns
the distribution function `F` into `1 - F(1 - ·)` and exchanges the two hazard terms, so it
turns a virtual cost into a virtual value (`virtualValue_reflect`). On `[0, 1 - d]` the buyer's
virtual value at the weight `a` is `-η` (`TightParams.virtualValue_buyer`), below every possible
cost.

So on the unit square the virtual gain at `a` is at most 1, and it is at most 0 unless the cost
is below `d` and the value above `1 - d` (`TightParams.virtualGain_le_one`,
`TightParams.virtualGain_nonpos`).

### Step 5. The estimates and the limit (`HalfEfficiency/TightEstimates.lean`, `Tightness.lean`)

*Second best from above.* Apply Step 3 with `α = a` and `R` the set where the cost is at most
`d` and the value above `1 - d`. Its probability is `Φ(d) × Φ(d)`
(`prior_real_setOf_le_and_lt`), so `(1 - a) SB ≤ Φ(d)²` (`TightParams.secondBest_le`). No
mechanism of the family is ever computed.

*First best from below.* By Step 2, `FB` is at least the integral of `F₁(t) (1 - F₂(t))` over
`[d, 1 - d]`, where the integrand is `Φ(t) Φ(1 - t)`. This is symmetric about `1/2`, and on
`[d, 1/2]` it is at least `κ^(2a) t^(-a)` with `κ = η d / (d + η)`
(`rpow_mul_rpow_le_tightPhi_mul`). Integrating the power `t^(-a)` gives

`FB ≥ 2 κ^(2a) ((1/2)^(1-a) - d^(1-a)) / (1 - a)` (`le_integral_tightPhi_mul`,
`TightParams.le_firstBest`).

No Beta or Gamma function is needed.

*The ratio.* Choose `η = d²` (`TightParams.ofSq`). Then
`Φ(d)² ≤ ((1 + d) / (1 - d))² κ^(2a)` (`tightPhi_sq_le`), the factors `κ^(2a)` and `1/(1 - a)`
cancel, and

`SB ≤ ((1 + d) / (1 - d))² / (2 ((1/2)^(1-a) - d^(1-a))) × FB`
(`secondBest_le_mul_firstBest_ofSq`).

As `d` shrinks to 0 the factor tends to `1 / (2 (1/2)^(1-a)) = 2^(1-a) / 2`, and as `a` rises to
1 this tends to `1/2`. In Lean the two limits are two existence statements: some `a` has
`2^(1-a) / 2 < 1/2 + ε` (`exists_two_rpow_div_two_lt`), and for that `a` some `d` brings the
factor down to any given number above `2^(1-a) / 2` (`exists_ratio_le`).

*The headline* (`exists_secondBest_le_mul_firstBest`). For every `ε > 0` there are a seller and
a buyer with continuous positive densities on `[0, 1]` such that `FB > 0` and
`SB ≤ (1/2 + ε) FB`. By Step 1 the same pair holds every weakly budget balanced mechanism to
`(1/2 + ε) FB` as well (`exists_forall_gains_le_mul_firstBest`). So if a constant `c` had
`c × FB ≤ SB` for every pair, then `c ≤ 1/2` (`le_half_of_forall_mul_firstBest_le_secondBest`;
for weak budget balance, `le_half_of_forall_exists_mul_firstBest_le_gains`).

### The reduction of the lower bound to a discrete statement (`HalfEfficiency/Discrete/`, `HalfEfficiency/Duality/`, `HalfEfficiency/Discretization/`, `HalfEfficiency/LowerBound.lean`, `Probability/CellIntegral.lean`, `Analysis/PlanarDuality.lean`)

This part proves that the lower bound `FB / 2 ≤ SB` follows from a statement about finitely
many numbers, the *certificate property* `Discrete.HasCertificate`, for every seller whose
virtual cost `c₁(v, 1) = v + F₁(v)/f₁(v)` is nondecreasing and every buyer, both with
continuous positive densities as everywhere in the library. The certificate property is a
Lean definition, a proposition; here it is a hypothesis, and the next subsection proves it.
The route below is not the paper's chain of reductions (the blueprint, section 8, compares
the two).

*The discrete model* (`Discrete/Model.lean`). Types are grid indices `s, b = 0, 1, 2, …`, the
index `k` standing for `k` grid steps above the origin. The seller has mass `f(s)` at index
`s`, the buyer has mass `g(b)` at index `b`, and a discrete rule gives a probability of trade
`x(s, b)` for each pair. All sums run over the indices below a fixed `N`, and the masses need
not add up to one. Measured in grid steps:

- the discrete gains add up `x(s, b) f(s) g(b) (b - s)` over all pairs (`dGains`);
- the discrete virtual surplus subtracts from each term the two information rents, `f(s)`
  times the buyer's mass above `b` and `g(b)` times the seller's mass below `s`, both
  multiplied by `x(s, b)` (`dSurplus`; the two masses are `tail` and `cum`);
- the discrete first best adds up `f(s) g(b) max(b - s, 0)` (`dFirstBest`).

The seller is *weakly regular* at a multiplier `α ≥ 0` if her discrete virtual cost
`(1 + α) s + α × (mass below s) / f(s)` is nondecreasing in `s` (`IsWeaklyRegular`). Lean writes
the condition cross-multiplied, so that nothing is divided by a zero mass; a zero mass with
positive mass below it then counts as an infinite virtual cost.

*The row function and the identity* (`Discrete/Identity.lean`). For a buyer index `b`, the row
function `H(b)` (`Discrete.H`) is what the trades of buyer `b` contribute, per unit of his mass,
to `dGains + α dSurplus - β dFirstBest`. It is a sum over the sellers `s` below `b` of `f(s)`
times three terms: the gain `b - s` times `(1 + α) x(s, b) - β`; minus `α` times the trades of
buyer `b` with the sellers strictly between `s` and `b`; and minus `α` times the trades of
seller `s` with the buyers strictly between `s` and `b`. The last two are the seller's and the
buyer's information rents, regrouped by buyer. `H(b)` depends on the seller's masses, not on the
buyer's. If the rule never trades when `b ≤ s`, then

`dGains + α dSurplus - β dFirstBest = ∑ over b of g(b) H(b)` (`dGains_add_mul_dSurplus_sub`),

with no condition on signs. The proof exchanges the order of summation three times. So if the
buyer's masses are nonnegative and every `H(b)` at `β = 1/2` is nonnegative, then
`dGains + α dSurplus ≥ dFirstBest / 2` (`half_dFirstBest_le`).

*What the certificate says* (`Discrete.HasCertificate`). For every multiplier `α ≥ 0` and all
seller masses that are nonnegative, positive at index 0, nonzero at finitely many indices only,
and weakly regular at `α`, there is a discrete rule with values between 0 and 1, nondecreasing
in the buyer's index, nonincreasing in the seller's index and never trading when `b ≤ s`, whose
row functions at `β = 1/2` are nonnegative at every buyer index `b`. The buyer's masses do not
appear: one rule has to work against every buyer. By the identity, such a rule keeps half of
the discrete first best in `dGains + α dSurplus` for all nonnegative buyer masses. This is what
the paper's analysis of its greedy algorithm is meant to deliver; that analysis is not
formalized, and the subsection *The certificate* below proves the property by a different
route.

*Strong duality by separation* (`Duality/`, `Analysis/PlanarDuality.lean`). A trade rule is
*interim monotone* if the seller's interim chance of trade falls with her cost and the buyer's
rises with his value (`IsInterimMonotone`). By Theorem 1 of section 5, a measurable
interim-monotone rule with nonnegative virtual surplus is implementable, so its gains are at
most `SB` (`IsInterimMonotone.gains_le_secondBest`). Draw each measurable interim-monotone rule `p` as the
point `(gains(p), VS(p))` of the plane. Mixing two rules, trading with probability
`t p + (1 - t) q`, keeps them measurable and interim monotone and mixes both coordinates in the
same proportion, so the set of points is convex (`convex_attainable`). It misses the open
quadrant where the gains exceed `SB` and the virtual surplus is positive, so a line separates
the two (`geometric_hahn_banach_open` from mathlib). A *Slater point* keeps this line from being
parallel to the gains axis: when the lowest cost is below the highest value, the rule that
trades exactly when the cost is below a price `x` and the value above a price `y` has positive
virtual surplus for prices close to the corner (lowest cost, highest value), where the virtual
gain is positive (`exists_isInterimMonotone_virtualSurplus_pos`). The slope of the line is then
a multiplier `κ ≥ 0` with

`gains(p) + κ VS(p) ≤ SB` for every measurable interim-monotone `p`, implementable or not

(`exists_multiplier_of_convex`, `exists_multiplier_lagrangian_le_secondBest`). No regularity is
used. The form used below reads this backwards: if for every `κ ≥ 0` and every `η > 0` some
measurable interim-monotone rule has `gains + κ VS ≥ c - η`, then `c ≤ SB`
(`le_secondBest_of_forall_lagrangian`). When the lowest cost is not below the highest value
there is no Slater point, but then `FB = 0`, and the case `κ = 0` of the hypothesis already
gives `c ≤ SB`.

*The discretization* (`Discretization/`, `Probability/CellIntegral.lean`). Fix `n ≥ 1` and cut
the seller's interval `[lo, hi]` into `n` cells of width `ε = (hi - lo) / n` (`gridMesh`). The
grid points `lo + k ε` continue above the seller's interval as far as the buyer's values go
(`gridPoint`; the estimates assume that the buyer's highest value lies below grid point
`N + 1`). The seller's cell `i` is `(point i, point i+1]`, the buyer's cell `j ≥ 1` is
`[point j+1, point j+2)`, and both are represented by the grid point with index one more: costs
are rounded up and values rounded down, so the discrete gain `(j - i) ε` never overstates the
true one. The buyer's cell 0 holds the values too low to trade with any seller cell. The masses
of the cells give the discrete seller and buyer (`sellerMass`, `buyerMass`). The seller's masses
are positive on her `n` cells and zero above them, so `f(0) > 0` and only finitely many are
nonzero (`sellerMass_pos`, `sellerMass_eq_zero`, `finite_support_sellerMass`). If her virtual
cost `c₁(v, 1)` is nondecreasing, her masses are weakly regular at every `α ≥ 0`
(`isWeaklyRegular_sellerMass`): the discrete virtual cost of a cell is, up to an affine change,
the average of the virtual cost over the cell, and averages of a nondecreasing function over
consecutive cells come in order. This is the only place where the hypothesis on the seller
enters; the buyer needs none.

A discrete rule `x` becomes a trade rule of the continuous model, its *step rule*
(`stepRule`): trade with probability `x(i, j)` when the cost lies in cell `i` and the value in
cell `j`. It is measurable, and if `x` is nondecreasing in the buyer's index and nonincreasing in
the seller's, it is interim monotone, for every buyer (`isInterimMonotone_stepRule`). Integrals
of a step rule are finite sums over pairs of cells (the cell formula,
`integral_sub_mul_comp_idx`). For `x` between 0 and 1 that never trades in the buyer's cell 0,
three one-sided estimates compare the two models:

1. `ε dGains ≤ gains(step rule)` (`gridMesh_mul_dGains_le_gains`): with costs rounded up and
   values rounded down, every pair of cells contributes at least its discrete gain times its
   mass.
2. `ε dSurplus ≤ VS(step rule)` (`gridMesh_mul_dSurplus_le_virtualSurplus`). Over one of the
   seller's `n` cells the integral of her virtual cost is exactly the discrete expression,
   because `v f₁(v) + F₁(v)` is the derivative of `v F₁(v)` and the integral telescopes
   (`setIntegral_sellerCell_virtualCost`). For the buyer the discrete expression is a lower bound
   (`le_setIntegral_buyerCell_virtualValue`). The two sides need not be equal: the discrete
   model charges information rents on cells outside the supports, where the continuous model
   has no types.
3. `FB ≤ ε dFirstBest + 2ε` (`firstBest_le_gridMesh_mul_dFirstBest`): a cost in cell `i` is at
   least point `i` and a value in cell `j` is below point `j + 2`, so the true gain exceeds the
   discrete gain by less than two cell widths.

Only these directions are needed.

*Putting it together, epsilon by epsilon* (`LowerBound.lean`). Fix a multiplier `κ ≥ 0` and a
tolerance `η > 0`. Choose a grid with width `ε < η` that covers the buyer's values
(`exists_grid`). The seller's cell masses meet every condition of the certificate property at
`α = κ`, so it gives a discrete rule `x`. This rule never trades when `b ≤ s`, in particular
never in the buyer's cell 0, so the three estimates apply to its step rule `p`. With the buyer's
cell masses, which are nonnegative,

`gains(p) + κ VS(p) ≥ ε (dGains + κ dSurplus) ≥ ε dFirstBest / 2 ≥ (FB - 2ε) / 2 ≥ FB / 2 - η`,

by estimates 1 and 2 (the second multiplied by `κ ≥ 0`), the identity with nonnegative rows
`H(b)`, and estimate 3 (`half_firstBest_sub_le_lagrangian_stepRule`,
`exists_lagrangian_ge_of_hasCertificate`). The step rule is measurable and interim monotone, so
strong duality, read backwards with `c = FB / 2`, gives

`FB / 2 ≤ SB`, assuming `Discrete.HasCertificate`
(`half_firstBest_le_secondBest_of_hasCertificate`).

No limit is taken: each multiplier and each tolerance gets its own grid and its own certificate.
The multiplier of strong duality is never computed, which is why the certificate is needed at
every multiplier.

### The certificate (`HalfEfficiency/Certificate/`)

This part proves the certificate property (`Discrete.hasCertificate`). The proof does not
use the paper's greedy algorithm. It works with finite sums only: no limit, no optimization, no
special function. Below, `f(0) > 0` is the mass of the lowest seller type, `F(s)` is the
seller's mass below index `s` (`cum`), and `z = 1/(1 + α)`.

*The multiplier zero.* At `α = 0` the rule that trades whenever `s < b` is a certificate, for
any nonnegative masses (`exists_rule_zero`, from `H_zero_half_indicator_nonneg`): the rents
drop out of `H(b)`, and what is left is half the gains of buyer `b` with the sellers below
him. Everything else is about `α > 0`.

*Threshold rows and the row identity* (`ThresholdRow.lean`). Look at one row of a rule, the
trades of one buyer index `b`. A *threshold row* serves the sellers from the bottom up until a
given mass `m` is used up: the sellers below some index trade for sure, one seller trades with
a fraction, and the sellers above do not trade (`thresholdRow`). Such a row is determined by
one number, the mass it serves. If every row is a threshold row, with served masses `m(b)`
between 0 and `F(b)`, the row function is an explicit expression in the sequence `m`
(`H_thresholdRow`):

`H(b) = (1 + α) b m(b) - (virtual cost of the served mass) - α (m(0) + … + m(b - 1)) - β A(b)`.

Here the virtual cost of the served mass adds up, over the sellers served, the amount taken
from each times her virtual cost `(1 + α) s + α F(s)/f(s)` (`rowCost`, `costMass`), and
`A(b) = ∑ over s < b of f(s)(b - s)` is the first-best term (`cumArea`). The identity needs no
regularity. It turns the search for a certificate into a search for one real sequence. A
*mass solution* is a nondecreasing sequence `m` with `0 ≤ m(b) ≤ F(b)` whose *row slacks*, the
right side above at `β = 1/2`, are all nonnegative (`IsMassSolution`, `rowSlack`). Its
threshold rule is a certificate as long as the seller's support has no holes
(`exists_rule_of_isMassSolution`), and for `α > 0` weak regularity rules out holes
(`pos_of_pos_succ`).

*The virtual sequence* (`VirtualSeq.lean`, `Masses.lean`). The lowest seller type has virtual
cost zero (`costMass_zero`). So a row that serves at most `f(0)` takes everything from the
lowest type, and the virtual cost of the row is zero (`rowCost_eq_zero`). Setting every row
slack to zero then gives a linear recursion: the *virtual sequence* `ℓ`, with `ℓ(0) = 0` and

`ℓ(b + 1) = (1 - z/(b + 1)) ℓ(b) + z F(b + 1) / (2(b + 1))`

(`virtualSeq`, `atomSeq`; the identity `(1 + α) b ℓ(b) = α (ℓ(0) + … + ℓ(b - 1)) + A(b)/2` is
`atomSeq_identity`). It is the sequence of masses that the lowest type alone would have to
serve. Each step is an average of the previous term and `F(b + 1)/2`, so the sequence is
nondecreasing and at most half the mass below (`virtualSeq_mono`, `virtualSeq_le_half`). Two
facts make it the backbone of the proof. Every sequence with nonnegative row slacks lies
above it, row by row, because the virtual cost of a row is never negative (`atomSeq_le`). And
if it never exceeds `f(0)`, it is itself a mass solution, with every row slack zero
(`isMassSolution_atomSeq`). This settles a seller with a single type: her mass below any
index is at most `f(0)`, so the virtual sequence never exceeds `f(0)/2`.

*Merging the two lowest types* (`Merge.lean`). Suppose the virtual sequence does exceed
`f(0)`, and let row `k + 1` be the first row where it does. Then `k ≥ 1`, because the
sequence is 0 at row 0 and `z f(0)/2` at row 1 (`exists_first_exceeding`). From that row on,
the lowest type cannot serve the rows alone. The proof passes to a seller with one type
fewer: the *merged seller* puts the masses of the two lowest types together at index 0 and
moves every higher type down one index, `(f(0) + f(1), f(2), f(3), …)` (`mergeLow`). Merging
keeps weak regularity (`IsWeaklyRegular.mergeLow`), and the quantities of the merged seller
are those of the original one moved by one index: her mass below `j + 1` is the original mass
below `j + 2` (`cum_mergeLow_succ`), and the virtual cost of a threshold row that uses up the
lowest type is, up to explicit terms, the cost of the same mass for the merged seller one row
lower (`rowCost_eq_mergeLow`).

*Splicing* (`Splice.lean`). Suppose the merged seller has a mass solution `μ`. The *spliced
sequence* follows the virtual sequence of the original seller up to row `k`, and from row
`k + 1` on it follows `μ` one row later: `m(b) = ℓ(b)` for `b ≤ k` and `m(b) = μ(b - 1)` for
`b > k` (`spliceSeq`). The shift by one row matches the shift of the seller's types. Up to row
`k` every row slack is zero (`rowSlack_spliceSeq_of_le`). Above it, the row slack of the
spliced sequence at row `b + 1` is at least the row slack of `μ` at row `b` plus `1 + α` times
one number that does not depend on `b`, the *splice gap* at `k` (`rowSlack_spliceSeq_succ`;
the number is identified by `spliceGap_identity`, using that `μ` lies above the merged
seller's virtual sequence). The splice gap compares the two virtual sequences at the junction:
it is `k` times the merged seller's virtual sequence at row `k`, minus `k + 1` times the
original seller's at row `k + 1`, plus `z f(0)` (`spliceGap`). So as soon as the splice gap is
nonnegative, the spliced sequence is a mass solution for the original seller
(`isMassSolution_spliceSeq`); a nonnegative splice gap also makes `μ(k)` exceed `f(0)`, so
the sequence keeps rising at the junction (`lt_of_spliceGap_nonneg`). This step uses no
regularity.

*Why the splice gap is nonnegative: a comparison seller* (`Comparison.lean`). Weak regularity
does its real work in one inequality, the *core inequality*: if the virtual sequence first
exceeds `f(0)` at row `k + 1`, the splice gap at `k` is nonnegative (`spliceGap_nonneg`). The
proof compares the seller with a seller whose virtual cost is constant. For each `k` there is
a cumulative sequence, equal to 1 at index 1, whose virtual cost is the same at every index
from 1 to `k`: `k + z` in units of `1 + α` (`cmpCum`). For this comparison seller both numbers
that matter can be computed, and both are on the right side: her virtual sequence at row
`k + 1` is below 1, the mass of her lowest type, and her splice gap at `k` is nonnegative
(`virtualSeq_cmpCum_lt_one`, `spliceGap_cmpCum_nonneg`; the computation is described below).

*Single crossing* (`CoreInequality.lean`, `Crossing.lean`). Scale the comparison seller so
that her lowest mass is `f(0)`; then the two cumulative sequences agree at index 1. From index
`j` to `j + 1` the seller's cumulative mass grows at least as fast as the comparison's exactly
when her virtual cost at `j` is at most the comparison's constant level
(`ratio_mul_cum_le_iff`). Under weak regularity, a nondecreasing discrete virtual cost, this
happens on an initial stretch of indices (`costMass_le_of_succ`). So the seller's cumulative
mass first runs above the comparison and then below it: once it falls below, it never comes
back above, and the two cross at most once (`le_of_lt_of_ratio`, `cum_single_crossing`).

*Two weighted sums* (`DecayProd.lean`). Dividing the recursion of the virtual sequence by the
*decaying product* `p(j) = (1 - z)(1 - z/2)⋯(1 - z/j)` (`decayProd`) turns it into a sum: the
virtual sequence at a row is a combination of the values `F(1), F(2), …` with positive weights
(`virtualSeq_eq_sum`). The splice gap at `k` is also such a combination (`spliceGap_eq_sum`):
the value `F(u + 2)` gets the weight it has in the virtual sequence at row `k + 1`, up to a
positive constant, multiplied by an extra factor `(k - 1 - u)/(u + 1)` that decreases with `u`;
there is also a term in `F(1)`. The extra factor tilts the weights toward the low indices.

*Chebyshev's sum inequality* (`Crossing.lean`). Let `d` be the seller's cumulative mass minus
the scaled comparison. It is zero at index 1, and by single crossing it is first nonnegative,
then nonpositive. Its virtual sequence at row `k + 1` is positive: the seller's exceeds `f(0)`
there, and the scaled comparison's is below `f(0)`. The splice gap of `d` weights the same
values, but with weights tilted toward the low indices, where `d` is nonnegative; a
single-crossing form of Chebyshev's sum inequality (`sum_mul_mul_nonneg_of_single_crossing`)
turns "the first sum is nonnegative" into "the second is" (`spliceGap_nonneg_of_crossing`). The
splice gap is linear in the cumulative sequence (`spliceGap_sub_mul`), so the seller's splice
gap is that of `d` plus `f(0)` times the comparison's, and both are nonnegative.

*The closed form* (`Comparison.lean`). For the comparison seller the two numbers have finite
closed forms in the decaying products. With `S(n) = p(0)/z + p(1)/(1 + z) + … + p(n)/(n + z)`
(`partialSum`), the virtual sequence of the comparison seller for `k` at row `k + 1` is
`(z/2) ((k + z)/(k + 1)) S(k)` (`virtualSeq_cmpCum`), and the splice gap of the comparison
seller for `k + 1` at `k + 1` is `(z/2)(2 - z S(k) - p(k + 1))` (`spliceGap_cmpCum`). Both
facts then follow from one bound, which telescopes:
`z S(n) ≤ 2 - p(n)` (`mul_partialSum_le`). The first term of `z S(n)` is 1, and each later
term `z p(j)/(j + z)` is at most the drop `p(j - 1) - p(j)` of the decaying product; the drops
add up to `1 - p(n)`. So the virtual sequence is at most `((k + z)/(k + 1)) (1 - p(k)/2)`, a
product of two numbers below 1, and the splice gap is at least `(z/2)(p(k) - p(k + 1)) ≥ 0`.

*The induction* (`Certificate.lean`). For `α > 0`, every weakly regular seller with
nonnegative masses, `f(0) > 0` and finitely many types has a mass solution
(`exists_isMassSolution`), by induction on a bound `N` for her highest type with positive
mass. If the virtual sequence never exceeds `f(0)`, it is the solution; this is always so for
`N = 0`, a single type. Otherwise take the first row `k + 1` where it does. The merged seller
is weakly regular, has a positive lowest mass and a bound smaller by one
(`mergeLow_eq_zero`), so by induction she has a
mass solution; the splice gap at `k` is nonnegative by the core inequality; and splicing gives
a mass solution for the seller. Its threshold rule is the certificate (`hasCertificate`).
Unwinding the induction, the served masses follow the virtual sequence of the seller, then
that of the merged seller, then that of the seller with her three lowest types merged, and so
on, switching each time at the first row where the current virtual sequence exceeds the
current lowest mass.

*Where regularity is used.* Weak regularity enters in three places only: it rules out holes in
the support, it survives merging, and it makes the comparison cross only once. If the total
mass is at most twice `f(0)`, the virtual sequence is a mass solution with no regularity at
all (an `example` in `Masses.lean`). In general, without weak regularity the splice gap can be
negative (blueprint, end of section 7.7), so this construction can fail; whether the
certificate property holds for such sellers is not settled here.

### The lower bound for regular sellers (`HalfEfficiency/LowerBoundRegular.lean`)

The two parts combine in one line. A seller whose virtual cost `c₁(v, 1)` is nondecreasing has
weakly regular cell masses at every multiplier (`isWeaklyRegular_sellerMass`), the certificate
property is now a theorem, and the reduction gives

`FB / 2 ≤ SB` for every seller with a nondecreasing virtual cost and every buyer
(`half_firstBest_le_secondBest_of_monotoneOn`).

Its only hypothesis is the one on the seller; both distributions have continuous positive
densities, as everywhere in the library, and nothing is asked of the buyer's virtual value.
The uniform seller of section 5 meets the hypothesis (`Uniform.monotoneOn_virtualCost`). The
name of the theorem records the hypothesis on the seller; the next subsection removes it.

### The certificate without regularity, and the lower bound for all pairs (`HalfEfficiency/Discrete/General.lean`, `Certificate/General.lean`, `LowerBoundGeneral.lean`, `Certificate/CumCost.lean` to `Certificate/CertificateAll.lean`, `LowerBoundAll.lean`)

The construction above uses weak regularity of the seller's masses, and it can fail without
it. A different construction covers every seller; it uses the regular case once, as a black
box. The chain of lemmas, with every Lean name, is `blueprint/general-certificate.md`.

*Rules that may trade above the diagonal* (`Discrete/General.lean`, `Certificate/General.lean`,
`LowerBoundGeneral.lean`). It is convenient to allow a rule to trade between buyer `b` and a
seller `s ≥ b`. The contribution `HFull(b)` of a buyer to the discrete Lagrangian is written
for such rules, and cutting a rule back to the triangle `s < b` keeps it monotone and does not
decrease `HFull` (`HFull_le_HFull_cutRule`). So the certificate property for these rules
(`Discrete.HasGeneralCertificate`) is the certificate property of the previous subsection with
weak regularity removed (`hasGeneralCertificate_iff`), and the reduction of the lower bound goes
through unchanged with it (`half_firstBest_le_secondBest_of_hasGeneralCertificate`).

*The seller's cost polygon and its lower hull* (`CumCost.lean`, `Hull.lean`, `ChainCost.lean`,
`Envelope.lean`). Plot, for each seller index `u`, the mass `F(u)` below `u` against the total
virtual cost of serving all of it (`cumCost`). For a weakly regular seller these points lie on
a convex curve; in general they do not. Take the lower hull of the points, built by gift
wrapping: from the current vertex, go to the point of least slope (the farthest one in case of
ties), until the total mass is reached (`hullVertex`). The polygon through the hull vertices
(`envCost`) is convex, nonnegative, zero on `[0, f(0)]`, and lies on or below the cost of every
seller of positive mass (`envCost_le`).

*Ironed rows* (`Blocks.lean`, `IronedRow.lean`). The hull vertices cut the sellers into blocks
of consecutive indices. An ironed row of mass `m` serves whole blocks from the bottom up and
the next block in the same proportion for all its sellers. It serves mass `m` at cost
exactly `envCost(m)` (`sum_mul_ironedRow`, `sum_ironedRow_mul_costMass`), is nondecreasing in
`m` and nonincreasing in the seller's index.

*A regular seller on a finer grid* (`FineScheme.lean`, `FineMass.lean`). Refine the grid `K`
times and scale the polygon by `K`. A step-by-step scheme picks masses `F_K(j)` so that the
cost points of the fine seller lie on or above the scaled polygon, each as far right as
possible (`fineCum`): each step takes the largest point where a concave defect is still
nonnegative. The fine seller has no holes and is weakly regular, because its cost increments
are chords of a convex function (`isWeaklyRegular_fineMass`), and the cost of any of its
threshold rows is at least the scaled polygon (`le_rowCost_fineMass`).

*Back to the original grid* (`FineComparison.lean`, `ConvexMinorant.lean`). The regular case
gives a mass solution `μ` of the fine seller. Its values at the fine buyers `K b` give masses
`m(b) = μ(K b)` for the original buyers. Three inequalities compare the two grids: the fine
row cost is at least `K` times the polygon; the fine rents are at least `K` times the coarse
rents plus `(K - 1) α μ(1)`, and `μ(1) ≥ f(0) / (2 (1 + α))`; the fine first-best term is at
least `K` times the coarse one minus `(1 + α) F(N)` (`mul_cumArea_sub_le_fineArea`). With
`(1 + α)² F(N) ≤ α (K - 1) f(0)` the losses are covered, and every coarse row inequality holds
with the polygon as cost (`exists_masses_of_convex_minorant`).

*The certificate and the bound* (`CertificateAll.lean`, `LowerBoundAll.lean`). The rule that
serves buyer `b` with the ironed row of mass `m(b)` has `HFull(b) ≥ 0` for every `b`
(`exists_HFull_nonneg`); at `α = 0` the rule that trades whenever `s < b` works. This is
`Discrete.hasGeneralCertificate`, and after cutting the rule to the triangle,
`Discrete.hasCertificate_of_nonneg`. With the reduction:

`FB / 2 ≤ SB` for every seller and every buyer with continuous positive densities
(`half_firstBest_le_secondBest`).

### What is and is not proved

- *Proved:* the two benchmarks, `0 ≤ SB ≤ FB`, the same second best under weak budget balance,
  attainment under regularity, the layer-cake formula, the weak-duality bound with no
  regularity, and the tightness of one half, for budget balanced and for weakly budget balanced
  mechanisms. Also proved: every step of the reduction (the discrete model and its identity,
  strong duality by separation, the discretization estimates) and the reduction itself
  (`half_firstBest_le_secondBest_of_hasCertificate`); the certificate property
  (`Discrete.hasCertificate`); and so the lower bound `FB / 2 ≤ SB` for every seller whose
  virtual cost is nondecreasing and every buyer, both with continuous positive densities
  (`half_firstBest_le_secondBest_of_monotoneOn`), and, by the mirror symmetry
  (`secondBest_mirror`), for every buyer whose virtual value is nondecreasing and every seller
  (`half_firstBest_le_secondBest_of_monotoneOn_virtualValue`). Also proved: the reduction for
  rules that may trade above the diagonal (`half_firstBest_le_secondBest_of_hasGeneralCertificate`), the
  certificate without regularity (`Discrete.hasGeneralCertificate`,
  `Discrete.hasCertificate_of_nonneg`), and so the lower bound `FB / 2 ≤ SB` for every pair with
  continuous positive densities (`half_firstBest_le_secondBest`).
- *The class of distributions.* The paper allows every probability distribution on `[0, 1]`,
  atoms included, and its extremal family has atoms. Here both sides have continuous positive
  densities. A pair of densities on `[0, 1]` is also a pair in the paper's sense, and for such a
  pair the two definitions of the second best agree (an informal step, argued in the blueprint,
  section 0, from Theorem 1 of section 5). So tightness within the smaller class implies
  tightness in the paper's class, because the infimum of `SB / FB` is taken over fewer pairs.
  For the lower bound it is the other way round: a bound proved for fewer pairs is a special
  case of the paper's statement, not the whole of it.
- *A different route.* The paper computes the best mechanism of its family exactly. Here one
  weight and the duality bound suffice, and the first best is bounded below by elementary
  estimates; the paper's closed forms are not formalized. For the lower bound, neither part
  is the paper's: the reduction proves strong duality in the continuous model and discretizes
  once for each multiplier, with no limit, and the certificate is built by merging and
  splicing, without the paper's greedy algorithm, whose analysis is not formalized. Without
  regularity the certificate comes from the lower hull of the seller's cost points and one
  application of the regular case on a finer grid; the paper's ironing lemma is not
  formalized.
- *What "tight" means here.* The infimum of `SB / FB` over pairs with `FB > 0` is at most `1/2`.
  With the lower bound for all pairs it equals `1/2`; this equality is not stated as a separate
  theorem.
- *Not proved: distributions without densities.* The paper states `FB / 2 ≤ SB` for every pair
  of distributions on `[0, 1]`. Here it is proved for every pair with continuous positive
  densities, not for distributions with atoms or gaps in the support.
  `blueprint/half-efficiency.md`, section 7, lists the steps of the proof, section 8 its
  differences from the paper's route, and `blueprint/general-certificate.md` the chain of
  lemmas for sellers without regularity.

## 10. Dissolving a two-person partnership with different value distributions

Partner `0` owns the share `r` of an asset and partner `1` the share `1 - r`. Each knows
the value per unit of the asset to them; the values are independent, with distributions `D₀`
and `D₁` (continuous positive densities on intervals, which may differ). A mechanism decides
how much of the asset each partner ends with and what they pay each other. The *first best*
`FB(r)` is the expected gain from moving the asset to whoever values it more; the *second
best* `SB(r)` is the supremum of the expected gains over Bayesian incentive compatible,
interim individually rational, ex post budget balanced mechanisms.

### Step 1. The model and two lots (`Partnership/TwoPartner.lean`, `TwoLot.lean`, `Relabel.lean`, `HalfEfficiency.lean`)

The two-partner problem is built on the bilateral trade environment of section 5. The first
best splits into two bilateral first bests: partner `0` selling the lot `r` to partner `1`
and partner `1` selling the lot `1 - r` to partner `0`, so
`FB(r) = r · FB(D₀ → D₁) + (1 - r) · FB(D₁ → D₀)` (`TwoPartner.firstBest_eq`). In particular
`FB` is affine in `r`. Running a bilateral mechanism on each lot gives
`SB(r) ≥ r · SB(D₀ → D₁) + (1 - r) · SB(D₁ → D₀)` (`TwoPartner.secondBest_ge`); with a single
owner the problem is bilateral trade (`secondBest_one`, `secondBest_zero`), and exchanging the
partners exchanges `r` and `1 - r` (`secondBest_relabel`). So the one-half bound of section 9
for all pairs, applied to both directions of trade, gives `FB(r) / 2 ≤ SB(r)` at every share
for every pair of distributions (`TwoPartner.half_firstBest_le_secondBest`). The special case
in which both partners' virtual costs are nondecreasing needs only the bound for regular
sellers (`half_firstBest_le_secondBest_of_monotoneOn`).

### Step 2. Mixing mechanisms (`Partnership/Mixing.lean`)

Take a feasible mechanism at the share `r'` and one at the share `r''`, and a weight `a` in
`[0, 1]`. The mechanism that applies the allocation and payments of the first with weight
`a` and those of the second with weight `1 - a` is feasible at the share `a r' + (1 - a) r''`:
incentive compatibility, individual rationality and budget balance are all preserved by
convex combinations, because each partner's payoff is linear in the allocation, the
payments and the initial share. Its gains are the same combination of the two gains. Taking suprema gives
`a SB(r') + (1 - a) SB(r'') ≤ SB(a r' + (1 - a) r'')`: the second best is concave in the share
(`TwoPartner.concaveOn_secondBest`).

### Step 3. An efficient share (`Probability/CdfLine.lean`, `Partnership/EfficientRule.lean`, `NetGain.lean`, `EfficientShare.lean`)

The efficient rule gives the asset to the partner with the higher value. By the
Krishna–Perry theorem of section 3, an efficient feasible mechanism exists exactly when the
VCG surplus is nonnegative, that is, when the first best is at most the sum of the two
partners' least interim welfares. Let `g(v₀, v₁)` be the gain of the efficient rule at the
values `v₀`, `v₁`, and let `m` be a point with `D₁.cdf m = r` and `D₀.cdf m = 1 - r`. Then
partner `0`'s interim welfare `t ↦ E[g(t, v₁)]` is smallest at `t = m`, because
`D₁.cdf m = r`, and partner `1`'s interim welfare `s ↦ E[g(v₀, s)]` is smallest at `s = m`,
because `D₀.cdf m = 1 - r`. The pointwise inequality `g(v₀, v₁) ≤ g(v₀, m) + g(m, v₁)`
gives `FB(r) ≤ E[g(v₀, m)] + E[g(m, v₁)]`, the sum of the two least interim welfares. So at
such a share
`SB(r) = FB(r)` (`TwoPartner.secondBest_eq_firstBest_of_cdf_eq`, with the mechanism in
`exists_isEfficient_of_cdf_eq`). The point exists for every pair: `D₀.cdf + D₁.cdf` is
continuous and nondecreasing on the line, from `0` far to the left to `2` far to the right,
so it takes the value `1` somewhere, and `r = D₁.cdf m` is then in `[0, 1]`
(`ValueDistribution.exists_cdf_add_cdf_eq_one`, `TwoPartner.exists_efficientShare`). When
the supports do not overlap, `r` is `0` or `1`: the partner with the higher values already
owns everything.

### Step 4. Posted prices (`BilateralTrade/PostedPrice.lean`)

Trading at a fixed price `p` whenever the seller's value is at most `p` and the buyer's at
least `p` is dominant-strategy incentive compatible, individually rational and budget
balanced. Its gains are `S.cdf p · E[(v - p)⁺] + (1 - B.cdf p) · E[(p - s)⁺]`, for the
seller's cost `s` and the buyer's value `v` (`BilateralTrade.gains_postedRule`), while the
first best is at most `E[(v - p)⁺] + E[(p - s)⁺]`, because `(v - s)⁺ ≤ (v - p)⁺ + (p - s)⁺`.
So the gains are at least `c` times the first best whenever `c ≤ S.cdf p` and
`c ≤ 1 - B.cdf p` (`BilateralTrade.mul_firstBest_le_gains_postedRule`). In the
partnership a posted price for partner `0`'s lot is a two-lot mechanism, so it is feasible
at every share (`TwoPartner.mul_gains_postedRule_mem_feasibleGains`). At the point `m` of
step 3, with efficient share `p = D₁.cdf m`, the posted price `m` secures the fraction
`1 - p` of the first-best gains from partner `0` selling.

### Step 5. The uniform bound (`Partnership/UniformBound.lean`)

Fix `r` and suppose `p ≤ r` (otherwise exchange the partners). Concavity between the
efficient share `p`, where `SB = FB`, and the share `1`, where the posted price gives
`SB(1) ≥ (1 - p) FB(D₀ → D₁)`, gives a lower bound on `SB(r)` that is linear in the two
bilateral first bests. With `s = √(1 - r)` and `c = 2 s / (1 + s)`, the identity
`(1 - c) r (1 - p) - p (r - p) = (p - (1 - s))²` shows that this lower bound is at least
`c · FB(r)` whatever `p` is. Since `c` decreases in `r` and `r, 1 - r ≤ R`, this gives
`2 √(1 - R) / (1 + √(1 - R)) · FB(r) ≤ SB(r)` for every `r` in `[0, 1]`
(`TwoPartner.lowerRatio_mul_firstBest_le_secondBest`), and `(2 √2 - 2) FB ≤ SB` at equal
shares (`TwoPartner.sqrt_two_mul_firstBest_le_secondBest`). No lower bound for bilateral
trade enters: only the posted price, concavity and the efficient share.

### Step 6. A larger constant for unequal shares (`Partnership/HalfEfficiency.lean`)

The same argument with a larger constant at the share `1`: there the problem is bilateral
trade, so the one-half bound for all pairs and the posted price together give
`SB(1) ≥ c · FB(D₀ → D₁)` with `c = max (1/2) (1 - p)`. For `r ≥ 3/4` and `p ≤ r` the lower
bound from concavity is then at least `FB(r) / (2r)`: when `p ≥ 1/2` use `c ≥ 1/2`, and the
inequality needed reduces to `(1 - r)(p - 1/2) ≥ 0`; when `p ≤ 1/2` use `c ≥ 1 - p`, and it
reduces to `(1/2 - p)(2r - 1 - p) ≥ 0`, true because `2r - 1 ≥ 1/2`. When `p ≤ r ≤ 1/4`, the
larger share is `1 - r ≥ 3/4`, and the posted price and concavity, as in Step 5, give at
least `2/3` of the first best, which is at least `1 / (2 (1 - r))`. Exchanging the partners covers `r ≤ p`. So
`FB(r) / (2R) ≤ SB(r)` whenever `R = max r (1 - r) ≥ 3/4`
(`TwoPartner.firstBest_div_two_mul_max_le_secondBest`). At `R = 3/4` the two constants agree
(`2/3`); for `R > 3/4` the constant `1 / (2R)` is the larger one, and it is at least `1/2`.
At every share the second best is at least the larger of the uniform constant and `1/2` times
the first best (`TwoPartner.max_lowerRatio_half_mul_firstBest_le_secondBest`).

### Step 7. Arbitrary laws and the worst-case ratio (`Probability/CdfLeft.lean`, `Partnership/Law/`)

Steps 2, 3, 4 and 5 do not need densities. `Partnership/Law/` repeats them for two arbitrary
value laws `L₀`, `L₁` (`ValueLaw`: any probability law on a compact interval, atoms and gaps
allowed), in the namespace `LawTwoPartner`. As everywhere in the library, the incentive and
participation constraints are imposed at every valuation of each law's interval.

- The model (`Basic.lean`, `Prior.lean`, `Density.lean`). The gains, the first best and the
  second best are defined as before. For `r` in `[0, 1]` the set of feasible gains is nonempty
  and bounded above, so the second best is a supremum of real numbers, with
  `0 ≤ SB(r) ≤ FB(r)`; the first best is affine in `r` (`firstBest_mix`). For two laws with
  densities the new benchmarks are the old ones (`secondBest_toValueLaw`), so the results of
  Steps 1 to 6 are special cases.
- Mixing and exchange (`Mixing.lean`, `Relabel.lean`): the same mixtures of mechanisms give
  concavity of `SB` on `[0, 1]` (`concaveOn_secondBest`), and exchanging the partners
  exchanges `r` and `1 - r` (`secondBest_relabel`).
- Efficient shares with atoms (`Quantile.lean`, `EfficientRule.lean`, `NetGain.lean`,
  `EfficientShare.lean`). With atoms there may be no point where `F₁(m) = r` and
  `F₀(m) = 1 - r`. Instead, `m` is a common quantile at the share `r` when
  `F₁(m-) ≤ r ≤ F₁(m)` and `F₀(m-) ≤ 1 - r ≤ F₀(m)`, with `F(m-)` the left limit of the
  distribution function (`CdfLeft.lean`). The least `m` with `F₀(m) + F₁(m) ≥ 1` is a common
  quantile at every share between `max(F₁(m-), 1 - F₀(m))` and `min(F₁(m), 1 - F₀(m-))`, and
  this interval is nonempty. At a common quantile partner `0`'s interim welfare is smallest at
  `m`, because the one-sided derivatives of the expected first-best gain bracket the slope `0`
  there; the same holds for partner `1`, and the Krishna–Perry criterion gives an efficient
  feasible mechanism, so `SB(r) = FB(r)` on the whole interval
  (`secondBest_eq_firstBest_of_mem_Icc`).
- Posted prices (`PostedGains.lean`, `PostedPrice.lean`): a posted price for either partner's
  lot is feasible at every share, and at a common quantile `m` for the share `q` the price `m`
  gives `(1 - q) · r · FB(1) ≤ SB(r)` and `q · (1 - r) · FB(0) ≤ SB(r)` at every share `r` in
  `[0, 1]`.
- The uniform bound (`UniformBound.lean`): the argument of Step 5 then gives
  `2 √(1 - R) / (1 + √(1 - R)) · FB(r) ≤ SB(r)` for every `r` in `[0, 1]` and every pair of
  laws (`LawTwoPartner.lowerRatio_mul_firstBest_le_secondBest`), with no lower bound for
  bilateral trade.
- The worst-case ratio (`Ratio.lean`): `rho r` is the infimum of `SB(r) / FB(r)` over the pairs
  of laws with `FB(r) > 0`. The set of these ratios is nonempty, and for `r` in `[0, 1]` it lies
  in `[0, 1]`, so the infimum is a real one. The library proves
  `2 √(1 - R) / (1 + √(1 - R)) ≤ rho r` and `rho r ≤ 1` for `r` in `[0, 1]`,
  `2 √2 - 2 ≤ rho (1/2)`, `rho (1 - r) = rho r`, and
  `min (rho r') (rho r'') ≤ rho (a r' + (1 - a) r'')` for `a`, `r'`, `r''` in `[0, 1]`
  (from concavity of `SB` and affinity of `FB`).

### Step 8. Seven eighths at equal shares (`Mechanism/ExAnteBudget.lean`, `Partnership/Law/Anchored.lean`, `Median.lean`, `LayerCake.lean`, `MedianSplit.lean`, `MedianSplitGains.lean`, `MedianSplitBudget.lean`, `SevenEighths.lean`, `Analysis/PrimitiveSubst.lean`, `MonotonePair.lean`, `MonotonePairRefined.lean`, `MonotonePairBound.lean`)

For every pair of laws, `7/8 · FB(1/2) ≤ SB(1/2)`
(`LawTwoPartner.seven_eighths_mul_firstBest_le_secondBest`), hence `7/8 ≤ rho (1/2)`
(`LawTwoPartner.seven_eighths_le_rho_half`).

- From an expected surplus to ex post balance (`ExAnteBudget.lean`). For two agents, a
  mechanism that is Bayesian incentive compatible and interim individually rational and whose
  expected payments sum to a nonnegative number can be replaced by one with the same allocation
  that is also ex post budget balanced
  (`Mechanism.exists_isBIC_isIR_isBudgetBalanced_of_sum_expectedPayment_nonneg`): each agent
  pays the difference of the two interim expected payments, and agent `0` is credited with the
  expected surplus.
- Anchored payments (`Anchored.lean`). For an allocation rule whose interim slopes are
  nondecreasing, envelope payments with a common zero-utility anchor give an incentive
  compatible and individually rational mechanism; when its expected payments sum to a
  nonnegative number its gains are feasible (`LawTwoPartner.gains_mem_feasibleGains_of_anchored`).
- Medians and the first best (`Median.lean`, `LayerCake.lean`). Every law has a median, with
  atom weights at the median that split its mass in two halves; the first best at equal shares
  is written as an integral of the two distribution functions.
- The median-split rule (`MedianSplit.lean`, `MedianSplitGains.lean`,
  `MedianSplitBudget.lean`). If the medians `a` of `L₀` and `b` of `L₁` are equal, the efficient
  rule is feasible. Otherwise, say `a < b`, choose a cut `m` between them. Outside the two squares
  `(a, m]²` and `(m, b)²` of the value plane the rule is efficient; inside them the whole asset
  goes to partner `0`, the partner with the lower median (at the medians themselves, atoms are
  split by their weights). Its interim slopes are nondecreasing,
  nonpositive below `m` and nonnegative above `m`, so `m` is a common zero-utility anchor; its
  gains are `FB - (J - K(m)) / 4`, with `X = 2 F₀ - 1`, `Y = 1 - 2 F₁` and `J`, `K` as below
  (`LawTwoPartner.gains_splitRule`), and its expected budget surplus is nonnegative, so it is
  feasible (`LawTwoPartner.splitRule_gains_mem_feasibleGains`).
- The scalar inequality (`PrimitiveSubst.lean`, `MonotonePair*.lean`). Let `a < b`, `X`
  nondecreasing and `Y` nonincreasing, both with values in `[0, 1]` on `(a, b)`, and suppose
  `K(z) = Y(z) · ∫ₐᶻ X + X(z) · ∫ᶻᵇ Y ≤ M` for every `z` in `(a, b)` (`MonotonePair a b X Y M`).
  Then `7 J - 8 M ≤ b - a` with `J = ∫ₐᵇ X · Y` (`MonotonePair.seven_mul_sub_eight_mul_le`). The
  proof splits `[a, b]` into three pieces by the values of the cumulative integral, integrates
  pointwise bounds on each piece by a change of variables along the cumulative integral, and
  finishes with two cubic polynomial inequalities on `[0, 1]`.
- Conclusion (`SevenEighths.lean`). With `M = J - 4 (FB - SB)`, the scalar inequality gives
  `32 (FB - SB) ≤ (b - a) + J`, and `(b - a) + J ≤ 4 FB`, so `FB - SB ≤ FB / 8`. If `b < a`
  the partners are exchanged.

### Step 9. An upper bound from an explicit family (`Partnership/Law/Rent.lean`, `Partnership/Extremal/`)

Steps 5 to 8 bound `rho` from below. An upper bound needs one pair of laws whose second best is
small compared with its first best, and an upper bound on that second best which holds for
every feasible mechanism, not only for the mechanisms one can write down.

- The family (`Extremal/Law.lean`, `Cdf.lean`, `Moments.lean`). For `0 < x < 1/2` and
  `0 < k < 1`, partner `0`'s value has `P(v > t) = (x/t)^k` for `t` in `[x, 1)` and an atom of
  mass `x^k` at `1`: a density `k x^k t^(-k-1)` on `[x, 1)` plus a point mass. Partner `1`'s
  value is `1 - v` for such a `v`, so its law lives on `[0, 1 - x]`. Both are built as
  `ValueLaw`s whose interval is exactly the support, and the library proves their distribution
  functions, means and atoms.
- The rent inequality (`Law/Rent.lean`). For a Bayesian incentive compatible, interim
  individually rational, budget balanced mechanism, the gains are the sum of the two partners'
  expected utilities. The payoff formula of the general environments (`Mechanism/`) writes
  partner `0`'s expected utility as its utility at the lowest type plus the integral of its
  interim slope against the upper tail of `L₀`, and partner `1`'s as its utility at the highest
  type minus the integral of its interim slope against the strict lower tail of `L₁`. Individual
  rationality makes both anchor utilities nonnegative, so the gains are at least the difference
  of the two integrals (`LawTwoPartner.rent_inequality`).
- Weak duality (`Extremal/Dual.lean`). For the family the tails are explicit, and the rent
  inequality becomes `E[(w₀(v₀) + w₁(v₁)) (y − q)] ≤ k · gains`, with `y` partner `0`'s final
  share and explicit weights `w₀`, `w₁`. Since the gains are `E[(y − q)(v₀ − v₁)]`, this gives
  `(1 − k) · gains ≤ E[(y − q) β]`, where `β = (v₀ − v₁) − w₀(v₀) − w₁(v₁)` equals `1` when
  `v₀ = 1` and `v₁ = 0`, `0` when exactly one of the two holds, and `−1` otherwise. Maximizing
  `(y − q) β` over `y` in `[0, 1]` case by case and taking expectations bounds the gains of every
  feasible mechanism, hence the second best:
  `SB(q) ≤ UB q x k = ((x^k)^2 − q (2 x^k − 1)) / (1 − k)` (`Extremal.secondBest_le_UB`).
- The first best (`Extremal/FirstBest.lean`, `Closed.lean`). For any two laws the first best at
  the share `1` is an integral of the product of a distribution function and a tail; for the
  family this gives `FB q x k = (1 − q) · meanGap x k + revGains x k`, where `revGains` contains
  the incomplete beta integral `∫ v^(−k) (1 − v)^(−k)` over `[x, 1 − x]`, and `FB q x k > 0`
  (`Extremal.firstBest_family`, `Extremal.FB_pos`).
- The bound on `rho` (`Extremal/Main.lean`). Since the pair belongs to the set over which `rho`
  is an infimum, `rho q ≤ UB q x k / FB q x k`, and by `rho (1 − q) = rho q` the same bound holds
  at `1 − q` (`Extremal.rho_le_UB_div_FB`, `Extremal.rho_one_sub_le_UB_div_FB`). `Extremal.B q`
  is the infimum of these bounds over all parameters, and `rho q ≤ B q`.
- The number (`Extremal/Series.lean`, `Numeric.lean`). At `k = 1/13` and `x = (11/13)^13` the
  power `x^k = 11/13` is rational, so `UB (1/2) x k = 125/312` exactly. The first best contains
  `(1 − x)^(12/13)`, `4^(1/13)` and the incomplete beta integral; the first two are bounded by
  comparing thirteenth powers of rational numbers, and the integral from below by a truncated
  binomial series with seventeen terms. Everything is a comparison of rational numbers checked
  by `norm_num`, and gives `rho (1/2) ≤ 0.968582` (`Extremal.rho_half_le`). The paper's value
  0.968580 is at numerically optimized parameters. The attainment of the least bound of the
  family at equal shares is in Step 18 and the value `rho(1/2) = B(1/2)` in Step 26, for the
  value laws of this section; the limit of the bound at the endpoints, the value in the
  generality of the paper (Theorem 4.12 of the paper: laws with finite means and unbounded
  supports; proved on paper and computer-assisted) and the conjecture that the family is
  extremal at the other interior shares are not formalized.
- Series bounds for the incomplete beta integral (`Partnership/Scalar/`). The sharp constant at
  equal shares leads to a scalar problem whose denominator contains the integral `Hint x y k` of
  `t^(−k) (1 − t)^(−k)` over `[x, 1 − y]`. With `J z k`, the same integral over `[0, z]`, the
  substitution `t ↦ 1 − t` gives `J (1 − z) k = J 1 k − J z k` and `J 1 k = 2 J (1/2) k`, so
  `Hint` is a combination of values of `J` at arguments in `[0, 1/2]`
  (`Extremal.Hint_eq_of_le_half`, `Extremal.Hint_eq_of_half_le`). There `(1 − t)^(−k)` is the
  binomial series `∑ c n t^n` with `c n = binomCoeff k n`, all terms nonnegative and `c n ≤ 1` for
  `0 ≤ k ≤ 1`. Cutting it after `N` terms gives a lower bound; the remainder is at most
  `c N t^N / (1 − t) ≤ 2 t^N` for `t ≤ 1/2` (shown by differentiating a comparison function).
  Integrating term by term against `t^(−k)` turns `t^n` into `z^(n+1−k) / (n + 1 − k)`, so
  `z^(1−k) ∑_{n<N} c n z^n / (n + 1 − k) ≤ J z k` and `J z k` exceeds this sum by at most
  `2 z^(N+1−k) / (N + 1 − k)` (`Extremal.J_lower`, `Extremal.J_upper`). Both bounds are finite sums
  of explicit terms, which is the form needed to evaluate `J` with certified error.
- Two laws with different parameters (`Partnership/Scalar/`). `powerMeasure x k` is partner
  `0`'s law of the family for `0 < x < 1`, extended to `x = 0` and `x = 1` by the point masses
  at `0` and `1`, so it is defined for every `x` in `[0, 1]` (`PowerMeasure.lean`, with its mass
  `x^k` at `1` and its mean). The potential `E|V_x − τ|` is computed in closed form from the
  density and the atom; it is convex and 1-Lipschitz in `τ`, and continuous in `x` because the
  law tends to the point mass at `0` as `x → 0` and to the point mass at `1` as `x → 1`
  (`Potential.lean`). For independent `V_x` and `V_y`, `1 − V_y` has partner `1`'s law with
  parameter `y`, so `E|V_x + V_y − 1| = E|v₀ − v₁|` for that pair of laws, and for any pair
  `E|v₀ − v₁| = E v₀ − E v₁ + 2 E[(v₁ − v₀)⁺]`, the sum of the first bests at the shares `0` and
  `1`. As in the first best of Step 9, the last expectation is the integral of
  `P(v₀ ≤ u) P(v₁ > u)`; it contains the incomplete beta integral over `[x, 1 − y]` when
  `x + y < 1` and is `0` when `1 ≤ x + y`. This gives `(1 − k) E|V_x + V_y − 1| = Dxy x y k` in
  both cases; the endpoints `x, y ∈ {0, 1}` are the point masses (`Extremal.integral_abs_powerMeasure`, `PairInterior.lean`, `Pair.lean`). Since
  `V_y = 1` with probability `y^k` and `(1 − k) E V_x ≤ x^k`, also
  `(1 − k) E[(V_x − V_y)⁺] ≤ x^k (1 − y^k)` (`Extremal.integral_posPart_same_le`). For `x = y`
  the closed form agrees with the first best of Step 9:
  `Dxy x x k = 2 (1 − k) FB (1/2) x k` (`Extremal.Dxy_self_eq_firstBest`).
- Reduction to the diagonal (`Partnership/Scalar/`). The sharp constant at equal shares leads to
  a scalar problem in two atom masses `A`, `B` and an exponent `k`, with numerator `psi A B` and
  denominator `DAB A B k`. Put `x = A^(1/k)`, `y = B^(1/k)`. On the overlap region `x + y < 1`,
  `DAB` is an explicit expression plus `2(1 − k) A B Hint x y k`, where `Hint` integrates
  `t^(−k) (1 − t)^(−k)` over `[x, 1 − y]`. Differentiating in `A` moves the lower limit `x`; that
  boundary term cancels against the derivative of the other terms, which gives the first
  derivative and then `∂²DAB/∂A² = −(1 − k) x/(k A²) (2B(1 − x)^(−k) − 1)` and
  `∂²DAB/∂A∂B = 2(1 − k) Hint x y k` (`Derivatives.lean`). `DAB` is continuous on
  `[0, 1]² × (0, 1)`, also across `x + y = 1`, by dominated convergence for the integral
  (`Continuity.lean`). Along the segment `t ↦ (tA + (1 − t)B, (1 − t)A + tB)` the sum of the two
  masses is constant; the chain rule gives the second derivative of `F = psi − c DAB` along it as
  `(A − B)² (c(1 − k) antiS − 4)`. If this is nonnegative on the segment, `F` is convex there; it
  takes equal values at both ends by symmetry, so its value at the midpoint, a diagonal point, is
  at most its value at `(A, B)` (`Extremal.psi_sub_mul_DAB_antidiag`, `Antidiagonal.lean`). The
  conditions that the segment stays in the overlap region and that `4 ≤ c(1 − k) antiS` on it are
  hypotheses of the theorem.
- The derivative in `k` (`Partnership/Scalar/JKBasic.lean`, `JDerivK.lean`, `DerivK.lean`,
  `HarmBounds.lean`, `JSeriesK.lean`). Differentiating `t^(−k) (1 − t)^(−k)` in `k` gives
  `−log (t (1 − t)) t^(−k) (1 − t)^(−k)`; its integral over `[0, z]` is `JK z k`, and over
  `[x, 1 − y]` it is `HintK x y k`. The derivative has an integrable singularity at `t = 0`,
  dominated near `k` by its value at the larger exponent `(k + 1)/2`, so differentiation under the
  integral sign gives that `JK z k` is the derivative of `J z k` in `k` for `z ∈ (0, 1)` and
  `k < 1` (`Extremal.hasDerivAt_J_k`). As for `J`, the reflection `t ↦ 1 − t` writes `HintK` as a
  combination of values of `JK` at arguments in `[0, 1/2]` (`Extremal.HintK_eq_of_le_half`,
  `Extremal.HintK_eq_of_half_le`). On the overlap region the endpoints `x = A^(1/k)` and
  `y = B^(1/k)` move with `k`; combining the derivative of the explicit terms, of the moving
  endpoints and of `Hint` gives the derivative `DABk A B k` of `κ ↦ DAB A B κ` for
  `0 < k < 1`, `A, B ∈ (0, 1)` and `A^(1/k) + B^(1/k) < 1` (`Extremal.hasDerivAt_DAB_k`). For the
  series bounds, `−log (t (1 − t)) = −log t − log (1 − t)`; the factor `(1 − t)^(−k)` next to
  `−log t` is the binomial series `∑ c n t^n` with `c n = binomCoeff k n`, the factor
  `−log (1 − t) (1 − t)^(−k)` is `∑ c n h n t^n` with `h n = harm k n = ∑_{i<n} 1/(k + i)`, and
  `t^(n−k)` and `−log t · t^(n−k)` are integrated in closed form. Cutting after `N` terms gives the lower bound
  `z^(1−k) ∑_{n<N} c n z^n / (n + 1 − k) (h n + 1/(n + 1 − k) − log z) ≤ JK z k` for
  `z ∈ [0, 1/2]`, `0 < k < 1` (`Extremal.JK_lower`); the two remainders are at most `2 t^N` and
  `2 (1/k + N + 1) t^N` for `t ≤ 1/2` (shown by differentiating comparison functions,
  `HarmBounds.lean`), which gives the upper bound with the extra term
  `2 z^N / (N + 1 − k) (1/k + N + 1 + 1/(N + 1 − k) − log z)` inside the bracket
  (`Extremal.JK_upper`).

### Step 10. Finite instances and the duality step at equal shares (`Partnership/Finite/`, `Analysis/PlanarSeparation.lean`)

The sharp constant at equal shares is approached through finite instances: partner `0` has `n`
types with strictly increasing values `a` and positive probabilities `p`, partner `1` has `m`
types with values `b` and probabilities `q`, and a rule `y i j` in `[0, 1]` is partner `0`'s
final share. Incentive compatibility and individual rationality are imposed at these types, in
terms of interim utilities, and the budget is ex ante (`Finite/Model.lean`). This step proves
the duality that turns lower bounds on a Lagrangian into lower bounds on the second best.

- The rent of one side (`Cum.lean`, `SideRent.lean`, `RentUtility.lean`, `RentAnchor.lean`,
  `Rent.lean`). Anchor weights are nonnegative weights `M` on the types with sum one; they form
  a nonempty compact convex set. The rent `sideRent v w M X` sums, over consecutive types, the
  value step times the positive or negative part of the gap between the cumulative sums of `M`
  and of the probabilities `w`, weighted by the interim net shares `X`. Summation by parts and
  the two adjacent incentive constraints show that every nonnegative incentive compatible
  utility vector has expectation at least the rent, at any anchor weights
  (`sideRent_le_sum`). When `X` is nondecreasing the bound is attained: the cheapest utilities
  (between consecutive types they change by the value step times the point of
  `[X h, X (h + 1)]` nearest to zero, and they vanish where these slopes change sign) and
  explicit anchor weights, possibly split between two consecutive types, give equality
  (`exists_sum_eq_sideRent`); and the rent is concave, not linear, in the anchor weights
  (`concaveOn_sideRent`).
- Feasibility (`Rent.lean`). A feasible rule has nondecreasing interim net shares, and a rule
  with values in `[0, 1]` and nondecreasing interim net shares admits feasible utilities exactly
  when its gains are at least the sum of the two rents at every pair of anchor weights
  (`Instance.exists_isFeasible_iff`).
- The second best (`SecondBest.lean`, `Rules.lean`, `RulesTopology.lean`). The rule that leaves
  the shares unchanged is feasible with zero gains, the gains of every rule are at most the
  first best, so the second best is the supremum of a nonempty bounded set; the rules with
  nondecreasing interim net shares form a compact convex set, on which gains and rents are
  affine and continuous.
- The minimax step (`Saddle.lean`). For a fixed multiplier `κ ≥ 0` the Lagrangian
  `gains + κ (gains − rent₀ − rent₁)` is affine in the rule and convex in the anchor weights,
  so Sion's minimax theorem from mathlib gives a saddle point: if every pair of anchor weights
  has a rule with Lagrangian value at least `c`, one rule does for all pairs at once
  (`Instance.exists_forall_le_lagrangian`).
- The multiplier (`PlanarSeparation.lean`, `Duality.lean`). The pairs (gains, budget surplus at
  all anchor weights) attainable by rules form a closed convex lower set in the plane that
  contains `(0, 0)`. If the second best were below `c`, the point `(c, 0)` would lie outside it,
  and strict separation in the plane gives one multiplier `κ ≥ 0` with `g + κ s < c` on the
  whole set (`Instance.exists_multiplier_lt`). Together with the minimax step this proves that if
  for every `κ ≥ 0` and every pair of anchor weights some rule with nondecreasing interim net
  shares has Lagrangian value at least `c`, then `c ≤ SB`
  (`Instance.le_secondBest_of_forall_lagrangian`). Strong duality of linear programming is not
  used. The evaluation of the Lagrangian that gives the sharp constant is Step 25.

### Step 11. Virtual values of the finite-type dual (`Partnership/Finite/`)

This step is part of the proof of the sharp constant at equal shares (Step 26).
Each partner has finitely many types; for one partner write `v` for the values, `w`
for their probabilities (all positive) and `M` for anchor weights (nonnegative, sum one). The
gap `D i` is the cumulative sum of `M` up to `i` minus that of `w`, and the shared model
(`Model.lean`) defines the expected rent `sideRent` of an interim net share `X` and the virtual
value `α` (formula (17); the numbering of formulas follows
`blueprint/sharp-finite-virtual.md`).

- Formula (17) and the rent (`Virtual.lean`). The virtual value satisfies
  `w i α i = (w i + c i + d i) v i − c i v (i + 1) − d i v (i − 1)`, where the weight of the
  upper neighbour is `c i = k (D i)⁺` and that of the lower neighbour is `d i = k (D (i − 1))⁻`,
  missing neighbours having weight zero (`mul_virtualValue_eq`). Summation by parts over the
  gaps gives `∑ w i α i X i = ∑ w i v i X i − k · sideRent v w M X` for every `X`
  (`sum_mul_virtualValue`), and, when `M` and `w` have the same total,
  `∑ w i α i = ∑ ((1 − k) w i + k M i) v i` (`sum_mul_virtualValue_eq_sum`, identity (19)).
- The Lagrangian (`Instance.lagrangian_eq`). The Lagrangian with multiplier `κ ≥ 0` is the gains
  from the rule plus `κ` times the gains minus both rents. Writing the gains as the expectation
  of `(y − 1/2)` times the difference of the two values and applying the identity above to each
  partner with `k = κ / (1 + κ)` gives, for every rule and all anchor weights, `(1 + κ)` times
  the expectation of `(y − 1/2)` times the difference of the two virtual values.
- The inverse kernel (`VirtualMap.lean`, `Kernel.lean`). By formula (17) each value is a weighted
  mean of its virtual value and its two neighbours. So the smallest value is at least the
  smallest virtual value (a minimum principle), the map is injective and, being linear on a
  finite-dimensional space, bijective. Its inverse sends nonnegative vectors to nonnegative
  vectors, so its matrix `K` has nonnegative entries; constants are their own virtual values,
  so the rows of `K` sum to one. Each edge between neighbours enters (17) on one side only,
  according to the sign of its gap; comparing neighbours edge by edge shows that `K` maps
  nondecreasing vectors to nondecreasing vectors (`exists_kernel`).
- Thresholds (`ThresholdPos.lean`, `ThresholdNeg.lean`, `Threshold.lean`). Let `v` have as
  virtual values the indicator of the types above `j`. If `D j = 0`, `v` is that indicator.
  If the gaps are positive on the stretch `[i₀, j]` and the gap below `i₀` is not, `v` is `0`
  below `i₀`, `1` above `j`, and on the stretch the product of the factors
  `k D h / (w h + k D h)`, with the extra weight `k (D (i₀ − 1))⁻` added in the denominator at
  `h = i₀` (`threshold_of_gap_pos`, formula (24)); the mirror statement for a stretch of
  negative gaps starting at `j` is `threshold_of_gap_neg`. Each formula is proved by checking
  that the stated vector has the right virtual values and using injectivity. The gaps of anchor
  weights satisfy `D j ≤ 1 − cum w j`, `D i ≤ D (i + 1) + w (i + 1)` and `−D i ≤ cum w i`
  (`gap_le_one_sub_cum`, `gap_le_gap_add`, `neg_gap_le_cum`, the bounds (25)).

### Step 12. Ironing of a finite weighted sequence (`Partnership/Finite/Ironing.lean`, `Ironing/`)

For finite instances of the problem at equal shares (`Partnership/Finite/Model.lean`), the
library proves the properties of ironing that a finite analysis uses. For positive weights `w`
and a sequence `f` on `N` points, `FinPartnership.iron w f` is the weighted least-squares
projection of `f` on the nondecreasing sequences (`Ironing/Projection.lean`): it exists and is
unique, and it is characterized by a variational inequality against nondecreasing sequences.
From that inequality and summation by parts on `Fin N` (`Ironing/Abel.lean`) the library proves:

- `iron w f` is nondecreasing, and equals `f` when `f` is nondecreasing
  (`FinPartnership.iron_monotone`, `FinPartnership.iron_of_monotone`);
- a sequence `g` that is constant on the level sets of `iron w f` has the same weighted sum
  against `iron w f` as against `f` (`FinPartnership.sum_mul_iron`); on each maximal run of
  equal values, `iron w f` is the weighted mean of `f`;
- the cumulative sums of `w · iron w f` lie below those of `w · f`, with equality at the last
  index and at every index followed by a strictly larger ironed value
  (`FinPartnership.cum_iron_le`, `FinPartnership.cum_iron_eq`);
- `iron w f` is the only nondecreasing sequence with these two properties of the cumulative
  sums (`FinPartnership.iron_eq_iff`, `Ironing/Characterization.lean`);
- adding a constant or multiplying by a nonnegative factor commutes with ironing, and every
  lower or upper bound of `f` is also one of `iron w f` (`FinPartnership.iron_add_const`,
  `iron_smul`, `le_iron`, `iron_le`).

In the classical description the cumulative sums of the ironed sequence form the greatest convex
minorant of the cumulative sums of `f`; that description is a remark only, and no Lean statement
mentions a convex minorant. Nothing in these files depends on the partnership model.

### Step 13. Interval arithmetic the kernel can run (`Analysis/FixedPoint/`)

Numerical bounds with exponentials, logarithms and real powers need more than comparisons of
rational numbers. `Analysis/FixedPoint/` is a small interval arithmetic for this. An interval
`a` is a pair of integers `a.lo`, `a.hi` read at the scale `2^P`: it contains the real number
`r` when `a.lo ≤ r · 2^P ≤ a.hi` (`Ivl.Contains`). Every operation rounds outward, so the
result contains the exact value: rational input, sum, difference, negation, product with all
sign combinations, square and quotient by an interval with positive lower end (`Basic.lean`,
`Mul.lean`). The exponential (`Ivl.exp_sound`) divides the argument by a power of two, sums
the Taylor series in Horner form with a bound on the rest, and squares the result back
(`Exp.lean`, `ExpSeries.lean`). The logarithm of an interval with positive lower end
(`Ivl.log_sound`) writes the argument as a power of two times a number in `[1, 2]`, uses the
series `log((1 + u)/(1 − u)) = 2 Σ u^(2j+1)/(2j+1)` with a geometric bound on its tail, and
gets `log 2` from the same series at `u = 1/3` (`Log.lean`, `LogSeries.lean`). The real power
`r^s = exp(s log r)` (`Ivl.pow_sound`, `Pow.lean`) comes with a test, run by evaluation, that
the exponent stays in the range of the exponential. `Series.lean` encloses truncated power
series whose coefficients are computed one from the next. Every operation is ordinary
integer and natural-number arithmetic with recursion on a natural-number counter, so the
kernel itself evaluates it (`decide +kernel`, without `native_decide`). `Bench.lean` uses
this to enclose `exp 1`, `log 2` and `(11/13)^(1/13)` to 12, 17 and 30 digits at
`P = 48`, `64` and `110`.

### Step 14. The budget surplus of a rule (`Probability/FiniteSupport.lean`, `Partnership/Law/SurplusDefs.lean`, `SurplusMix.lean`, `Surplus.lean`, `GapPrice.lean`, `SurplusSlater.lean`)

For arbitrary laws and every share, this step describes the feasible gains through the
reallocation rule alone, with the incentive and participation constraints imposed at every value
of each law's interval.

- The surplus (`SurplusDefs.lean`). For a rule `y`, the envelope of partner `i` is the integral
  of its interim slope from the bottom of its interval; it is continuous, so its infimum on the
  interval is attained. The least rent of partner `i` is the expected envelope minus that
  infimum: the expected utility when the worst-off type gets utility `0`. It is at least the
  rent with any anchor of the interval, with equality for some anchor. The surplus is the gains
  of `y` minus the two least rents (`LawTwoPartner.surplus`).
- Both directions (`Surplus.lean`). If `y` is measurable, its interim slopes are monotone on the
  intervals and its surplus is nonnegative, then its gains are feasible
  (`LawTwoPartner.gains_mem_feasibleGains_of_surplus_nonneg`): each partner pays the envelope
  payment shifted so that its worst-off type gets utility `0`, and the step from a nonnegative
  expected surplus to ex post budget balance of Step 8 finishes. Conversely, the allocation rule
  of every feasible mechanism is measurable, has monotone interim slopes and a nonnegative
  surplus (`LawTwoPartner.exists_surplus_nonneg_of_mem_feasibleGains`), since participation at
  every type bounds each partner's expected utility below by its least rent and budget balance
  makes the gains the sum of the two expected utilities. Together:
  `LawTwoPartner.mem_feasibleGains_iff`.
- Concavity (`SurplusMix.lean`). Interim slopes are affine in the rule and the least rent is
  convex, so the surplus of a pointwise mixture of two rules is at least the mixture of their
  surpluses (`LawTwoPartner.surplus_mix_ge`).
- A rule with positive surplus (`GapPrice.lean`, `SurplusSlater.lean`). For a share in `(0, 1)`
  and a positive first best, two posted prices with a gap, which are dominant-strategy incentive
  compatible and individually rational at every value and sell with positive probability, give a
  rule with positive surplus (`LawTwoPartner.exists_slater`). Mixing a rule whose surplus is at
  least `-δ` with this rule gives a constant `C ≥ 0` with `gains(y) - C · δ ≤ SB`
  (`LawTwoPartner.exists_const_sub_le_secondBest`).
- Laws with finite support (`FiniteSupport.lean`). A law that gives mass `0` to the complement of
  a finite set is a finite sum of point masses at strictly increasing points of its interval
  with positive weights summing to `1`, and integrals against it are the corresponding finite
  sums.

### Step 15. The scalar problem outside a bounded box (`Partnership/Scalar/`, `Analysis/ChebyshevIntegral.lean`)

The constant at equal shares is reduced on paper to a two-variable inequality `c · D ≤ psi`.
Write `A = x^k`, `B = y^k` for `x, y` in `[0, 1]` and `0 < k < 1`. The numerator is
`psi A B = 1 − A − B + 2AB`; the denominator `Dxy x y k` is the closed form of
`(1 − k) E|V_x + V_y − 1|` for two laws of the family, with one formula when `x + y < 1` (it
contains the incomplete beta integral `Hint x y k` of `t^(−k) (1 − t)^(−k)` over `[x, 1 − y]`)
and another when `1 ≤ x + y` (`Scalar/Defs.lean`).

- The diagonal (`Diagonal.lean`). `Dxy` is symmetric (the substitution `t ↦ 1 − t` in `Hint`);
  on the diagonal `Dxy x x k = 2 (1 − k) FB (1/2) x k` and `psi (x^k) (x^k) = 2 (1 − k) UB (1/2) x k`,
  so `UB (1/2) x k / FB (1/2) x k = psi / Dxy` (`Extremal.UB_div_FB_half_eq`): the ratio of
  Step 9 is the diagonal of the scalar problem.
- Bounds for each formula (`Overlap.lean`, `Reverse.lean`, `Survival.lean`, `Bounds.lean`). The
  integrals behind `Dxy` are computed term by term, and `0 ≤ Dxy ≤ 1 − k` is proved for each
  formula; the bound `(1 − k) Dxy ≤ psi` uses Chebyshev's integral inequality on an interval
  (two monotone functions in opposite directions have a product with mean at most the product of
  the means; `Analysis/ChebyshevIntegral.lean`).
- An atom mass at most one half (`Slope.lean`, `MassHalf.lean`). For fixed `A ≤ 1/2`, the
  difference `psi − Dxy` as a function of `y` has a derivative whose sign changes at most once
  on the overlap range; with the values at the ends of the range this gives `Dxy ≤ psi`.
- The regimes (`Boundary.lean`). `Dxy ≤ psi` when `1 ≤ x + y`, when `A ≤ 1/2` or `B ≤ 1/2`, and
  when `A, B, k ≥ 1/2` (there `psi ≥ 1/2` and `Dxy ≤ 1 − k`); `(1 − k) Dxy ≤ psi` everywhere. A
  case distinction combines them: for every `c ≤ 31/32`, `c · Dxy ≤ psi` at every point outside
  the bounded box `1/2 ≤ A`, `1/2 ≤ B`, `1/32 ≤ k ≤ 1/2`, `x + y < 1`
  (`Extremal.mul_Dxy_le_psi_of_not_box`). The inequality inside the box is Steps 16 to 18.

### Step 16. An evaluator of the scalar inequality on boxes (`Partnership/Scalar/Eval/`)

Inside the bounded box of Step 15 the paper checks `c · DAB ≤ psi` by interval arithmetic on a
cover by small boxes. The library provides the test for one box and proves it sound; Step 17
applies it to covers.

- The test (`Leaf.lean`). A `Box` is three rational intervals for `A`, `B` and `k`.
  `checkLeaf P c kind b` computes, with the integer intervals of Step 13 at scale `2^P`, one of
  three tests: the box lies in `1 ≤ x + y` (with `x = A^(1/k)`, `y = B^(1/k)`) and `c ≤ 1`; an
  enclosure of `DAB` of order zero, valid on both sides of `x + y = 1`; or, on a box inside
  `x + y < 1`, the centred form of first order (the value at the midpoint, minus the bounds of
  the three partial derivatives times the half-widths). The kernel evaluates it with
  `decide +kernel`.
- The pieces (`Formula.lean`, `JSum.lean`, `Real.lean`, `SoundPre.lean`). Each step of the
  evaluator has its own enclosure lemma: the elementary interval formulas; the truncated sums
  for `J` and `JK` with their remainders (the series bounds of Step 9), hence enclosures of
  `Hint` and `HintK`; the mean value inequalities in `A`, `B` and `k` behind the centred form;
  and the enclosures of the roots `x`, `y`, of `DAB`, of its partial derivatives and of the
  curvature `antiS` along antidiagonals.
- Soundness (`Sound.lean`). If `checkLeaf` returns `true`, then `c · DAB A B k ≤ psi A B` at every
  point of the box (`Scalar.checkLeaf_sound`). Two companions: `checkUpper` at a rational point
  gives `psi ≤ c · DAB` there (`Scalar.checkUpper_sound`), and `checkAnti` on a box gives
  `4 ≤ c (1 − k) antiS` and `x + y < 1` on the box (`Scalar.checkAnti_sound`), the hypothesis of
  the reduction to the diagonal.

### Step 17. Covers of the scalar problem (`Partnership/Scalar/Cover/`)

The test of Step 16 is applied to every box of four covers. Write
`K = [1/2, 1]² × [1/32, 1/2]` for the box of `(A, B, k)` and
`C = [163/200, 7/8]² × [3/50, 1/10]`.

- What is proved (`Assemble.lean`). `968582/10^6 · DAB A B k ≤ psi A B` on `K` outside the
  interior of `C` (`Scalar.outer_cover`); `4 ≤ 7/8 (1 − k) antiS A B k` and `x + y < 1` on `C`
  (`Scalar.anti_cover`); `968579669716/10^12 · DAB A A k ≤ psi A A` for `A ∈ [1/2, 1]`,
  `k ∈ [1/32, 1/2]` (`Scalar.diag_cover`); and `psi a a ≤ 968579669717/10^12 · DAB a a k` at
  one rational point of `C` (`Scalar.upper_point`).
- Leaves (`<Region>/Leaves*.lean`, generated). A theorem `checkLeaves P c [...] = true` holds
  up to 8 boxes and is proved by `decide +kernel`: the kernel runs the test on each box.
  There are 11,152 boxes for the outer cover (the half `A ≤ B`; the other half follows from
  the symmetry of `DAB` and `psi`), 3,300 for the diagonal and 64 for the convexity condition.
- Covering (`Basic.lean`, `<Region>/Tree.lean`). A statement on a box follows from the
  statements on its two parts cut at a point of one coordinate; the proof is a comparison of
  two real numbers. The generated trees apply these lemmas from the leaves up to the whole
  region, so no separate check that the boxes cover the region is needed.
- The generator (`scripts/gen_cover.lean`, `scripts/gen_cover.py`) finds the subdivisions by
  running the library's test and bisecting a box when the test fails. It is not trusted: a
  wrong subdivision or a rejected box makes the build fail.

### Step 18. The scalar inequality at `B(1/2)`, its minimum and twelve digits (`Partnership/Scalar/Ratio.lean`, `Scalar/Main.lean`, `Partnership/Extremal/Minimum.lean`, `Extremal/Enclosure.lean`)

`B(1/2)` is the infimum of the bounds `UB (1/2) x k / FB (1/2) x k` of the family over
`0 < x < 1/2`, `0 < k < 1`; on the diagonal this bound is `psi (x^k) (x^k) / Dxy x x k`
(Step 15). Write `A = x^k`, `B = y^k` and call *core* the box `C` of Step 17.

- Two bounds that need no computation (`Ratio.lean`). `7/8 ≤ B(1/2)` (from the seven-eighths
  bound of Step 8 and `rho(1/2) ≤ B(1/2)`) and `B(1/2) ≤ 968582/10^6` (from the parameter point
  of Step 9). These are the conditions under which the covers of Step 17 apply.
- The scalar inequality (`Main.lean`, `Extremal.B_half_mul_Dxy_le_psi`):
  `B(1/2) · Dxy x y k ≤ psi (x^k) (y^k)` for `x, y ∈ [0, 1]`, `0 < k < 1`. Outside the bounded
  box of Step 15 it holds because `B(1/2) ≤ 31/32`; in that box and outside the open core,
  by `Scalar.outer_cover` because `B(1/2) ≤ 968582/10^6`. On the core, the convexity condition
  of `Scalar.anti_cover` and the reduction along antidiagonals of Step 9 (with `7/8 ≤ B(1/2)`)
  show that `psi − B(1/2) · DAB` at `(A, B, k)` is at least its value at the diagonal point
  `((A + B)/2, (A + B)/2, k)`; that point comes from a parameter point of the family, where
  the inequality is the definition of the infimum. The statement is in multiplied form because
  `Dxy` is `0` at `(x, y) = (1, 0)` and `(0, 1)`.
- The infimum is attained (`Minimum.lean`, `Extremal.B_half_isLeast`). In the coordinates
  `(a, k)` with `a = x^k` the bound is `psi a a / DAB a a k`, continuous on the compact
  rectangle `[163/200, 7/8] × [3/50, 1/10]`, so it has a minimum there. Outside that rectangle
  every bound of the family is at least `968582/10^6` (the outer cover and Step 15), and the
  rectangle contains a point with a smaller bound, so the minimum on the rectangle is the least
  bound of the family.
- Twelve digits (`Enclosure.lean`, `Extremal.B_half_enclosure`):
  `968579669716/10^12 ≤ B(1/2) ≤ 968579669717/10^12`. The lower bound holds at every parameter
  point, by `Scalar.diag_cover` inside the bounded box and Step 15 outside it; the upper bound:
  at the parameter point of `Scalar.upper_point` the bound is at most `968579669717/10^12`.

The step from the scalar inequality to `rho(1/2) = B(1/2)` is Steps 25 and 26.
### Step 19. Finite instances and laws with finite support (`Partnership/Sharp/`)

A finite instance at equal shares imposes incentive compatibility and individual rationality at
its types only; the problem for two value laws imposes them at every value of the two intervals.
When the laws are the sums of the point masses of the instance, the second best of the laws is
at least that of the instance, and the two first bests agree.

- From laws to instances (`FiniteBridge.lean`). A pair of laws with finite support is written
  as sums of point masses at strictly increasing values with positive weights summing to `1`
  (Step 14), which is a finite instance (`ValueLaw.exists_instance_of_hasFiniteSupport`).
- Extending a rule (`BridgeWeights.lean`, `BridgeRows.lean`, `BridgeRule.lean`). Take a feasible
  rule and utilities of the instance. A value between two consecutive types gets the mixture of
  the two neighbouring rows whose interim net share is the slope of the utilities between the
  two types; this slope lies between the net shares of the two types by incentive compatibility.
  A value below the lowest type gets the lowest row if its net share is at most `0` and the
  constant rule `1/2` otherwise; a value above the highest type gets the highest row if its net
  share is at least `0` and the constant rule `1/2` otherwise. The extended rule has values in
  `[0, 1]` and agrees with the original rule at the types.
- Slopes and envelopes (`BridgeSlope.lean`, `BridgeEnvelope.lean`). The interim net share of the
  extended rule is a nondecreasing step function of the value; its integral between two types is
  the difference of the utilities, so the envelope interpolates the utilities linearly between
  types and does not go below its values at the types outside them. Hence each least rent of the
  extended rule (Step 14) is at most the expected utility of that partner in the instance.
- Conclusion (`FiniteBridge.lean`). The laws give probability `0` to values that are not types,
  so gains and first best are the finite sums of the instance; the budget of the instance then
  gives a nonnegative surplus, and Step 14 makes the gains feasible for the laws
  (`FinPartnership.Instance.secondBest_le_of_law`).

### Step 20. From laws with finite support to all laws (`Partnership/Sharp/`)

For a share `r` in `(0, 1)` and `c ≥ 0`, if `c · FB_r ≤ SB_r` holds for every pair of value laws
with finite support, it holds for every pair of value laws
(`LawTwoPartner.mul_firstBest_le_secondBest_of_forall_finiteSupport_of_mem_Ioo`); at equal shares
the statement is made for `c` in `[0, 1]`
(`LawTwoPartner.mul_firstBest_le_secondBest_of_forall_finiteSupport`). A value law is a
probability law on `ℝ` that gives mass one to a bounded interval, which is part of the data.

- Rounding down to a grid (`Cells.lean`). For `N` a natural number, each value is rounded down to
  the grid `lo + ℤ / (N + 1)` of its law's interval (`gridFloor`); the image of the law is a law on
  the same interval with finite support (`ValueLaw.coarsen`, `ValueLaw.hasFiniteSupport_coarsen`).
- A rule for the coarsened laws as a rule for the laws (`CoarseRule.lean`). A rule `y` for the
  coarsened laws, composed with the rounding, is a rule for the laws (`coarseRule`); it is
  measurable and its interim slopes are monotone when those of `y` are. Its gains differ from the
  gains of `y` for the coarsened laws by at most the width `1 / (N + 1)`, and the first best of
  the laws is at most the first best of the coarsened laws plus the width
  (`firstBest_le_firstBest_coarsen_add`).
- Envelopes and least rents (`MonotoneShift.lean`, `CoarseRent.lean`). For a monotone function
  `Q` on `[a, b]` and a map `m` that lowers its argument by at most `δ`, the integral of
  `Q - Q ∘ m` is at most `δ · (Q b - Q a)` (`integral_sub_comp_le_of_monotoneOn`). With interim
  slopes between `-1` and `1`, this keeps the envelope of the composed rule within one width of
  the envelope for the coarsened laws, so each least rent rises by at most three widths
  (`minRent_coarseRule_le`) and the surplus falls by at most seven widths
  (`surplus_coarseRule_ge`).
- The limit (`Coarsening.lean`). With the constant `C` of Step 14, the second best of the
  coarsened laws is at most `SB_r + (1 + 7C) / (N + 1)` (`exists_secondBest_coarsen_le`). Applying
  the hypothesis to the coarsened laws gives `c · FB_r ≤ SB_r + K / (N + 1)` for every `N` with a
  fixed `K`, and letting `N` grow gives the inequality.

### Step 21. The reduction to finite instances (`Partnership/Sharp/Reduction.lean`)

At equal shares, let `c` be in `[0, 1]` with `c · I.fb ≤ I.secondBest` for every finite instance
`I`. Then `c ≤ rho(1/2)` (`LawTwoPartner.le_rho_half_of_forall_instance`). The proof has three
steps.

- A pair of laws with finite support is the pair of laws of the two sides of a finite instance
  with the same first best and a second best at most that of the laws (Step 19), so the bound
  holds for every pair of laws with finite support
  (`mul_firstBest_le_secondBest_of_forall_instance_of_hasFiniteSupport`).
- Step 20 carries it to every pair of value laws.
- A bound `c · FB ≤ SB` for every pair of laws is a lower bound for `rho(1/2)` (`le_rho`).

For an instance with `I.fb = 0` the hypothesis reads `0 ≤ I.secondBest`, which always holds;
pairs of laws with first best `0` do not enter `rho`. The ratio form, for every real `c`, is
`le_rho_half_of_forall_instance_ratio`; equivalently, above `rho(1/2)` there is a finite instance
with positive first best and a smaller ratio (`exists_instance_ratio_lt_of_rho_half_lt`).
### Step 22. Threshold laws and mixtures of power laws (`Partnership/Finite/Contraction.lean`, `Contraction/`)

This step is part of the proof of the sharp constant at equal shares (Step 26).
Take one partner of a finite instance with multiplier `k ∈ (0, 1)`, probabilities
`w`, anchor weights `M` and gaps `D` as in Step 11, and let the virtual values of `v` be the
indicator of the types above `j`. For `0 ≤ x ≤ 1` let `V_x` have the power law
`Extremal.powerMeasure x k` and write `Φ(x, τ) = E|V_x − τ|` (`Extremal.potential x k τ`). The
library proves: if `D j > 0`, there is a probability measure `ρ` on `[0, 1]` with
`∫ x^k dρ = 1 − cum w j` such that `∑ i, w i |v i − τ| ≤ ∫ Φ(x, τ) dρ(x)` for every `τ`
(`FinPartnership.exists_measure_of_gap_pos`); if `D j < 0`, the same holds for `1 − v` with
`∫ x^k dρ = cum w j` (`FinPartnership.exists_measure_of_gap_neg`). The measure used in the proof
has finitely many atoms: `0`, `1` and one atom for each type of the stretch of the threshold.
The numbering of the steps follows `blueprint/sharp-threshold-contraction.md`.

- The block inequality (`Block.lean`). On `[x, y)` the law of `V_x` has mass
  `1 − (x/y)^k` and first moment `k/(1 − k) (x^k y^(1−k) − x)`, and conditioned on `V_x ≥ y` it
  is the law of `V_y`. From the closed forms of `Φ` and the inequality of weighted means
  `u^k v^(1−k) ≤ k u + (1 − k) v`, a case distinction on the position of `τ` gives
  `|moment − τ · mass| + (x/y)^k Φ(y, τ) ≤ Φ(x, τ)`
  (`Extremal.abs_powerBlockMoment_sub_add_le_potential`).
- The atoms of a stretch (`Atoms.lean`). On a stretch of types with positive probabilities `p`
  and positive gaps `Δ`, the values `v_h` are products of the factors `k Δ_l / (p_l + k Δ_l)`.
  With the products `ϑ_h` of the factors `Δ_l / (p_l + Δ_l)`, each type gets an atom
  `x_h = (v_h / ϑ_h)^(1/(1−k))` and a weight `π_h = v_h / x_h`; the library proves
  `v_h ≤ ϑ_h`, `x_h ≤ x_(h+1) ≤ 1`, `π_h x_h^k = ϑ_h` and `π_h ≤ 1`.
- One block (`Flow.lean`). The products satisfy flow identities from one type to the next,
  and multiplying the block inequality for `x_h ≤ x_(h+1)` by `(Δ_h + p_h) π_h` gives a bound of
  `p_h |v_h − τ|` by a difference of consecutive weighted potentials plus a nonnegative rest
  times `|τ|` (`block_bound`, `scaled_block_bound`).
- The mixing measure (`Atomic.lean`, `Stretch.lean`, `Positive.lean`, `Negative.lean`).
  Summing the bounds of the blocks along the stretch telescopes. The masses of the atoms are
  nonnegative and, with the masses put at `0` and `1`, sum to one, and the mean of `x^k` is the
  stated probability (`exists_measure_of_stretch`). The index bookkeeping (`Index.lean`)
  transfers this to the explicit formulas for `v` of Step 11 (`threshold_of_gap_pos`,
  `threshold_of_gap_neg`); for a negative gap the stretch is read downwards.

### Step 23. The inequality for a regular dual point (`Partnership/Finite/Regular.lean`, `Regular/`)

This step is part of the proof of the sharp constant at equal shares (Step 26).
Take a finite instance with probabilities `p`, `q`, values `a`, `b`, a multiplier
`k ∈ (0, 1)`, anchor weights `M₀`, `M₁` at which the virtual values `α`, `β` of both partners
are nondecreasing, and a constant `c ∈ [0, 1]` with `c · Dxy x y k ≤ ψ(x^k, y^k)` on the unit
square. The library proves
`c (1 − k) ∑ p_i q_j |a_i − b_j| ≤ ∑ p_i q_j |α_i − β_j|`
(`FinPartnership.Instance.regular_bound`). The numbering of the steps follows
`blueprint/sharp-regular-bound.md`.

- Level indicators (`Levels.lean`, `LevelIntegral.lean`). For a level `t` the indicator
  `1{t < α}` of a nondecreasing sequence is the constant `1` or the indicator of the types above
  some type. Integrated over the whole line, the differences of two level indicators give
  `α_i − β_j` and their distances give `|α_i − β_j|`; with the inverse kernels `K₀`, `K₁` of
  Step 11 (row sums one, `a = K₀ α`, `b = K₁ β`) this gives
  `|a_i − b_j| ≤ ∫ |(K₀ 1{t < α})_i − (K₁ 1{t < β})_j| dt`.
- Domination (`Dominated.lean`). The image `v` of a level indicator, or `1 − v`, is dominated
  potential by potential by a mixture of power laws whose mean of `x^k` is the probability of
  the level set (respectively of its complement): by Step 22 for a threshold with nonzero gap,
  and by the two-point mixture of the point masses at `0` and `1` for a zero gap or the
  constant `1`.
- Mixtures (`Mixture.lean`, `Mixing.lean`). The potential `Φ(x, τ)` is continuous and bounded on
  the unit square, so it can be integrated against the mixing measures, with one exchange of
  integrals.
- Pairs (`Pair.lean`). For two dominated laws the scalar inequality passes to the mixtures
  because its right side is affine in each mass: with the constant one for the same
  orientation (the bound for two power laws of the same orientation, `Scalar/Pair`) and with `c` for opposite orientations. In
  all four cases `c (1 − k)` times the expected distance of the two images is at most the
  expected distance of the two level indicators.
- The target (`Regular.lean`). The inequality at each level, integrated over the level, with the
  first point.

### Step 24. The inequality for an arbitrary dual point (`Partnership/Finite/Vertex.lean`, `Vertex/`)

This step is part of the proof of the sharp constant at equal shares (Step 26).
It drops the monotonicity of Step 23: for every dual point, with `ᾱ`, `β̄` the
ironings of the virtual values (Step 12), the library proves
`c (1 − k) ∑ p_i q_j |a_i − b_j| ≤ ∑ p_i q_j |ᾱ_i − β̄_j|`
(`FinPartnership.Instance.ironed_bound`). The numbering of the steps follows
`blueprint/sharp-ironed-bound.md`.

- The set (`Polytope.lean`, `RunEnds.lean`). For a nondecreasing `θ`, the nondecreasing vectors
  `x` whose cumulative sums of `w` times the virtual values of `x` are at least those of `w θ`,
  with equal totals, form a convex compact set; it contains the values `a` for `θ = ᾱ`, because
  the cumulative sums of the ironing lie below those of the virtual values. The inequalities at
  the ends of the runs of equal values of `x` imply all the others.
- Extreme points (`Extreme.lean`). At an extreme point every inequality at a run end is an
  equality: otherwise a small perturbation of two consecutive runs in opposite directions stays
  in the set on both sides.
- Merging (`Merge.lean`, `MergeVirtual.lean`, `Runs.lean`, `Tight.lean`). Merging the types of
  each run (probabilities and anchor weights summed over the run) gives an instance whose virtual
  values are the averages of `θ` over the runs, which are nondecreasing. Step 23 applies to it,
  and the triangle inequality on each pair of runs bounds its right side by
  `∑ p_i q_j |θ₀_i − θ₁_j|`.
- The target (`Vertex.lean`). The expected distance is convex and continuous in each vector,
  and a compact convex set is the closed convex hull of its extreme points (Krein-Milman), so the
  inequality for extreme points extends to the whole set, in particular to `a` and `b`.

### Step 25. Finite instances: from the scalar inequality to the second best (`Partnership/Finite/Main.lean`)

Let `c` be in `[0, 1]` with `c · Dxy x y k ≤ psi (x^k) (y^k)` for all `0 < k < 1` and all `x`,
`y` in `[0, 1]` (the scalar inequality of Step 18, there with `c = B(1/2)`). Then every finite
instance `I` at equal shares has `c · I.fb ≤ I.secondBest`
(`FinPartnership.Instance.mul_fb_le_secondBest`). The constant is a hypothesis here; no number
enters this step.

- The duality step (Step 10) leaves one thing to do: for every budget multiplier `κ ≥ 0` and
  all anchor weights `M₀`, `M₁`, find a rule with nondecreasing interim net shares whose
  Lagrangian is at least `c · I.fb`.
- The rule (`Instance.ironedRule`). Put `k = κ / (1 + κ)` and let `ᾱ`, `β̄` be the ironings
  (Step 12) of the virtual values of the two partners at the multiplier `k` (Step 11). Partner
  `0` gets the asset when `ᾱ_i > β̄_j`, partner `1` when `ᾱ_i < β̄_j`, and each keeps one half
  when they are equal. Since `ᾱ` and `β̄` are nondecreasing, the rule has values in `[0, 1]` and
  nondecreasing interim net shares (`Instance.ironedRule_mem_monotoneRules`).
- Its Lagrangian (`Instance.lagrangian_ironedRule`) is `(1 + κ) / 2 · ∑ p_i q_j |ᾱ_i − β̄_j|`.
  By Step 11 the Lagrangian of a rule `y` is `1 + κ` times the expectation of
  `(y − 1/2)(α − β)`; the rule is constant on the level sets of `ᾱ` and of `β̄`, so `α`, `β`
  may be replaced by their ironings (Step 12); and `(y − 1/2)(ᾱ − β̄) = |ᾱ − β̄| / 2` for this
  rule.
- For `κ > 0`, Step 24 bounds `∑ p_i q_j |ᾱ_i − β̄_j|` from below by `c (1 − k)` times
  `∑ p_i q_j |a_i − b_j| = 2 · I.fb`, and `(1 + κ)(1 − k) = 1`. For `κ = 0` the virtual values
  are the values, the Lagrangian is `I.fb`, and `c ≤ 1`.

### Step 26. The value at equal shares (`Partnership/Sharp/Main.lean`)

`rho(1/2) = B(1/2)` (`LawTwoPartner.rho_half_eq`) and
`968579669716/10^12 ≤ rho(1/2) ≤ 968579669717/10^12` (`LawTwoPartner.rho_half_enclosure`).
Here `rho(1/2)` is the worst-case ratio of Step 7: the infimum of `SB / FB` at equal shares over
all pairs of value laws with positive first best, a value law being a probability law that gives
mass one to a bounded interval, with the incentive and participation constraints at every value
of the two intervals and ex post budget balance. `B(1/2)` is the infimum of the bounds of the
family of Step 9 over all parameters `0 < x < 1/2`, `0 < k < 1`.

- `rho(1/2) ≤ B(1/2)` is Step 9.
- `B(1/2)` satisfies the scalar inequality (Step 18) and lies in `[0, 1]`, so by Step 25
  `B(1/2) · I.fb ≤ I.secondBest` for every finite instance
  (`FinPartnership.Instance.B_half_mul_fb_le_secondBest`).
- Step 21 carries the bound to every pair of value laws: `B(1/2) · FB ≤ SB`
  (`LawTwoPartner.B_half_mul_firstBest_le_secondBest`), hence `B(1/2) ≤ rho(1/2)`.
- The twelve digits are those of `B(1/2)` (Step 18).

The infimum is attained: the pair of laws of the family at parameters where the least bound is
attained (Step 18) has ratio exactly `rho(1/2)`
(`LawTwoPartner.exists_family_ratio_eq_rho_half`). `B(1/2)` is also the infimum of the ratios of
the finite instances, where the constraints hold at the types only and the budget is ex ante
(`FinPartnership.Instance.B_half_le_secondBest_div_fb`,
`LawTwoPartner.exists_instance_ratio_lt_of_B_half_lt`).

What this does and does not say about the paper's Theorem 4.12. The feasible set of the model
with the constraints on the supports only contains the feasible set here, so the lower bound
holds in that model as well, for laws on bounded intervals. Laws with unbounded support are not
value laws of the library. The strict inequality `rho(1/2) < 968579669717/10^12` and the
uniqueness of the minimizing instance are not formalized. The paper's `B(1/2)` is the infimum
over the admissible parameters only, so the `B(1/2)` of the library is at most the paper's; the
two agree because the minimizing parameters are admissible (paper, proof of Theorem 4.12), which
is not formalized, and the enclosure of `rho(1/2)` does not depend on it. The interval
computations behind Step 18 are evaluated by Lean's kernel (`decide +kernel`, no
`native_decide`); the Python programs of the paper are not used.

## 11. What "machine-checked" means here

- Every definition and every step above, except the steps marked as informal or as not
  proved, is written in Lean 4 and checked by Lean's kernel. `lake build` re-checks all of
  it.
- The library contains no `sorry` (Lean's placeholder for a missing proof) and declares
  no axioms. `AxiomAudit.lean` prints the axioms each of the 213 headline theorems depends
  on; they are the three standard ones (`propext`, `Classical.choice`, `Quot.sound`).
  `AxiomAuditAll.lean` checks the same for every declaration of the library, 11049 in all.
  `scripts/check.sh` runs the build, the scan and both audits.
- The examples show the hypotheses can be met, so the theorems are not empty: the
  uniform two-partner example is dissolvable with equal shares and not with a single
  owner, and in the uniform bilateral trade example both virtual types are monotone, the
  intervals overlap, and the double auction attains the second best. For public goods,
  never providing the good meets the hypotheses for every cost, and always providing it
  while charging every agent the lowest value shows that the condition on the cost cannot
  be dropped. For affiliated signals, the density `1 + xy` with private values meets every
  hypothesis at once, strict affiliation included, and the three-bidder density `2y` shows
  that the positivity condition admits more than two bidders. The tightness theorem of
  section 9 is an existence statement, and its proof builds the pair of distributions
  explicitly. The reduction of section 9 takes the certificate property
  `Discrete.HasCertificate` as a hypothesis, and that hypothesis is met: it is a theorem
  (`Discrete.hasCertificate`). The lower bound of section 9 assumes only that the seller's
  virtual cost is nondecreasing, which the uniform seller of section 5 satisfies
  (`Uniform.monotoneOn_virtualCost`).

What the kernel cannot check is whether the Lean statements say what the sources say.
That comparison is a reading task. Differences from the sources are recorded in
`FINDINGS.md` and in the module docstrings (`KrishnaPerry.lean`, `Partnership/Main.lean`,
`BilateralTrade/SecondBest.lean`, `Existence.lean`, `Examples/UniformDoubleAuction.lean`,
`PublicGood/Basic.lean`, `PublicGood/Bound.lean`, `PublicGood/Limit.lean`,
`PublicGood/MailathPostlewaite.lean`, `PublicGood/Subsidy.lean`,
`PublicGood/EfficientHeterogeneous.lean`, `PublicGood/Settlement/Basic.lean`,
`Settlement/Bound.lean`, `Settlement/Efficiency.lean`, `Settlement/WelfareLimit.lean`,
`SymmetricAuction/Basic.lean`, `SymmetricAuction/SecondPrice.lean`,
`SymmetricAuction/RevenueRanking.lean`, `Mechanism/Ties.lean`,
`Examples/TiedAuctionPayments.lean`, `Partnership/General.lean`,
`HalfEfficiency/Benchmarks.lean`, `HalfEfficiency/TightPair.lean`,
`HalfEfficiency/Tightness.lean`, `HalfEfficiency/Discrete/Model.lean`,
`HalfEfficiency/LowerBound.lean`, `HalfEfficiency/LowerBoundRegular.lean`); the main ones are:

- type distributions need no density (Krishna–Perry part), and alternatives need not be
  finite;
- incentive compatibility and individual rationality are imposed at every type of the
  interval;
- the agent-by-agent form of Proposition 5.5 carries the tie condition described above,
  which cannot simply be dropped once type laws have atoms or there are several
  alternatives (section 8);
- the model has one-dimensional types and values that are straight lines in the type,
  which covers single-object allocation, public projects, bilateral trade and
  partnerships, but not the multi-dimensional types of the original Krishna–Perry paper;
- the partnership theorem assumes at least two partners and a continuous positive
  density, and writes the paper's `dG(u)` as `g(u) du`; a second form allows any law of the
  valuations and any number of partners, with the condition in distribution functions
  (section 8);
- in bilateral trade, optimality needs no regularity, existence of the weight needs only
  the seller's regularity and `a₂ ≤ b₁`, the double auction is compared with `p^(1/3)` on
  the type box only, and uniqueness of the optimum is not claimed (end of section 5);
- for public goods, the budget constraint is ex ante and an inequality, the bound holds at
  every number of agents with order `1/n`, individual rationality is used only at the
  lowest types, the per-capita bound assumes `n ≥ 1`, and Mailath and Postlewaite's
  Theorem 2 and the first part of their Corollary are covered for continuous densities,
  and the first part of Theorem 2 also for densities that are not continuous and for laws
  with atoms, while the rest of Theorem 2 and of the Corollary for such densities and the
  second part of the Corollary are not;
  Rob's Theorems 2 and 3 are covered when the profit per resident lies between the mean and
  the highest damage, for mechanisms with nonnegative expected profit, while the range at
  or below the mean damage and his Theorem 4 are not (end of section 6);
- for auctions with affiliated signals, the statements are in the reduced form of one
  bidder's own signal and the highest rival signal and give one bidder's best reply, which is
  the whole game for two bidders with a symmetric density; the reduction from `n` bidders is
  not formalized, uniqueness of the equilibria is not claimed, the second-price equilibrium
  does not use affiliation, and revenue is the ex ante payment of one bidder (end of
  section 7);
- for the tightness of one half and the lower bound, both distributions have continuous
  positive densities while the paper allows atoms, and the proofs are not the paper's; the
  paper's lower bound is proved only for sellers with a nondecreasing virtual cost and for
  buyers with a nondecreasing virtual value, and not for all pairs (end of section 9).

## Sources

- V. Krishna, *Auction Theory*, 2nd edition, Academic Press, 2010, Section 5.3 and
  Chapter 6.
- V. Krishna and M. Perry, *Efficient mechanism design*, working paper, 1998.
- S. R. Williams, *A characterization of efficient, Bayesian incentive compatible
  mechanisms*, Economic Theory 14 (1999).
- P. Cramton, R. Gibbons and P. Klemperer, *Dissolving a partnership efficiently*,
  Econometrica 55 (1987).
- R. B. Myerson and M. A. Satterthwaite, *Efficient mechanisms for bilateral trading*,
  Journal of Economic Theory 29 (1983).
- K. Chatterjee and W. Samuelson, *Bargaining under incomplete information*, Operations
  Research 31 (1983).
- G. J. Mailath and A. Postlewaite, *Asymmetric information bargaining problems with many
  agents*, Review of Economic Studies 57 (1990), 351-367.
- R. Rob, *Pollution claim settlements under private information*, Journal of Economic
  Theory 47 (1989), 307-333.
- P. R. Milgrom and R. J. Weber, *A theory of auctions and competitive bidding*,
  Econometrica 50 (1982).
- Liu, Qin, Ren and Wang, *Second-Best Bilateral Trade is 1/2 Efficient*, arXiv:2606.03849
  (2026).

Section 6 cites Mailath and Postlewaite (pp. 351-367: Theorem 2, p. 357; the Corollary,
p. 358) and Rob (pp. 307-333: the model of Sections 2 and 3; Theorems 2 and 3, pp. 322-324)
by page, from the original articles. Section 7 follows the reduced form of Krishna's
Chapter 6; the proposition numbers of that chapter have not been checked against the book and
are not cited.
Section 9 follows the statements of Liu, Qin,
Ren and Wang but not their proofs; their lower bound is proved, by a different route, for
sellers with a nondecreasing virtual cost only.
