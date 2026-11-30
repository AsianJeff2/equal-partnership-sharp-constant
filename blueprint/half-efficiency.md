# Blueprint: is second-best bilateral trade half efficient?

Source: Liu, Qin, Ren and Wang, *Second-Best Bilateral Trade is 1/2 Efficient*,
arXiv:2606.03849 (2026).  The paper states that for every pair of independent seller and buyer
distributions the second-best gains from trade `SB` are at least half of the first-best gains
`FB`, and that the constant `1/2` cannot be improved.

**Status, stated plainly.**

- **Proved** (Sections 1 to 6; every item there has a Lean proof with no `sorry`): the two
  benchmarks and their basic properties, the same second best under weak
  budget balance, attainment under regularity, the layer-cake formula for the first best, a
  weak-duality upper bound on `SB` with no regularity, and **tightness**: for every `ε > 0` a
  pair with `SB ≤ (1/2 + ε) FB`, for budget balanced and for weakly budget balanced mechanisms.
  Tightness is proved for the library's class of distributions with continuous positive
  densities, which does not contain the paper's extremal family (it has atoms).  The proof
  follows a different, shorter route than the paper's: the duality bound at a single
  multiplier, applied to a smoothed family of densities.  The paper's closed forms for its
  extremal family are not formalized.
- **Proved: the lower bound `SB ≥ FB / 2` for sellers with a nondecreasing virtual cost
  (Section 7).**  Every item of Section 7 has a Lean proof with no `sorry`, in 30 files imported
  by `Auctions.lean`.  The headline 7.7.29, `BT.half_firstBest_le_secondBest_of_monotoneOn`,
  gives `firstBest / 2 ≤ secondBest` for every seller whose virtual cost
  `s + F_S(s) / f_S(s)` is nondecreasing and every buyer, both with densities (Section 0).  It
  combines two headlines: the reduction 7.5.3, `BT.half_firstBest_le_secondBest_of_hasCertificate`,
  which takes the *certificate property* `BT.Discrete.HasCertificate` (7.1.2) as a hypothesis,
  and 7.7.28, `BT.Discrete.hasCertificate`, which proves it.  The certificate is what the
  paper's analysis of its greedy algorithm is meant to deliver; that analysis is not verified
  here, and 7.7 proves the certificate by a different, elementary route.
- **The lower bound for all pairs.**  The paper states `SB ≥ FB / 2` for every pair of
  independent distributions.  For every pair with continuous positive densities, with no
  regularity of the seller, it is `BT.half_firstBest_le_secondBest`; the certificate for seller
  masses that are not weakly regular, and its proof, are in `general-certificate.md`.  Not
  covered: distributions without densities (Section 8).

Status labels used below: **proved** (a Lean proof with no `sorry` is in the file), **open**
(not proved: not clear how to formalize, or truth not established).

Notation. Lean names are relative to the namespace `Auctions`; `BT.` stands for
`BilateralTrade.`, `VD.` for `ValueDistribution.`, `TP.` for `BilateralTrade.TightParams.`.
MS refers to [bilateral-trade.md](bilateral-trade.md).  "Deps" lists the earlier items a proof
uses.  Items marked (headline) are in `AxiomAudit.lean`.

## 0. Setting

- **Types and mechanisms** are those of MS, unchanged: `S B : ValueDistribution` (continuous
  positive density on an interval), `BT.env S B`, trade rules `p : (Fin 2 → ℝ) → unitInterval`
  (randomized trade is allowed), `Mechanism (BT.env S B)` with `IsBIC`, `IsIR` (at every type of
  the interval) and `IsBudgetBalanced` (ex post; weak budget balance gives the same second
  best, item 1.8), `BT.gains`, `BT.virtualGain`, `BT.virtualSurplus`.
- **Benchmarks.**  `BT.firstBest S B = E[max (θ 1 - θ 0) 0]`.  `BT.feasibleGains S B` is the set
  of `BT.gains S B M.alloc` over incentive compatible, individually rational, budget balanced
  mechanisms `M`; `BT.secondBest S B` is its supremum.  The supremum is over a nonempty set
  bounded above (1.4), so it is a genuine supremum and not a junk value.
- **Relation to the paper's class.**  The paper allows every Borel probability measure on
  `[0, 1]` for each side, with incentive and participation constraints at every type of `[0, 1]`
  and its second best defined by the Myerson–Satterthwaite program (interim monotonicity and a
  nonnegative generalized virtual surplus).  A `ValueDistribution` has a continuous positive
  density on its own interval, hence no atoms.  After an affine change of scale a pair of
  `ValueDistribution`s is a pair of the paper's class, and by MS Theorem 1
  (`BT.implementable_iff`, item 1.5) the library's second best is the value of the same program;
  types outside a support cost nothing, since a rule can refuse trade there.  So the library's
  class is a strict subclass.  Consequences: a lower bound for the paper's class implies the
  same bound here; tightness inside the library's class implies tightness in the paper's class,
  because the infimum is taken over fewer pairs.  The pairs of 6.5 already lie on `[0, 1]`.
- **Multipliers.**  The library's multiplier `α ∈ [0, 1]` weights `(1 - α) gains + α
  virtualSurplus` (`BT.integral_virtualGain_mul`).  The paper's Lagrangian is `GFT + λ Λ` with
  `λ ≥ 0`; the two are related by `α = λ / (1 + λ)`.

## 1. Benchmarks (`HalfEfficiency/Benchmarks.lean`)

1.1 **The positive part of the gains is integrable.**  Deps: MS.  Lean: `BT.integrable_max_sub`.

1.2 **`0 ≤ FB`, and no trade rule beats the first best:** `gains S B p ≤ firstBest S B` for every
    `p` (no measurability needed: a non-integrable integrand has integral `0`).  Deps: 1.1.
    Lean: `BT.firstBest_nonneg`, `BT.gains_le_firstBest`.

1.3 **The first best is attained by the efficient rule:** `firstBest S B = gains S B
    (tradeRule S B 0)`.  Deps: none.  Lean: `BT.firstBest_eq_gains_tradeRule_zero`.

1.4 **`0 ≤ SB ≤ FB`, and the supremum property.**  Never trading is feasible; the feasible gains
    are bounded by `FB`.  Deps: 1.2, MS (sufficiency in Theorem 1).  Lean:
    `BT.zero_mem_feasibleGains`, `BT.feasibleGains_nonempty`, `BT.bddAbove_feasibleGains`,
    `BT.secondBest_nonneg`, `BT.secondBest_le_firstBest` (headline), `BT.gains_le_secondBest`,
    `BT.secondBest_le_of_forall`, `BT.exists_secondBest_sub_lt`.

1.5 **The second-best program.**  The feasible gains are exactly the gains of measurable trade
    rules with monotone interim probabilities of trade and nonnegative virtual surplus.  Deps:
    MS Theorem 1.  Lean: `BT.feasibleGains_eq`, `BT.gains_le_secondBest_of_virtualSurplus_nonneg`.

1.6 **Upper bound and attainment.**  If `tradeRule S B α` has zero virtual surplus for some
    `α ∈ [0, 1]` then `SB ≤ gains (tradeRule S B α)`, with no regularity; under regularity of
    both sides and `B.lo ≤ S.hi` the second best is attained by such a rule.  Deps: 1.4, MS
    Theorem 2.  Lean: `BT.secondBest_le_gains_tradeRule`,
    `BT.exists_secondBest_eq_gains_tradeRule` (headline; its conclusion includes
    `virtualSurplus S B (tradeRule S B α) = 0` and a mechanism with this trade rule).  The case
    `S.hi < B.lo`, where a posted price gives `SB = FB`, is not stated (the hypothesis
    `B.lo ≤ S.hi` comes from `BT.exists_secondBest`).

1.7 **No gains without overlap of the ranges:** `B.hi ≤ S.lo → firstBest S B = 0`.  Deps: none.
    Lean: `BT.firstBest_eq_zero_of_le`.

1.8 **Weak budget balance gives the same second best.**  `Mechanism.IsWeaklyBudgetBalanced`: at
    every profile of the type box the payments sum to a nonnegative amount (the buyer pays at
    least what the seller receives).  By the virtual surplus identity, an incentive compatible,
    individually rational mechanism whose expected payments sum to a nonnegative amount has
    nonnegative virtual surplus, so by MS Theorem 1 its trade rule is also implemented with ex
    post budget balance.  Hence the gains attainable under weak budget balance are exactly
    `BT.feasibleGains`, and every upper bound on `SB` is a bound for weakly budget balanced
    mechanisms.  Deps: MS (identity, Theorem 1).  Lean (`Mechanism/WeakBudgetBalance.lean`,
    `BilateralTrade/WeakBudgetBalance.lean`, `HalfEfficiency/Benchmarks.lean`):
    `Mechanism.IsBudgetBalanced.isWeaklyBudgetBalanced`,
    `Mechanism.IsWeaklyBudgetBalanced.sum_expectedPayment_nonneg`,
    `BT.virtualSurplus_nonneg_of_sum_expectedPayment_nonneg`,
    `BT.virtualSurplus_nonneg_of_isWeaklyBudgetBalanced`,
    `BT.exists_isBudgetBalanced_of_isWeaklyBudgetBalanced`, `BT.implementable_iff_of_weak`,
    `BT.weakFeasibleGains_eq`, `BT.secondBest_eq_sSup_weakFeasibleGains`,
    `BT.gains_le_secondBest_of_isWeaklyBudgetBalanced`.

## 2. The first best as an integral (`Probability/CdfTail.lean`, `HalfEfficiency/FirstBest.lean`)

2.1 **The distribution function off the interval** is `0` below `lo` and `1` above `hi`; it is
    positive above `lo` and below one below `hi`, at every real number; it is measurable and
    interval integrable.  Deps: none.  Lean: `VD.cdf_of_le_lo`, `VD.cdf_of_hi_le`,
    `VD.cdf_pos_of_lo_lt`, `VD.cdf_lt_one_of_lt_hi`, `VD.measurable_cdf`, `VD.ae_le_hi`,
    `VD.intervalIntegrable_cdf`.

2.2 **Expected excess over a threshold.**  For `hi ≤ H` (and any `s`):
    `E[max (v - s) 0] = ∫_s^H (1 - F)`.  Deps: 2.1, the layer-cake lemma of the library
    (`integral_max_eq_sub_intervalIntegral_measureReal`).  Lean:
    `VD.intervalIntegral_one_sub_cdf_of_hi_le`, `VD.integral_max_sub_law_of_hi_le`,
    `VD.integral_max_sub_law_of_le`, `VD.integral_max_sub_law`.

2.3 **Iterated expectation:** `FB = E_s[E_b[max (b - s) 0]]`.  Deps: 1.1, interim expectations
    (`integral_interim`).  Lean: `BT.firstBest_eq_integral_integral`.

2.4 **Layer-cake formula:** `FB = ∫_{S.lo}^{B.hi} F_S (1 - F_B)`, with no assumption on the
    position of the two intervals.  Deps: 2.2, 2.3, MS 1.5 (expectation of a primitive).  Lean:
    `BT.intervalIntegrable_cdf_mul`, `BT.firstBest_eq_integral_cdf_max`,
    `BT.firstBest_eq_integral_cdf`.

2.5 **Restriction to a subinterval** is a lower bound: for `S.lo ≤ c ≤ d ≤ B.hi`,
    `∫_c^d F_S (1 - F_B) ≤ FB`.  Deps: 2.4.  Lean: `BT.integral_cdf_mul_le_firstBest`.

2.6 **Gains from trade exist iff the ranges overlap:** `0 < FB ↔ S.lo < B.hi`.  Deps: 1.7, 2.1,
    2.4.  Lean: `BT.firstBest_pos_iff` (headline).

2.7 **Probability of a rectangle:** `P(θ 0 ≤ x, y < θ 1) = F_S(x) (1 - F_B(y))`.  Deps: none.
    Lean: `BT.prior_real_setOf_le_and_lt`.

## 3. Weak duality (`HalfEfficiency/DualBound.lean`)

3.1 **One mechanism.**  For `α ∈ [0, 1]` and a feasible mechanism,
    `(1 - α) gains ≤ (1 - α) gains + α virtualSurplus = E[virtualGain α · p] ≤
    E[max (virtualGain α) 0]`.  Deps: MS (the virtual surplus of a feasible mechanism is
    nonnegative).  Lean: `BT.integrable_max_virtualGain`,
    `BT.one_sub_mul_gains_le_integral_max_of_virtualSurplus_nonneg` (any measurable trade rule
    with nonnegative virtual surplus), `BT.one_sub_mul_gains_le_integral_max` (budget balance),
    `BT.one_sub_mul_gains_le_integral_max_of_isWeaklyBudgetBalanced` (weak budget balance).

3.2 **The second best:** `(1 - α) SB ≤ E[max (virtualGain α) 0]` for every `α ∈ [0, 1]`, with no
    regularity and for every pair.  Deps: 1.4, 3.1.  Lean: `BT.one_sub_mul_secondBest_le`
    (headline).

3.3 **Bounding the dual value by a probability.**  If on the type box the virtual gain at `α` is
    at most `1` and is nonpositive outside a measurable set `R`, then
    `E[max (virtualGain α) 0] ≤ P(R)`.  Deps: 3.1.  Lean:
    `BT.integral_max_virtualGain_le_prior_real`.

## 4. Reflection and a calculus lemma (`Probability/Reflect.lean`, `Analysis/PositivePartSq.lean`)

4.1 **Reflection.**  `VD.reflect F c` is the distribution of `c - v`: interval
    `[c - hi, c - lo]`, density `u ↦ f (c - u)`.  It is a `ValueDistribution` (proved in the
    definition).  On its interval its distribution function is `1 - F (c - u)`; its upper hazard
    term is the lower hazard term of `F` at `c - u` and vice versa; hence its virtual value is
    `c` minus the virtual cost of `F` at `c - u`, and vice versa.  Deps: none.  Lean:
    `VD.reflect`, `VD.mem_Icc_reflect_iff`, `VD.cdf_reflect`, `VD.upperHazard_reflect`,
    `VD.lowerHazard_reflect`, `VD.virtualValue_reflect`, `VD.virtualCost_reflect`.

4.2 **The square of the positive part is differentiable**, with derivative `2 max x 0`; hence
    `s ↦ (max (d - s) 0)²` has derivative `-2 max (d - s) 0`.  Deps: none.  Lean:
    `hasDerivAt_sq_max_zero`, `hasDerivAt_sq_max_sub_zero`.

## 5. The tight family (`HalfEfficiency/TightFamily.lean`, `TightEstimates.lean`, `TightPair.lean`)

Parameters `0 < a < 1`, `0 < η`, `0 < d < 1/2` (`BT.TightParams`; `TP.ofSq` sets `η = d²`).
`Φ s = (η / (η + 1 - s))^a` (`BT.tightPhi`); `BT.tightCdf s = Φ s - Φ 0 (max (d - s) 0 / d)²`;
`BT.tightPdf s = a Φ s / (η + 1 - s) + Φ 0 · 2 max (d - s) 0 / d²`.  On `[0, 1]`, `Φ` alone is a
distribution function with an atom of mass `Φ 0` at `0`, and its virtual cost at the multiplier
`a` is the constant `1 + η`; `tightCdf` replaces that atom by the triangular density
`Φ 0 · 2 (d - s) / d²` on `[0, d]` and agrees with `Φ` from `d` on.

5.1 **Calculus of `Φ`.**  `Φ > 0` on `s < η + 1`; `Φ 1 = 1`; `Φ (1 - t) = (η / (η + t))^a`;
    `Φ' = a Φ / (η + 1 - s)`; `tightCdf` has derivative `tightPdf` on `s < η + 1`;
    `tightCdf = Φ` and `tightPdf = a Φ / (η + 1 - s)` on `s ≥ d`; `tightCdf 0 = 0`.  Deps: 4.2.
    Lean: `BT.tightPhi_pos`, `BT.tightPhi_one`, `BT.tightPhi_one_sub`, `BT.tightCdf_of_le`,
    `BT.tightPdf_of_le`, `BT.tightCdf_zero`, `BT.hasDerivAt_tightPhi`, `BT.continuousOn_tightPhi`,
    `BT.hasDerivAt_tightCdf`.

5.2 **`tightPdf` is a density on `[0, 1]`:** continuous, positive, with
    `∫_0^s tightPdf = tightCdf s` and total mass one.  Deps: 5.1.  Lean:
    `BT.continuousOn_tightPdf`, `BT.tightPdf_pos`, `BT.integral_tightPdf`,
    `BT.integral_tightPdf_one`.

5.3 **Estimates.**  With `κ = η d / (d + η)`: on `[d, 1/2]`,
    `κ^{2a} t^{-a} ≤ Φ t · Φ (1 - t)`; the integrand is symmetric about `1/2`; hence
    `2 κ^{2a} ((1/2)^{1-a} - d^{1-a}) / (1 - a) ≤ ∫_d^{1-d} Φ t Φ (1 - t)`.  For `η = d²`:
    `(Φ d)² ≤ ((1 + d) / (1 - d))² κ^{2a}`.  No Beta or Gamma function.  Deps: 5.1.  Lean:
    `BT.sq_div_le_sq_div_mul`, `BT.rpow_mul_rpow_le_tightPhi_mul`, `BT.continuousOn_tightPhi_mul`,
    `BT.intervalIntegrable_tightPhi_mul`, `BT.integral_tightPhi_mul_eq_two_mul`,
    `BT.le_integral_tightPhi_mul`, `BT.tightPhi_sq_le`.

5.4 **The pair.**  `TP.seller` has density `tightPdf` on `[0, 1]`; `TP.buyer` is its reflection
    `b = 1 - s`.  `F_S = tightCdf` on `[0, 1]` and `= Φ` on `[d, 1]`; `1 - F_B(b) = Φ (1 - b)` on
    `[0, 1 - d]`.  Deps: 4.1, 5.2.  Lean: `TP.seller`, `TP.buyer`, `TP.mem_typeBox_iff`,
    `TP.cdf_seller`, `TP.cdf_seller_of_le`, `TP.cdf_buyer`, `TP.one_sub_cdf_buyer`.

5.5 **Constant virtual types.**  On `[d, 1]` the seller's lower hazard term is `(η + 1 - s) / a`,
    so the virtual cost at the multiplier `a` is `1 + η`; on `[0, 1 - d]` the buyer's virtual
    value at `a` is `-η`.  Deps: 4.1, 5.4.  Lean: `TP.lowerHazard_seller`,
    `TP.virtualCost_seller`, `TP.virtualValue_buyer`.

5.6 **Sign of the virtual gain.**  On the unit square the virtual gain at `a` is at most `1`, and
    it is nonpositive unless `θ 0 < d` and `θ 1 > 1 - d`.  Deps: 5.5.  Lean:
    `TP.virtualGain_le_one`, `TP.virtualGain_nonpos`.

## 6. Tightness (`HalfEfficiency/Tightness.lean`)

6.1 **Second best from above:** `E[max (virtualGain a) 0] ≤ (Φ d)²`, hence
    `SB ≤ (Φ d)² / (1 - a)`.  Deps: 2.7, 3.2, 3.3, 5.4, 5.6.  Lean:
    `TP.integral_max_virtualGain_le`, `TP.secondBest_le`.

6.2 **First best from below:** `2 κ^{2a} ((1/2)^{1-a} - d^{1-a}) / (1 - a) ≤ FB`, and `0 < FB`.
    Deps: 2.5, 2.6, 5.3, 5.4.  Lean: `TP.le_firstBest`, `TP.firstBest_pos`.

6.3 **Ratio for `η = d²`:**
    `SB ≤ ((1 + d) / (1 - d))² / (2 ((1/2)^{1-a} - d^{1-a})) · FB`.  Deps: 5.3, 6.1, 6.2.  Lean:
    `BT.secondBest_le_mul_firstBest_ofSq`.

6.4 **Two limits.**  Some `a ∈ (0, 1)` has `2^{1-a} / 2 < 1/2 + ε`; for fixed `a` and
    `c > 2^{1-a} / 2`, some `d ∈ (0, 1/2)` makes the ratio bound of 6.3 at most `c`.  Deps: none.
    Lean: `BT.exists_two_rpow_div_two_lt`, `BT.exists_ratio_le`.

6.5 **Tightness (headlines).**  For every `ε > 0` there are `S B : ValueDistribution`, both on
    the interval `[0, 1]` (`S.lo = 0`, `S.hi = 1`, `B.lo = 0`, `B.hi = 1`), with `0 < FB` and
    `SB ≤ (1/2 + ε) FB`; for the same pair no incentive compatible, individually rational,
    **weakly** budget balanced mechanism has gains above `(1/2 + ε) FB` (by 1.8).  Hence if
    `c · FB ≤ SB` for all pairs then `c ≤ 1/2`, and if for every pair some incentive compatible,
    individually rational, weakly budget balanced mechanism has gains at least `c · FB`, then
    `c ≤ 1/2`.  The paper states tightness for weakly budget balanced mechanisms; the second and
    fourth statements are that form, for pairs of densities.  Deps: 1.8, 6.2, 6.3, 6.4.  Lean:
    `BT.exists_secondBest_le_mul_firstBest` (headline), `BT.exists_forall_gains_le_mul_firstBest`,
    `BT.le_half_of_forall_mul_firstBest_le_secondBest` (headline),
    `BT.le_half_of_forall_exists_mul_firstBest_le_gains`.

## 7. The lower bound for sellers with nondecreasing virtual cost

Target (`HalfEfficiency/LowerBoundRegular.lean`): `BT.half_firstBest_le_secondBest_of_monotoneOn`:
if `S.virtualCost 1` is nondecreasing on `[S.lo, S.hi]`, then
`firstBest S B / 2 ≤ secondBest S B`, for every buyer `B` (7.7.29).  It is reached in two
parts.  Sections 7.1 to 7.5 reduce it to the discrete certificate property 7.1.2
(`HalfEfficiency/LowerBound.lean`, `BT.half_firstBest_le_secondBest_of_hasCertificate`: the same
conclusion under the extra hypothesis `BT.Discrete.HasCertificate`), and Section 7.7 proves
that property.  The directions that only serve the
paper's "if and only if" narrative (Sion's minimax swap, the converse of the greedy equivalence,
the dominance theorem, convergence of discrete second bests) are not needed.  No limit is
taken: one grid with mesh below `η` is used for each multiplier and each `η > 0`.

### 7.1 Discrete model (`Discrete/Model.lean`, `Discrete/Identity.lean`; all **proved**)

Masses `f g : ℕ → ℝ` on a uniform grid, discrete rules `x : ℕ → ℕ → ℝ`, sums over
`Finset.range N`.  Names are relative to `BT.Discrete`.

- 7.1.1 Definitions: `cum f s` (mass below `s`), `tail N g b` (mass above `b`), `dGains`,
  `dSurplus` (the paper's `Λ_D` on a uniform grid, in units of the mesh, written without
  division: the seller's rent `g b * cum f s` is charged at every grid point, see Section 8),
  `dFirstBest`, `H f α β b x` (the paper's `H(b; x)`), `IsWeaklyRegular α f`
  (`(1 + α) s + α cum f s / f s` nondecreasing, cross-multiplied).
- 7.1.2 `HasCertificate` (a `Prop`; **proved** in 7.7.28, `hasCertificate`): for all `α ≥ 0`
  and all `f ≥ 0` with `f 0 > 0`,
  finite support and `IsWeaklyRegular α f` there is `x` with values in `[0, 1]`, nondecreasing
  in `b`, nonincreasing in `s`, zero for `b ≤ s`, and `0 ≤ H f α (1/2) b x` for every `b`.  In
  the paper it is to follow from Theorem never-fail together with Claim state-sufficiency and
  the row structure of Algorithm 1 (rows are thresholds `(1, …, 1, frac, 0, …)`, each row
  starts as a copy of the previous one and is only raised).  At `α = 0` it holds trivially
  (`H_zero_half_indicator_nonneg`, proved).  The proof in 7.7 does not
  use the paper's analysis; see Section 8.
- 7.1.3 Exchange of summation: `sum_range_sum_range_of_le`, `sum_range_sum_Ioo_comm`,
  `sum_range_sum_range_comm`; `H_eq`, `dGains_eq`, `dFirstBest_eq`, `dSurplus_eq`,
  `sum_mul_sum_range_eq_tail`, `sum_mul_H_eq`.
- 7.1.4 **Buyer-wise decomposition** `dGains_add_mul_dSurplus_sub`: if `x s b = 0` for
  `b ≤ s`, then `dGains + α dSurplus - β dFirstBest = ∑ b < N, g b * H f α β b x`.  No sign
  conditions.  Deps: 7.1.3.  (The hypothesis on `x` is needed; the paper's allocations satisfy it.)
- 7.1.5 `half_dFirstBest_le`: `g ≥ 0`, `x = 0` for `b ≤ s`, all `H f α (1/2) b x ≥ 0` give
  `dFirstBest / 2 ≤ dGains + α dSurplus`.  Deps: 7.1.4.

### 7.2 Duality (`Analysis/PlanarDuality.lean`, `Duality/*.lean`; all **proved**)

- 7.2.1 `exists_multiplier_of_convex` (**proved**): `C ⊆ ℝ × ℝ` convex, some `z ∈ C` with
  `z.2 > 0`, and `z.1 ≤ c` whenever `z ∈ C`, `z.2 ≥ 0`; then some `κ ≥ 0` has
  `z.1 + κ z.2 ≤ c` on `C`.  Separation of `C` from an open quadrant
  (`geometric_hahn_banach_open`).
- 7.2.2 `BT.IsInterimMonotone S B p`; `BT.isInterimMonotone_of_pointwise` (a rule pointwise
  nonincreasing in the cost and nondecreasing in the value); `BT.integrable_coe_cons_left/right`
  (proved); `BT.IsInterimMonotone.gains_le_secondBest` (proved, from MS Theorem 1).
- 7.2.3 Mixtures (`Duality/Convex.lean`): `BT.mix t p q`, `BT.measurable_mix`, `BT.gains_mix`,
  `BT.virtualSurplus_mix`, `BT.sellerTradeProb_mix`, `BT.buyerTradeProb_mix`,
  `BT.IsInterimMonotone.mix`; `BT.attainable S B` (pairs `(gains p, virtualSurplus p)` over
  measurable interim-monotone `p`) and `BT.convex_attainable`.  Deps: 7.2.2.
- 7.2.4 Slater point (`Duality/Slater.lean`): `BT.cornerRule x y` (trade iff cost below `x`
  and value above `y`), `BT.measurable_cornerRule`, `BT.isInterimMonotone_cornerRule`,
  `BT.virtualSurplus_cornerRule_pos`, `BT.exists_isInterimMonotone_virtualSurplus_pos`
  (needs `S.lo < B.hi`).  Deps: 7.2.2, MS `exists_corner_virtualGain_pos`.
- 7.2.5 Strong duality (`Duality/Separation.lean`):
  `BT.exists_multiplier_lagrangian_le_secondBest`: if `S.lo < B.hi`, some `κ ≥ 0` has
  `gains p + κ virtualSurplus p ≤ secondBest` for every measurable interim-monotone `p`.
  Deps: 7.2.1, 7.2.3, 7.2.4.  No regularity.
- 7.2.6 `BT.le_secondBest_of_forall_lagrangian`: if for all `κ ≥ 0`, `η > 0` some measurable
  interim-monotone `p` has `c - η ≤ gains p + κ virtualSurplus p`, then `c ≤ secondBest`.
  Deps: 7.2.5; the case `B.hi ≤ S.lo` uses `firstBest = 0` (`BT.firstBest_eq_zero_of_le`).  This replaces the paper's
  finite linear-programming duality (Section 8).

### 7.3 Cell integrals (`Probability/CellIntegral.lean`; all **proved**)

For `F : ValueDistribution` (names relative to `VD.`): `law_Iic_lo`, `law_Ioi_hi`,
`law_real_Ioc`, `law_real_Ico`, `integrable_virtualCost`, `integral_mul_pdf_add_cdf`,
`setIntegral_law_Ioc`, `setIntegral_law_Ioc_inter`, `setIntegral_virtualCost_one`
(`∫_(a,c] ψ_S = c F c - a F a` for a cell inside the interval), `setIntegral_virtualValue_one`
(`= a (1 - F a) - c (1 - F c)` inside the interval), `mul_le_setIntegral_of_monotoneOn`,
`setIntegral_le_mul_of_monotoneOn`, `mul_le_setIntegral_id`, `setIntegral_id_le_mul`;
`cdf_max_lo`, `cdf_min_hi`, `mul_one_sub_cdf_le_max_lo`, `min_hi_mul_one_sub_cdf`, and
`le_setIntegral_virtualValue_one` (`≥` for an arbitrary cell `a ≤ c`, by clipping the cell to
the interval; see Section 8).

### 7.4 Discretization (`Discretization/*.lean`; all **proved**)

Grid adapted to the seller: `ε = BT.gridMesh S n = (S.hi - S.lo) / n`,
`BT.gridPoint S n k = S.lo + k ε`.  Seller cell `i ≥ 1` is `(pt i, pt (i+1)]`, cell `0` is
`(-∞, pt 1]`; buyer cell `j ≥ 1` is `[pt (j+1), pt (j+2))`, cell `0` is `(-∞, pt 2)`.  Both
cells `k` are represented by `pt (k+1)`.  **The shift to `f 0 > 0` (the paper's Lemma
wlog-fS0) is not needed**: index `0` is the seller's first cell, of positive mass; the buyer's
cell `0` never trades because a certificate has `x s 0 = 0`.  Hypotheses throughout: `0 < n`,
`n ≤ N`, `B.hi < gridPoint S n (N + 1)`.

- 7.4.1 `Grid.lean`: `gridPoint_self`, `gridPoint_mem_Icc`, `hi_le_gridPoint`,
  `strictMono_gridPoint`, `exists_gridMesh_lt`, `exists_lt_gridPoint`, and `BT.exists_grid`
  (mesh below `η`, grid above a level); all proved.
- 7.4.2 `Index.lean`: `BT.sellerIdx`, `BT.buyerIdx`; `sellerIdx_le_iff`, `le_buyerIdx_iff`
  (`1 ≤ j`), `monotone_sellerIdx`, `monotone_buyerIdx`, `gridPoint_sellerIdx_le`,
  `lt_gridPoint_buyerIdx`, `sellerIdx_lt`, `buyerIdx_lt`.
- 7.4.3 `Cells.lean`: `BT.sellerCell`, `BT.buyerCell`; measurability of the index maps; the
  cells as intervals (`sellerCell_zero/succ`, `buyerCell_zero/succ`); `sellerCell_ae_eq`,
  `buyerCell_ae_eq` (equal to `Ioc` cells up to null sets).  Deps: 7.4.2, 7.3.
- 7.4.4 `Masses.lean`: `BT.sellerMass`, `BT.buyerMass`; `law_real_sellerCell`,
  `law_real_buyerCell` (`1 ≤ j`), `cum_sellerMass` (`= S.cdf (pt i)`), `tail_buyerMass`
  (`= 1 - B.cdf (pt (j+2))`), `sellerMass_pos` (`i < n`), `sellerMass_eq_zero` (`n ≤ i`),
  `finite_support_sellerMass`.  Deps: 7.4.3.
- 7.4.5 `StepRule.lean`: `BT.stepRule S n x`; `coe_stepRule`, `measurable_stepRule`,
  `stepRule_anti_left`, `stepRule_mono_right`, `isInterimMonotone_stepRule` (for `x`
  nondecreasing in `b` and nonincreasing in `s`).  Deps: 7.4.2, 7.2.2.
- 7.4.6 `CellFormula.lean`: `BT.integral_prior_mul` (product formula for the prior, proved),
  `BT.integrable_prior_mul`; `BT.cellTerm`, `ae_idx_lt`,
  `sub_mul_eq_sum_cellTerm`, `integrable_cellTerm`, `integral_cellTerm`; **the cell formula**
  `BT.integral_sub_mul_comp_idx`:
  `∫ (v (θ 1) - u (θ 0)) φ(i(θ 0), j(θ 1)) = ∑ φ i j (law A_i ∫_{C_j} v - law C_j ∫_{A_i} u)`;
  `integrable_comp_idx`, `integral_comp_idx`.  Deps: 7.4.2 to 7.4.4.
- 7.4.7 `Gains.lean`: `gains_stepRule_eq`, `setIntegral_sellerCell_id_le`,
  `mul_buyerMass_le_setIntegral_buyerCell_id`, `gridMesh_mul_le_gains_cell`, and
  **`BT.gridMesh_mul_dGains_le_gains`**: `ε dGains ≤ gains (stepRule x)` for `x ∈ [0, 1]`,
  `x s 0 = 0`.  Deps: 7.4.5, 7.4.6, 7.3.
- 7.4.8 `Surplus.lean`: `virtualSurplus_stepRule_eq`, `setIntegral_sellerCell_virtualCost`
  (`= pt (i+1) f i + ε cum f i` for `i < n`), `setIntegral_sellerCell_virtualCost_le` (all `i`),
  `le_setIntegral_buyerCell_virtualValue` (`pt (j+1) g j - ε tail N g j ≤ …`, `1 ≤ j < N`),
  `gridMesh_mul_le_surplus_cell`, and **`BT.gridMesh_mul_dSurplus_le_virtualSurplus`**:
  `ε dSurplus ≤ virtualSurplus (stepRule x)`.  An inequality, not the identity planned before:
  buyer cells reaching below `B.lo` and seller cells above `S.hi` give strict slack, because
  the continuous model has no types outside the supports (Section 8).  Deps: 7.4.5, 7.4.6, 7.3.
- 7.4.9 `FirstBest.lean`: `max_sub_le_gridMesh_mul`, `integral_max_idx_eq_dFirstBest`, and
  **`BT.firstBest_le_gridMesh_mul_dFirstBest`**: `firstBest ≤ ε dFirstBest + 2 ε`.
  Deps: 7.4.6.
- 7.4.10 `Regular.lean`: `setIntegral_sellerCell_virtualCost_le_mul`,
  `mul_le_setIntegral_sellerCell_virtualCost`, `setIntegral_sellerCell_mul_le`,
  `isWeaklyRegular_sellerMass_succ` (the condition between two cells of positive mass), and
  **`BT.isWeaklyRegular_sellerMass`**: monotone `S.virtualCost 1` gives
  `IsWeaklyRegular α (sellerMass S n)` for every `α ≥ 0` (the discrete virtual cost of a cell
  is an affine function of the cell average of the virtual cost; no derivative).
  Deps: 7.4.8, 7.3.

### 7.5 The chain (`LowerBound.lean`)

- 7.5.1 `BT.half_firstBest_sub_le_lagrangian_stepRule`: for a certificate `x` of
  `f = sellerMass S n` at `κ ≥ 0`, with `g = buyerMass S B n`,
  `gains p + κ virtualSurplus p ≥ ε (dGains + κ dSurplus) ≥ ε dFirstBest / 2 ≥ FB / 2 - ε`
  for `p = stepRule S n x`.  Deps: 7.4.7, 7.4.8, 7.1.5, 7.4.9.
- 7.5.2 `BT.exists_lagrangian_ge_of_hasCertificate`: choose the grid by 7.4.1, apply the
  certificate (its hypotheses by 7.4.4 and 7.4.10), use 7.4.5 and 7.5.1.
- 7.5.3 **Headline** (the reduction) `BT.half_firstBest_le_secondBest_of_hasCertificate`: 7.2.6
  with `c = firstBest / 2` and 7.5.2.  Proved from 7.2.6 and 7.5.2.  The monotone virtual cost
  of the seller is used only in 7.5.2, through 7.4.10, to meet the regularity hypothesis of
  the certificate.  The hypothesis `HasCertificate` of 7.5.3 is discharged in 7.7.28 (7.7.29).

### 7.6 What stays open

- **Sellers without monotone virtual cost** (no longer open).  The construction of
  7.7 can fail for seller masses that are not weakly regular (see the remarks at the end of
  7.7).  A different certificate covers them: `general-certificate.md` proves the certificate
  without weak regularity (`BT.Discrete.hasGeneralCertificate`,
  `BT.Discrete.hasCertificate_of_nonneg`), using 7.7 once on a weakly regular seller on a finer
  grid, and with it the bound for all pairs in the library's class,
  `BT.half_firstBest_le_secondBest`.  The paper's ironing lemma is not formalized.
- **Distributions without densities** (atoms, gaps in the support): not in the library's class
  (Section 8).

### 7.7 The certificate (`Certificate/*.lean`, `LowerBoundRegular.lean`; all **proved**)

Goal: `BT.Discrete.hasCertificate : BT.Discrete.HasCertificate` (7.1.2).  The proof does not
follow the paper's analysis of its greedy algorithm.  It uses finite sums over an ordered field
and one induction on the size of the seller's support: no limit, no optimization, no special
function.  Names in this subsection are relative to `BT.Discrete`.  Throughout `f ≥ 0` are the
seller's masses, `α ≥ 0`, `z = (1 + α)⁻¹` and `a = 1 - z`.  The idea in one paragraph: a row
that serves the sellers from the bottom is one number, the served mass; the lowest seller has
virtual cost zero, and while that seller alone can supply them the right masses are given by
a linear recursion (the virtual sequence); at the first row where they exceed `f 0` the two
lowest sellers are merged, the shorter problem is solved by induction, and its solution is
continued from that row on.  The continuation is valid as soon as one number, the splice gap,
is nonnegative (7.7.17), and proving that it is nonnegative is where the seller's regularity
is used (7.7.26).

**Threshold rows** (`ThresholdRow.lean`, **proved**)

- 7.7.1 Definitions.  `thresholdRow f m s = max 0 (min 1 ((m - cum f s) / f s))`: the
  probability with which seller `s` trades when the mass `m` is served from the bottom (`0`
  where `f s = 0`).  `costMass α f s = (1 + α) s f s + α cum f s`: the virtual cost times the
  mass; `IsWeaklyRegular α f` says `costMass α f s * f (s+1) ≤ costMass α f (s+1) * f s`
  (`isWeaklyRegular_iff`, by definition).  `rowCost α f b m = ∑ s < b, thresholdRow f m s *
  costMass α f s`.  `cumArea f b = ∑ t < b, cum f (t+1) = ∑ s < b, f s (b - s)`
  (`sum_mul_sub_eq_cumArea`).
- 7.7.2 `sum_mul_thresholdRow`: for `m ≥ 0`, `∑ s < k, f s * thresholdRow f m s = min m (cum f k)`.
  Induction on `k`, three cases.
- 7.7.3 Shape: `thresholdRow_mem_Icc`; `thresholdRow_mono` (in `m`); `thresholdRow_eq_zero` (for
  `m ≤ cum f s`); `thresholdRow_antitone` (in `s`, if `0 < f (s+1) → 0 < f s` for all `s`).
- 7.7.4 **Row identity** `H_thresholdRow`: if `0 ≤ m b ≤ cum f b` for all `b`, then for the rule
  `x s b = thresholdRow f (m b) s` and every `β`,
  `H f α β b x = (1 + α) b m_b - rowCost α f b m_b - α ∑ j < b, m_j - β cumArea f b`.
  No regularity and no monotonicity of `m`.  Deps: 7.1.3, 7.7.2.
- 7.7.5 `rowCost_nonneg`; `rowCost_eq_zero`: `rowCost α f b m = 0` for `m ≤ f 0` (the lowest
  seller has `costMass = 0`, the others do not trade).

**The virtual sequence and mass solutions** (`VirtualSeq.lean`, `Masses.lean`, **proved**)

- 7.7.6 Definitions.  `virtualSeq z c 0 = 0`, `virtualSeq z c (b+1) = (1 - z/(b+1)) *
  virtualSeq z c b + z c_{b+1} / (2 (b+1))`; it is linear in `c` (`virtualSeq_sub_mul`,
  `virtualSeq_const_mul`) and reads `c (j+1)` only (`virtualSeq_congr`).
  `atomSeq α f = virtualSeq (1 + α)⁻¹ (cum f)`.
  `spliceGap z c k = k * virtualSeq z (c (· + 1)) k - (k+1) * virtualSeq z c (k+1) + z c_1`.
- 7.7.7 `atomSeq_identity`: `(1 + α) b ℓ_b = α ∑ j < b, ℓ_j + cumArea f b / 2` for
  `ℓ = atomSeq α f`.  Induction on `b`.
- 7.7.8 `virtualSeq_le_half`, `virtualSeq_mono`, `virtualSeq_nonneg`: for `0 ≤ z ≤ 1`, `c 0 ≥ 0`
  and `c` nondecreasing, `virtualSeq z c b ≤ c_b / 2` and the sequence is nondecreasing (each
  step is a convex combination).  For sellers: `atomSeq_le_half`, `atomSeq_mono`.
- 7.7.9 `rowSlack α f m b` is the right side of 7.7.4 at `β = 1/2`.  `IsMassSolution α f m`:
  `m` nondecreasing, `0 ≤ m b ≤ cum f b`, `rowSlack ≥ 0` at every `b`.
  `exists_rule_of_isMassSolution`: if the support of `f` has no hole, the threshold rule of a
  mass solution has the five properties of 7.1.2.  Deps: 7.7.3, 7.7.4.
- 7.7.10 `exists_rule_zero`: at `α = 0` the rule `x s b = 1` for `s < b` has the five properties
  (no regularity).  `pos_of_pos_succ`: for `α > 0`, weak regularity and `f 0 > 0` give
  `0 < f (s+1) → 0 < f s`.
- 7.7.11 `atomSeq_le`: if `μ 0 ≥ 0` and `rowSlack α f μ j ≥ 0` for all `j`, then
  `atomSeq α f j ≤ μ j`.  Strong induction with 7.7.5 and 7.7.7.
- 7.7.12 `isMassSolution_atomSeq`: if `atomSeq α f b ≤ f 0` for all `b`, then `atomSeq α f` is a
  mass solution, with all slacks zero.  Deps: 7.7.5, 7.7.7, 7.7.8.  (In particular the
  certificate holds with no regularity when the total mass is at most `2 f 0`.)

**Merging and splicing** (`Merge.lean`, `Splice.lean`, **proved**)

- 7.7.13 `mergeLow f = (f 0 + f 1, f 2, f 3, …)`.  Dictionary: `cum_mergeLow_succ`,
  `cumArea_succ_mergeLow`, `costMass_mergeLow_succ`, `thresholdRow_mergeLow_succ`,
  `atomSeq_mergeLow`, `mergeLow_eq_zero` (a support bound drops by one), and
  `IsWeaklyRegular.mergeLow` (weak regularity is preserved).
- 7.7.14 `rowCost_eq_mergeLow`: for `f 0 ≤ m ≤ cum f (b+2)`,
  `rowCost α f (b+2) m = rowCost α (mergeLow f) (b+1) m + (1 + α)(m - f 0) + α f 0 *
  thresholdRow f m 1`; hence `rowCost_le_mergeLow`.  Deps: 7.7.2, 7.7.13.
- 7.7.15 `spliceGap_identity`: `α ∑ j < k, ℓ'_j - α ∑ j ≤ k, ℓ_j + f 0 / 2
  = (1 + α) spliceGap z (cum f) k`, with `ℓ' = atomSeq α (mergeLow f)`.  Deps: 7.7.7, 7.7.13.
- 7.7.16 `spliceSeq α f μ k b = if b ≤ k then atomSeq α f b else μ (b - 1)`.  Assume
  `atomSeq α f b ≤ f 0` for `b ≤ k`, `f 0 < atomSeq α f (k+1)`, `k ≥ 1`,
  `spliceGap z (cum f) k ≥ 0`, and `μ` a mass solution for `mergeLow f`.  Then:
  `lt_of_spliceGap_nonneg`: `f 0 < μ k` (7.7.11);
  `spliceSeq_nonneg`, `spliceSeq_le_cum`, `rowSlack_spliceSeq_of_le`;
  `spliceSeq_mono`; `sum_range_succ_spliceSeq`: the sum of the
  spliced sequence; `rowSlack_spliceSeq_succ_ge` (deps 7.7.14, 7.7.13) and
  `rowSlack_spliceSeq_succ` (from it, 7.7.11 and 7.7.15): for `b ≥ k`,
  `rowSlack α f (spliceSeq …) (b+1) ≥ rowSlack α (mergeLow f) μ b + (1 + α) spliceGap z (cum f) k`.
- 7.7.17 **Splicing** `isMassSolution_spliceSeq`: under the assumptions of 7.7.16 the spliced
  sequence is a mass solution for `f`.  Proved from 7.7.16.  No regularity is used.

**The core inequality** (`DecayProd.lean`, `Comparison.lean`, `Crossing.lean`,
`CoreInequality.lean`, **proved**).  Here `0 < z < 1`.

- 7.7.18 `decayProd x j = ∏ i < j, (1 - x/(i+1))`, `invWeight z u = ((u+1) decayProd z (u+1))⁻¹`.
  `virtualSeq_eq_sum`: `virtualSeq z c b = z decayProd z b / 2 * ∑ u < b, c_{u+1} invWeight z u`.
  `spliceGap_eq_sum`: `spliceGap z c k = z decayProd z k (1 - z) / 2 * ∑ u < k, c_{u+2}
  invWeight z (u+1) (k - 1 - u)/(u+1) + c_1 * (a constant)`.
- 7.7.19 `Auctions.sum_mul_mul_nonneg_of_single_crossing`: if `ω ≥ 0`, `g ≥ 0` is
  nonincreasing and `D` changes sign at most once, from `≥ 0` to `≤ 0`, then
  `∑ D ω ≥ 0` implies `∑ D ω g ≥ 0`.
- 7.7.20 `Auctions.le_of_lt_of_ratio` (with the lemmas `le_of_forall_ratio_le`,
  `le_of_forall_le_ratio`, `ratio_lt_of_ratio_lt`): if `e_{j+1} = ρ_j e_j` with `ρ_j > 0`,
  `c_1 = e_1`, and the set of `j` with `c_{j+1} ≥ ρ_j c_j` is an initial segment, then
  `c_j < e_j` implies `c_{j'} ≤ e_{j'}` for `j' ≥ j`.
- 7.7.21 The comparison sequence `cmpCum a k j = decayProd a (k+1-j) / decayProd a k`:
  `cmpCum a k 1 = 1`, ratios `(k+1-j)/(k+1-j-a)` (`cmpCum_succ`), and `cmpCum_shift` (the
  sequence for `k+1`, shifted, is a multiple of the sequence for `k`).  With
  `conv z n = ∑ u ≤ n, invWeight z u * decayProd (1-z) (n-u)` and
  `partialSum z n = ∑ j ≤ n, decayProd z j / (j + z)`: `conv_succ`, `decayProd_mul_conv`
  (`decayProd z (n+1) * conv z n = decayProd (1-z) (n+1) * partialSum z n`), and
  `virtualSeq_cmpCum`: `virtualSeq z (cmpCum (1-z) k) (k+1) = z/2 * (k+z)/(k+1) * partialSum z k`.
- 7.7.22 `mul_partialSum_le`: `z * partialSum z n ≤ 2 - decayProd z n` (telescoping).
- 7.7.23 `virtualSeq_cmpCum_lt_one`: the value in 7.7.21 is `< 1`.  `spliceGap_cmpCum`:
  `spliceGap z (cmpCum (1-z) (k+1)) (k+1) = z/2 * (2 - z partialSum z k - decayProd z (k+1))`;
  `spliceGap_cmpCum_nonneg`.  Deps: 7.7.21, 7.7.22.
- 7.7.24 `costMass_le_of_succ`: under weak regularity, `α > 0`, `f 0 > 0`:
  `costMass α f (j+1) ≤ K f (j+1)` implies `costMass α f j ≤ K f j`.
  `ratio_mul_cum_le_iff`: `cum f` grows from `j` to `j+1` by at least the ratio of the
  comparison sequence iff `costMass α f j ≤ ((1 + α)(k+1) - α) f j`.
  `cum_single_crossing`: `cum f` and `f 0 * cmpCum (1-z) k` cross at most once.  Deps: 7.7.20.
- 7.7.25 `spliceGap_nonneg_of_crossing`: if `d_1 = 0`, `d` changes sign at most
  once on `2, …, k+1` and `virtualSeq z d (k+1) ≥ 0`, then `spliceGap z d k ≥ 0`.
  Deps: 7.7.18, 7.7.19.
- 7.7.26 **Core inequality** `spliceGap_nonneg`: `α > 0`, `f` weakly regular,
  `f 0 > 0`, `k ≥ 1`, `f 0 < atomSeq α f (k+1)` imply `spliceGap z (cum f) k ≥ 0`.  Apply
  7.7.25 to `d = cum f - f 0 * cmpCum (1-z) k`, using 7.7.24 and 7.7.23.

**Assembly** (`Certificate.lean`, `LowerBoundRegular.lean`; **proved** from the items above)

- 7.7.27 `exists_isMassSolution`: for `α > 0`, every weakly regular `f ≥ 0` with `f 0 > 0` and
  support in `{0, …, N}` has a mass solution.  Induction on `N`: 7.7.12 if the virtual
  sequence stays below `f 0` (always so for `N = 0`); otherwise `exists_first_exceeding` gives
  the first row `k+1` above `f 0`, and 7.7.13, 7.7.26, 7.7.17 conclude.
- 7.7.28 **Headline** `hasCertificate`: 7.7.10 at `α = 0`; 7.7.27, 7.7.10 and 7.7.9 for `α > 0`.
- 7.7.29 **Headline** `BT.half_firstBest_le_secondBest_of_monotoneOn`: for a seller with
  nondecreasing virtual cost, `firstBest / 2 ≤ secondBest`.  From 7.5.3 and 7.7.28.  The name
  carries the hypothesis on the seller; the bound for every seller is
  `BT.half_firstBest_le_secondBest` (7.6 and `general-certificate.md`).

Remarks.  Weak regularity is used in 7.7.10 (no holes), 7.7.13 (kept by merging) and 7.7.24
only.  Without it the splice gap can be negative at the first row above `f 0`, so the
construction, not necessarily the statement, fails for general sellers.  The rule must vanish
above the support: continuing a row by `x = 1` for all `s < b` violates `H ≥ 0` for `α > 0`.
The comparison with a constant virtual cost of `k + z` is sharp in the sense that the nearby
integer level `k + 1` does not give 7.7.23.

## 8. Differences from the paper, and limits of this formalization

- **Class of distributions: the density case.**  Densities on intervals instead of arbitrary
  measures on `[0, 1]` (Section 0): atoms, discrete laws, gaps in the support and vanishing
  densities are left out.  The lower bound of Section 7 is therefore a special
  case of the paper's lower bound, while the tightness statements of Section 6 are about fewer
  pairs and so imply tightness in the paper's class.  No Lean statement for general measures
  is proposed yet; it needs an environment built from two arbitrary probability measures on an
  interval and a decision on how incentive and participation constraints are imposed at types
  outside the supports.
- **The lower bound is restricted.**  The paper's main theorem is `SB ≥ FB / 2` for every pair
  of independent distributions.  The headline 7.7.29 gives it only for pairs with densities
  (previous item) and only for sellers whose virtual cost `s + F_S(s) / f_S(s)` is
  nondecreasing.  The buyer is arbitrary within the class.  The reduction 7.5.3 has, in
  addition, the hypothesis `BT.Discrete.HasCertificate`, which 7.7.28 proves by a route of our
  own; 7.7.29 is 7.5.3 with that hypothesis discharged.
- **The reduction of Section 7 is not the paper's.**  The paper discretizes the second-best
  program, passes to the limit of discrete second bests, and then uses finite
  linear-programming duality, a minimax swap, position-wise monotone rules, ironing, and a
  shift to positive mass at the lowest seller type.  Section 7 uses none of these.  It proves
  strong duality in the continuum with an attained multiplier (7.2; this needs a Slater point,
  which exists iff `S.lo < B.hi`, and otherwise `FB = 0`), and for each multiplier it
  discretizes one certificate (7.4) with one-sided estimates and no limit.  Only the direction
  "one allocation that works against every buyer" is used, so no minimax theorem is needed.
  Section 7 should not be read as a formalization of the paper's reduction: it is a different
  reduction to the same discrete statement.
- **The certificate and the paper's greedy theorem.**  `HasCertificate` has the paper's
  constant `β = 1/2`, the paper's row value `H(b; x)` (`greedy.tex:31-40`), the paper's range
  and monotonicity of the allocation, and the paper's weak regularity
  (`new_problem.tex:116-119`).  The paper's Theorem never-fail is a statement about its state
  recursion.  To obtain the allocation of 7.1.2 from it one also needs the paper's Claim
  state-sufficiency, which is stated there without a written proof
  (`modified_full_latex.tex:132-139`), and the correspondence between the recursion and the
  allocation that the greedy algorithm builds row by row.  The certificate asks for
  `0 ≤ H f α (1/2) b x` at every buyer index `b`, also far above the seller's support, as the
  paper's minimax statement does; in the paper's algorithm a row whose threshold leaves the
  seller's support counts as a failure, so a proof has to show that thresholds stay inside the
  support, or treat the corresponding infinite ratios of the state recursion.  None of this is
  verified here, and none of it is needed for 7.7.28, which does not use the greedy algorithm.
- **Conventions of the discrete model.**  `IsWeaklyRegular` is the paper's condition
  cross-multiplied, which reads the virtual cost as `+∞` at a grid point of zero mass with
  positive mass below it; for `α > 0` it excludes a zero mass followed by a positive one, and
  at `α = 0` it holds for every `f`.  The class of seller masses in `HasCertificate` is thus
  contained in the paper's (supports with holes are left out), so `HasCertificate` is weaker
  than the paper's discrete claim; the reduction of Section 7 only ever applies it to sellers
  satisfying `IsWeaklyRegular`.  `dSurplus` charges the seller's information rent `g b * cum f s`
  at every grid point, also where `f s = 0` (the paper's expression is `0 · ∞` there); this is
  the reading for which the buyer-wise decomposition 7.1.4 holds, and for `x ≥ 0` it gives the
  smaller value.  Allocations live on `ℕ × ℕ` and vanish for `b ≤ s` (the paper's live on the
  seller's support; extend by zero).  Masses are not normalized.  Index `0` is the seller's
  first cell, so the paper's shift to positive mass at the lowest type is not needed.
- **Discretization estimates are one-sided.**  `ε dSurplus ≤ virtualSurplus (stepRule x)`
  (7.4.8) is an inequality, where the paper has an identity: the buyer's cell identity needs
  the cell inside the buyer's support, and the library's model has no types outside the
  supports, so buyer cells that reach below `B.lo` and seller indices past `S.hi` give slack.
  Only this direction, the gains inequality 7.4.7 and the one-sided first-best estimate 7.4.9
  are needed.
- **Budget balance.**  The second best is defined with ex post budget balance, as in Myerson and
  Satterthwaite.  The paper states its results for strong or weak budget balance and shows that
  they give the same program; here this is item 1.8, and the tightness headlines are stated for
  both.
- **The extremal family.**  The paper's extremal family has an atom at cost `0` and at value
  `1`; the family of Section 5 has the same shape away from a strip of width `d` (constant
  virtual cost and virtual value at the multiplier `a`), each atom is replaced by a triangular
  density of width `d`, and `η = d²`.  The pair of 6.5 is this smoothed family on `[0, 1]`, not
  the paper's.
- **Tightness proof.**  The paper computes the optimal mechanism of its family exactly, in
  closed form.  Here one multiplier and weak duality give `SB ≤ (Φ d)² / (1 - a)`, which already
  has the right asymptotics; the first best is bounded below by elementary estimates.  The
  paper's closed forms are not formalized, and Section 6 should not be read as a formalization
  of the paper's proof of tightness: it is a different proof of a statement that implies it.
- **What "tight" means here.**  The infimum of `SB / FB` over pairs of `ValueDistribution`s with
  `FB > 0` is at most `1/2` (6.5).  That the infimum *equals* `1/2` follows from this and the
  lower bound for all pairs, `BT.half_firstBest_le_secondBest` (`general-certificate.md`,
  G.10.5); the equality is not stated as a separate theorem.
- **Second best as a supremum.**  `BT.secondBest` is a supremum over direct mechanisms and need
  not be attained without regularity; under regularity it is (1.6).

## 9. Files

| File | Contents |
| --- | --- |
| `Probability/CdfTail.lean` | 2.1, 2.2 |
| `Probability/Reflect.lean` | 4.1 |
| `Analysis/PositivePartSq.lean` | 4.2 |
| `Mechanism/WeakBudgetBalance.lean`, `BilateralTrade/WeakBudgetBalance.lean` | 1.8 (weak budget balance) |
| `HalfEfficiency/Benchmarks.lean` | 1.1 to 1.8 |
| `HalfEfficiency/FirstBest.lean` | 2.3 to 2.7 |
| `HalfEfficiency/DualBound.lean` | 3.1 to 3.3 |
| `HalfEfficiency/TightFamily.lean` | 5.1, 5.2 |
| `HalfEfficiency/TightEstimates.lean` | 5.3 |
| `HalfEfficiency/TightPair.lean` | 5.4 to 5.6 |
| `HalfEfficiency/Tightness.lean` | 6.1 to 6.5 |

Every file above is imported by `Auctions.lean` and contains no `sorry`.

### Files of Section 7

Every file of Section 7 is imported by `Auctions.lean` and contains no `sorry`.  Each file uses
only the statements of the files it imports:

| File | Contents | Imports from this part |
| --- | --- | --- |
| `HalfEfficiency/Discrete/Model.lean`, `Discrete/Identity.lean` | 7.1 | — |
| `Analysis/PlanarDuality.lean` | 7.2.1 | — |
| `HalfEfficiency/Duality/InterimMonotone.lean` | 7.2.2 | `Benchmarks` |
| `Duality/Convex.lean` | 7.2.3 | `InterimMonotone` |
| `Duality/Slater.lean` | 7.2.4 | `InterimMonotone` |
| `Duality/Separation.lean` | 7.2.5, 7.2.6 | `PlanarDuality`, `Convex`, `Slater` |
| `Probability/CellIntegral.lean` | 7.3 | — |
| `Discretization/Grid.lean` | 7.4.1 | `CellIntegral` |
| `Discretization/Index.lean` | 7.4.2 | `Grid` |
| `Discretization/Cells.lean` | 7.4.3 | `Index` |
| `Discretization/Masses.lean` | 7.4.4 | `Cells`, `Discrete/Model` |
| `Discretization/StepRule.lean` | 7.4.5 | `Cells`, `InterimMonotone` |
| `Discretization/CellFormula.lean` | 7.4.6 | `Masses` |
| `Discretization/Gains.lean` | 7.4.7 | `StepRule`, `CellFormula` |
| `Discretization/Surplus.lean` | 7.4.8 | `StepRule`, `CellFormula` |
| `Discretization/FirstBest.lean` | 7.4.9 | `CellFormula`, `Benchmarks` |
| `Discretization/Regular.lean` | 7.4.10 | `Surplus` |
| `LowerBound.lean` | 7.5 | all of the above |
| `Certificate/ThresholdRow.lean`, `VirtualSeq.lean`, `Masses.lean`, `Merge.lean`, `DecayProd.lean`, `Comparison.lean` | 7.7 | `Discrete/Identity` |
| `Certificate/Splice.lean` | 7.7 | `Merge` |
| `Certificate/Crossing.lean` | 7.7 | — |
| `Certificate/CoreInequality.lean` | 7.7 | `Comparison`, `Crossing` |
| `Certificate/Certificate.lean`, `LowerBoundRegular.lean` | 7.7 | `Splice`, `CoreInequality`, `LowerBound` |

Every Lean statement of Section 7 is proved, including the certificate property 7.1.2
(Section 7.7); the open items of 7.6 have no Lean statement.
