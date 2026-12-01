# The budget surplus of a rule with the cheapest transfers (package law-surplus)

Setting (`Auctions/Partnership/Law/Basic.lean`): shares `r`, `1 - r`; independent values with
laws `L₀`, `L₁ : ValueLaw` on `[lo₀, hi₀]`, `[lo₁, hi₁]`; a rule `y` is partner `0`'s final share
as a function of the profile. A mechanism is feasible when it is Bayesian incentive compatible,
interim individually rational and ex post budget balanced, with the incentive and participation
constraints **at every value of the two intervals**, including values outside the supports.
`Qᵢ` is the interim slope of partner `i` (`Q₀ s = E[y(s, v₁)] - r`, `Q₁ s = r - E[y(v₀, s)]`),
`Uᵢ` a truthful utility, `G(y)` the gains.

Purpose. A rule is the allocation of a feasible mechanism exactly when it is measurable, its
interim slopes are monotone and one real number, its *surplus*, is nonnegative. The surplus is
concave in the rule. Later packages build feasible mechanisms through this interface only.

## 0. Files

| file | content | open statements |
|---|---|---|
| `Probability/FiniteSupport.lean` | laws with finite support (F1-F7) | 7 |
| `Partnership/Law/SurplusDefs.lean` | definitions, envelope, anchors (D1-D8) | 5 |
| `Partnership/Law/SurplusMix.lean` | mixtures of rules, concavity (M1-M7) | 5 |
| `Partnership/Law/Surplus.lean` | sufficiency and necessity (P1-P8) | 4 |
| `Partnership/Law/GapPrice.lean` | two posted prices with a gap (G1-G7) | 6 |
| `Partnership/Law/SurplusSlater.lean` | positive surplus, almost feasible rules (S1-S6) | 3 |

The six files can be proved independently: every statement is in place, and the statements that
only combine earlier ones (P5, P7, P8, M2, M7, G6, G7, S3, S5, S6, F5 and the short lemmas of
`SurplusDefs.lean`) are already proved from them.

## 1. Definitions (`SurplusDefs.lean`)

    IsInterimMonotone y   :  Q₀, Q₁ are monotone on [lo₀, hi₀], [lo₁, hi₁]
    envelope y i t        =  ∫ u in loᵢ..t, Qᵢ u
    minRent y i           =  E[envelope y i (vᵢ)] - inf of envelope y i over [loᵢ, hiᵢ]
    surplus y             =  G(y) - minRent y 0 - minRent y 1

In an incentive compatible mechanism with the rule `y`, `Uᵢ(t) = Uᵢ(loᵢ) + envelope y i t`. The
least rent is the expected utility when the worst-off type of the interval gets `0`.

**D1 `envelope_lo`, D2 `continuous_envelope`.** `envelope y i loᵢ = 0`; for measurable `y` the
envelope is continuous (a primitive of a bounded measurable function).

**D3 `bddBelow_envelope_image`, `sInf_envelope_le`, `sInf_envelope_nonpos`.** `|Qᵢ| ≤ B`, so the
envelope is bounded on the interval; the infimum is at most each value, and at most `0` (value
at `loᵢ`). No measurability is used.

**D4 `exists_envelope_eq_sInf`.** For measurable `y` the infimum is attained at some `m` of the
interval: a continuous function on a compact nonempty interval.

**D5 `integrable_envelope`.** For measurable `y` the envelope is integrable for `Lᵢ`: it is the
primitive from `loᵢ` of a bounded measurable function and `Lᵢ` is carried by `[loᵢ, hiᵢ]`
(`integrable_primitive_left`).

**D6 `rent_eq_integral_envelope_sub`.** With `rent y m i = E[∫ u in m..vᵢ, Qᵢ u]` of
`Law/Anchored.lean`: `rent y m i = E[envelope y i (vᵢ)] - envelope y i m`, because
`∫ u in m..t = envelope t - envelope m`.

**D7 `rent_le_minRent`, `exists_rent_eq_minRent`.** For measurable `y` and `m` in the interval,
`rent y m i ≤ minRent y i` (D6 and `inf ≤ envelope m`), with equality at the `m` of D4. So the
least rent of a measurable rule is the largest rent over the anchors of the interval.

**D8 `minRent_eq_integral`, `minRent_nonneg`, `surplus_le_gains`.**
`minRent y i = E[envelope y i (vᵢ) - inf]`, the integrand is nonnegative almost surely, so
`minRent ≥ 0` and `surplus ≤ G`.

## 2. Mixtures (`SurplusMix.lean`)

Let `z = θ y + (1 - θ) y'` pointwise, `y`, `y'` measurable.

**M1 `measurable_of_mix`.** `z` is measurable: its real part is, and the inclusion of `[0, 1]`
in the reals is a measurable embedding.

**M2 `q_of_mix`, `interimSlope_of_mix`** (proved). `Qᵢ^z = θ Qᵢ^y + (1 - θ) Qᵢ^{y'}` at every
report: the slope of partner `i` at the share `x` is `± (x - r)`, affine in `x` with weights
that add up to one (`q_of_mix`, pointwise); linearity of the integral, the integrands being
integrable at every report (`Environment.integrable_q_comp_update`).

**M3 `envelope_of_mix`.** The same identity for envelopes, by linearity of the interval
integral.

**M4 `gains_of_mix`.** `G(z) = θ G(y) + (1 - θ) G(y')`: the integrand of the gains is
`(x - r)(v₀ - v₁)`.

**M5 `isInterimMonotone_of_mix`.** For `θ ∈ [0, 1]`, monotone slopes of `y` and `y'` give
monotone slopes of `z` (M2 and nonnegative weights).

**M6 `minRent_mix_le`.** For `θ ∈ [0, 1]`,
`minRent z i ≤ θ minRent y i + (1 - θ) minRent y' i`: the expected envelope is the mixture
(M3, D5), and for `t` in the interval
`envelope z t = θ envelope y t + (1 - θ) envelope y' t ≥ θ inf_y + (1 - θ) inf_{y'}`, so the
infimum for `z` is at least the mixture of the infima.

**M7 `surplus_mix_ge`** (proved from M4, M6).
`θ surplus y + (1 - θ) surplus y' ≤ surplus z`.

## 3. Sufficiency and necessity (`Surplus.lean`)

**P1 `sum_expectedPayment_eq_gains_sub`.** For every mechanism `M`,
`Σᵢ E[paymentᵢ] = G(M.alloc) - E[U₀] - E[U₁]`: `E[Uᵢ] = E[valueᵢ] - E[paymentᵢ]`
(`Mechanism.integral_truthfulUtility`) and the two expected values add up to the gains
(`sum_integral_value`).

**P2 `worstOff`.** The anchored mechanism of `Law/Anchored.lean` with anchor `0`, partner `i`'s
payment being raised by the constant `inf envelope y i - envelope y i 0`.

**P3 `truthfulUtility_worstOff`.** For `t` in the interval,
`Uᵢ(t) = envelope y i t - inf envelope y i`: the anchored utility is
`∫ u in 0..t, Qᵢ = envelope t - envelope 0`, and a constant payment shifts the utility.

**P4 `worstOff_isBIC`, `worstOff_isIR`** (proved). Monotone slopes give incentive compatibility
of the anchored mechanism, which constant shifts preserve; `Uᵢ(t) ≥ 0` by P3 and D3.

**P5 `integral_truthfulUtility_worstOff`, `sum_expectedPayment_worstOff`.**
`E[Uᵢ] = minRent y i` (P3 almost surely, D8), hence by P1 the expected payments sum to
`surplus y`.

**P6 `gains_mem_feasibleGains_of_surplus_nonneg`** (headline; proved from P4, P5). If `y` is
measurable with monotone slopes and `surplus y ≥ 0`, then `G(y)` is a feasible gain: the
mechanism of the worst-off types is incentive compatible and individually rational with
expected payments of nonnegative sum, and the ex ante budget lemma
(`Mechanism.exists_isBIC_isIR_isBudgetBalanced_of_sum_expectedPayment_nonneg`) gives an ex post
balanced mechanism with the same rule.

**P7 `minRent_le_integral_truthfulUtility`.** If `M` is incentive compatible and individually
rational then `minRent M.alloc i ≤ E[Uᵢ]`. Proof: `Uᵢ(t) = Uᵢ(loᵢ) + envelope t` on the interval
(`Mechanism.IsBIC.truthfulUtility_eq_add_integral`); `Uᵢ(t) ≥ 0` for every `t` of the interval
gives `-Uᵢ(loᵢ) ≤ inf envelope`; integrate.

**P8 `sum_expectedPayment_le_surplus`** (proved from P1, P7) **and
`exists_surplus_nonneg_of_mem_feasibleGains`** (headline; proved). For an incentive compatible,
individually rational `M`, `Σᵢ E[paymentᵢ] ≤ surplus M.alloc`. If `M` is also budget balanced the
left side is `0`; its rule is measurable and has monotone slopes
(`Mechanism.IsBIC.monotoneOn_interimSlope`). So every feasible gain is `G(y)` for a measurable
rule with monotone slopes and `surplus y ≥ 0`. `mem_feasibleGains_iff` records both directions.

## 4. Two posted prices with a gap (`GapPrice.lean`)

For `r ∈ [0, 1]` and prices `pL`, `pH`: partner `0` sells the share `r` to partner `1` exactly
when `v₀ ≤ pL` and `v₁ ≥ pH`; partner `0` receives `r pL`, partner `1` pays `r pH`.

**G1 `utility_gapPrice_zero`, `utility_gapPrice_one`.** Ex post utilities: `r (pL - t)` and
`r (t - pH)` when the sale takes place, `0` otherwise.

**G2 `gapPrice_isDSIC`.** Each partner faces a fixed price and trades exactly when trading is
not a loss, so no report does better than the truth, at every profile (cases on the three
comparisons, `r ≥ 0`).

**G3 `gapPrice_isIR`.** Truthful ex post utilities are nonnegative.

**G4 `sum_expectedPayment_gapPrice`.** The payments are constants times the indicator of the
sale, so `Σᵢ E[paymentᵢ] = r (pH - pL) P(v₀ ≤ pL, v₁ ≥ pH)`.

**G5 `prior_lt_pos_of_firstBest_one_pos`.** `firstBest 1 = E[(v₁ - v₀)⁺]`; if it is positive then
`P(v₀ < v₁) > 0`, otherwise the integrand vanishes almost surely.

**G6 `setOf_lt_subset_iUnion_rat`, `exists_rat_prices_of_prior_lt_pos`,
`exists_prices_of_firstBest_one_pos`** (proved; the last one from G5). Then there are `pL < pH`
with `P(v₀ ≤ pL, v₁ ≥ pH) > 0`: the event `v₀ < v₁` is contained in the countable union over
rationals `p < q` of the events `v₀ ≤ p, v₁ ≥ q` (two rationals between `v₀` and `v₁`), so one
of these events is not null; the union is indexed by `p`, by `q` and by the proofs of `p < q`.

**G7 `exists_mechanism_of_firstBest_one_pos`** (proved from G2-G6). For `r ∈ (0, 1]` and
`E[(v₁ - v₀)⁺] > 0` there is an incentive compatible, individually rational mechanism with
`Σᵢ E[paymentᵢ] > 0`.

## 5. Positive surplus and almost feasible rules (`SurplusSlater.lean`)

**S1 `sum_expectedPayment_relabel`.** Exchanging the partners (`Law/Relabel.lean`) permutes the
expected payments, so their sum is unchanged (the swap of coordinates preserves the prior).

**S2 `firstBest_one_pos_or_of_firstBest_pos`.** For `r ∈ (0, 1)`,
`firstBest r = r E[(v₁ - v₀)⁺] + (1 - r) E[(v₀ - v₁)⁺]` with both terms nonnegative; so a
positive first best has `firstBest 1 L₀ L₁ > 0` or `firstBest 1 L₁ L₀ > 0`
(`firstBest 0 L₀ L₁ = firstBest 1 L₁ L₀` by `firstBest_relabel`).

**S3 `exists_mechanism_of_firstBest_pos`, `exists_slater`** (proved from S1, S2, G7, P8). In the
first case use G7; in the second use G7 for the share `1 - r` and the laws `(L₁, L₀)` and
exchange the partners. The rule of the resulting mechanism is measurable, has monotone slopes
and, by P8, surplus at least the positive sum of the expected payments.

**S4 `mix_gains_le_secondBest`.** Let `ys` have surplus `σ > 0` and `y` surplus at least `-δ`,
`δ ≥ 0`, both measurable with monotone slopes, `r ∈ [0, 1]`. With `θ = σ / (δ + σ)` and
`z = θ y + (1 - θ) ys`: by M7, `surplus z ≥ θ (-δ) + (1 - θ) σ = 0`; `z` is measurable with
monotone slopes (M1, M5); by P6 and M4, `θ G(y) + (1 - θ) G(ys) = G(z) ≤ secondBest`.

**S5 `gains_sub_le_secondBest_of_slater`** (proved from S4).
`G(y) - (firstBest - G(ys)) / σ · δ ≤ secondBest`: by S4,
`G(y) ≤ secondBest + (1 - θ)(G(y) - G(ys))` with `1 - θ = δ / (δ + σ)`. The difference
`G(y) - G(ys)` may be negative, so the last term is bounded in two steps:
`(1 - θ)(G(y) - G(ys)) ≤ (1 - θ)(firstBest - G(ys))` because `G(y) ≤ firstBest` and `1 - θ ≥ 0`,
and `(1 - θ)(firstBest - G(ys)) ≤ (δ / σ)(firstBest - G(ys))` because `G(ys) ≤ firstBest` and
`δ / (δ + σ) ≤ δ / σ`.

**S6 `exists_const_sub_le_secondBest`** (headline; proved from S3, S5). For `r ∈ (0, 1)` there
is `C ≥ 0` with `G(y) - C δ ≤ secondBest` for every measurable rule `y` with monotone slopes and
`surplus y ≥ -δ`, `δ ≥ 0`. If the first best is `0` take `C = 0`: `G(y) ≤ firstBest = 0 ≤
secondBest`. Otherwise take `ys` from S3 and `C = (firstBest - G(ys)) / surplus ys`.

## 6. Laws with finite support (`FiniteSupport.lean`)

`L.HasFiniteSupport` means `L.law (↑s)ᶜ = 0` for some finite set `s`.

**F1 `mem_Icc_of_law_singleton_ne_zero`.** A value of positive mass lies in `[lo, hi]`, whose
complement is null.

**F2 `law_eq_sum_dirac`.** If `sᶜ` is null, the law is `Σ_{x ∈ s} law{x} δ_x`: restrict the law
to `s`, a finite disjoint union of singletons.

**F3 `HasFiniteSupport.exists_finset_pos`.** Dropping the points of mass zero, the law is the
sum of its point masses over a finite set of values of positive mass.

**F4 `sum_eq_one_of_law_eq`, `mem_Icc_of_law_eq`.** If `law = Σᵢ wᵢ δ_{aᵢ}` with `w ≥ 0`, the
weights add up to one (total mass), and a point of positive weight lies in `[lo, hi]` (F1).

**F5 `sum_orderEmbOfFin`, `HasFiniteSupport.exists_strictMono`** (proved from F3, F4).
Enumerating the set of F3 in increasing order: `law = Σ_{i < n} wᵢ δ_{aᵢ}` with `a` strictly
increasing in `[lo, hi]`, `w > 0`, `Σ w = 1`. A sum over the increasing enumeration of a finite
set is the sum over the set (`sum_orderEmbOfFin`).

**F6 `hasFiniteSupport_of_law_eq`.** Conversely a finite sum of point masses has finite
support (the set of the points).

**F7 `integral_eq_sum_of_law_eq`.** For `w ≥ 0` and every real function `f`,
`∫ f dL = Σᵢ wᵢ f(aᵢ)`.

## 7. Checks made while writing the statements

Exact rational arithmetic on random discrete laws with step rules, type intervals that may be
larger than the supports (1,500 instances): the surplus of the rule of two posted prices with a
gap is at least the expected payments, in both directions of trade (equal in most instances,
strictly larger in some); the surplus is concave under mixtures of arbitrary step rules; the
mixture of S4 has nonnegative surplus and the inequality of S5 holds with the mixture's gains in
place of the second best.

Remarks on the statements.

* `surplus_mix_ge`, `gains_of_mix`, `interimSlope_of_mix` hold for every real `θ` for which `z`
  is a rule, but only `θ ∈ [0, 1]` is used; concavity needs `θ ∈ [0, 1]`.
* Measurability of the rule is needed wherever the envelope is integrated or its infimum is
  attained; D3 and the definition of the surplus do not need it.
* The constant of S6 depends on the share and the laws only through the first best and one
  fixed rule of positive surplus.
