# Blueprint: the second-best mechanism for bilateral trade

Sources: R. B. Myerson and M. A. Satterthwaite, *Efficient mechanisms for bilateral trading*,
Journal of Economic Theory 29 (1983), Theorems 1 and 2 and the uniform example of Section 4;
K. Chatterjee and W. Samuelson, *Bargaining under incomplete information*, Operations
Research 31 (1983).

Status: every statement below is proved in Lean, with no `sorry`; the headline theorems
(`BT.implementable_iff`, `BT.virtualSurplus_eq`, `BT.gains_le_of_virtualSurplus_eq_zero`,
`BT.gains_le_of_alloc_eq_tradeRule`, `BT.exists_virtualSurplus_tradeRule_eq_zero`,
`BT.exists_secondBest`, `BT.exists_secondBest_of_overlap` and, in 11, `isBayesNash`,
`gains_tradeRule_third`, `gains_le`, `linearMechanism_isSecondBest`) depend only on the three
standard axioms (`AxiomAudit.lean`).  The informal proof of each lemma is also in its
docstring.

The proof uses no integration by parts and no fundamental theorem of calculus for the general
theory: the envelope formula holds at every type by the subgradient sandwich, one exchange of
integrals turns expected utilities into expected information rents, and dominated convergence
with the intermediate value theorem gives the multiplier.

Notation. Lean names are relative to the namespace `Auctions`; `BT.` stands for
`BilateralTrade.`, `VD.` for `ValueDistribution.`, `E.` for `Environment.`, `M.` for
`Mechanism.`.  "Deps" lists the earlier items a proof uses; KP refers to
[krishna-perry.md](krishna-perry.md).

## 0. Setting

- **Types.** `S B : ValueDistribution` (continuous positive density on an interval).  The
  seller's cost `θ 0` has law `S.law` on `[S.lo, S.hi]` (the paper's `[a₁, b₁]`, `F₁`, `f₁`),
  the buyer's value `θ 1` has law `B.law` on `[B.lo, B.hi]` (`[a₂, b₂]`, `F₂`, `f₂`),
  independently.
- **Environment.** `BT.env S B : Environment (Fin 2) unitInterval`: an alternative is a
  probability of trade `x ∈ [0, 1]`, worth `-x * t` to a seller of cost `t` and `x * t` to a
  buyer of value `t`.  A *trade rule* is `p : (Fin 2 → ℝ) → unitInterval`; randomized rules are
  allowed.
- **Mechanisms.** `Mechanism (BT.env S B)` (KP Section 0); `payment i θ` is what agent `i` pays,
  so the seller's payment is minus the seller's revenue.  Incentive compatibility `M.IsBIC`,
  interim individual rationality `M.IsIR` (both at every type of the interval) and ex post
  budget balance `M.IsBudgetBalanced` (`payment 0 θ + payment 1 θ = 0` on the type box) are the
  library's notions, unchanged.
- **Interim trade probabilities and gains.** `BT.sellerTradeProb S B p s`,
  `BT.buyerTradeProb S B p s` (the paper's `p̄₁`, `p̄₂`); `BT.gains S B p = E[(θ 1 - θ 0) p θ]`.
- **Hazard terms and virtual types.** `VD.lowerHazard v = F v / f v` and
  `VD.upperHazard v = (1 - F v) / f v`, with `v` clamped to the interval so that both are
  continuous on `ℝ`.  `VD.virtualCost α v = v + α * lowerHazard v` (the paper's `c₁(v, α)`),
  `VD.virtualValue α v = v - α * upperHazard v` (`c₂(v, α)`).
- **Virtual gains and surplus.** `BT.virtualGain S B α θ = c₂(θ 1, α) - c₁(θ 0, α)
  = (θ 1 - θ 0) - α * BT.informationRent S B θ`; `BT.virtualSurplus S B p
  = E[virtualGain 1 θ * p θ]`.
- **Trade rules `p^α`.** `BT.tradeRule S B α θ = 1` if `c₁(θ 0, α) ≤ c₂(θ 1, α)`, else `0`.
- **Regularity.** `MonotoneOn (S.virtualCost 1) (Icc S.lo S.hi)` and
  `MonotoneOn (B.virtualValue 1) (Icc B.lo B.hi)` (weak monotonicity suffices).

## 1. Analysis and measure theory (`Analysis/MonotonePrimitive.lean`, `MeasureTheory/PrimitiveExpectation.lean`)

1.1 **Monotone functions are interval integrable** between points of an interval on which they
    are monotone, and `Q s (t - s) ≤ ∫_s^t Q ≤ Q t (t - s)` for `s ≤ t`.  Deps: none.
    Lean: `intervalIntegrable_of_monotoneOn`, `mul_sub_le_integral_of_monotoneOn`,
    `integral_le_mul_sub_of_monotoneOn`.

1.2 **The primitive of a monotone function has it as a subgradient selection.**  For `Q`
    monotone on an interval `I`, `c, s, t ∈ I`: `∫_c^s Q + Q s (t - s) ≤ ∫_c^t Q`.  Deps: 1.1.
    Lean: `primitive_add_le_of_monotoneOn`.

1.3 **Envelope formula from the subgradient inequality.**  If `U s + Q s (t - s) ≤ U t` on an
    interval `I`, then `U t = U c + ∫_c^t Q` for all `c, t ∈ I`.  Deps: 1.2, KP 3.5 (the
    subgradient sandwich).  Lean: `eq_add_integral_of_subgradient`.

1.4 **The truncated kernel.**  For `μ` a probability measure on `ℝ` and `Q` measurable with
    `|Q| ≤ C` on `[a, b]`: `(t, s) ↦ 1{s ≤ t} Q s` is integrable for `μ ⊗ Lebesgue|(a, b]`; its
    `s`-integral is `∫_a^t Q` for `t ∈ [a, b]`; its `t`-integral is `Q s μ[s, ∞)`.  Deps: none.
    Lean: `MeasureTheory.intervalIntegrable_of_abs_le`, `MeasureTheory.integrable_prod_ite_le`,
    `MeasureTheory.setIntegral_Ioc_ite_le`, `MeasureTheory.integral_ite_le_eq_mul_measureReal_Ici`.

1.5 **Expectation of a primitive.**  If moreover `μ[a, b] = 1`:
    `∫ (∫_a^t Q) dμ(t) = ∫_a^b Q s μ[s, ∞) ds` and `∫ (∫_t^b Q) dμ(t) = ∫_a^b Q s μ(-∞, s) ds`;
    both primitives are `μ`-integrable.  Atoms are allowed.  Deps: 1.4, Fubini.
    Lean: `MeasureTheory.integrable_primitive_left`, `MeasureTheory.integral_primitive_left`,
    `MeasureTheory.intervalIntegrable_mul_measureReal_Ici`,
    `MeasureTheory.integral_right_eq_sub`, `MeasureTheory.measureReal_Iio_eq_one_sub`,
    `MeasureTheory.integrable_primitive_right`, `MeasureTheory.integral_primitive_right`.

## 2. Probability (`Probability/LawIntegral.lean`, `VirtualType.lean`)

2.1 **Change of variables.**  `∫ g dF.law = ∫_lo^hi g f` for every `g`.  Deps: none.
    Lean: `VD.aemeasurable_ofReal_pdf`, `VD.integral_law`, `VD.integral_uniform_law`.

2.2 **No atoms; tails.**  The law has no atoms; `P(v < s) = F s` and `P(v ≥ s) = 1 - F s` at
    every real `s`; `P(v < x) > 0` for `x > lo` and `P(v > y) > 0` for `y < hi`.  Deps: none.
    Lean: `VD.noAtoms_law`, `VD.law_real_Iio`, `VD.law_real_Ici`, `VD.law_Iio_pos`,
    `VD.law_Ioi_pos`.

2.3 **Hazard terms** are nonnegative and continuous on `ℝ`, equal `F/f` and `(1 - F)/f` on the
    interval, and vanish at `lo`, respectively `hi`.  Deps: none.  Lean: `VD.lowerHazard_of_mem`,
    `VD.upperHazard_of_mem`, `VD.lowerHazard_nonneg`, `VD.upperHazard_nonneg`,
    `VD.lowerHazard_lo`, `VD.upperHazard_hi`, `VD.continuous_lowerHazard`,
    `VD.continuous_upperHazard`.

2.4 **Virtual types** are jointly continuous in `(α, v)`; `v ≤ c₁(v, α)` and `c₂(v, α) ≤ v` for
    `α ≥ 0`; `c(v, α) = (1 - α) v + α c(v, 1)`.  Deps: 2.3.  Lean: `VD.continuous_virtualCost`,
    `VD.continuous_virtualValue`, `VD.le_virtualCost`, `VD.virtualValue_le`,
    `VD.virtualCost_eq_combination`, `VD.virtualValue_eq_combination`.

2.5 **Integrals against the distribution function are expectations of hazard terms.**
    `∫_lo^hi h F = E[h(v) lowerHazard(v)]` and `∫_lo^hi h (1 - F) = E[h(v) upperHazard(v)]`, for
    every `h`.  Deps: 2.1.  Lean: `VD.integral_mul_cdf`, `VD.integral_mul_one_sub_cdf`.

2.6 **Regularity for all `α`.**  If `c₁(·, 1)` is monotone on the interval then `c₁(·, α)` is
    monotone for `α ∈ [0, 1]` and strictly monotone for `α ∈ [0, 1)`; likewise `c₂`.  Deps: 2.4.
    Lean: `VD.monotoneOn_virtualCost`, `VD.strictMonoOn_virtualCost`,
    `VD.monotoneOn_virtualValue`.

## 3. The envelope formula in any environment (`Mechanism/Envelope.lean`)

3.1 **Interim slopes** are measurable in the report (for a measurable rule), uniformly bounded
    and interval integrable.  Deps: KP 1.4.  Lean: `E.measurable_interimSlope`,
    `E.exists_abs_interimSlope_le`, `E.intervalIntegrable_interimSlope`.

3.2 **Necessity.**  If `M` is incentive compatible, every interim slope is monotone on the type
    interval and `U_i(t) = U_i(c) + ∫_c^t slope_i` at every `c, t` of the interval.  Deps: 1.3,
    KP 3.4.  Lean: `M.IsBIC.monotoneOn_interimSlope`, `M.IsBIC.truthfulUtility_eq_add_integral`.

3.3 **Expected utility.**  Under incentive compatibility,
    `E[U_i] = U_i(lo) + ∫ slope_i(s) P(θ_i ≥ s) ds = U_i(hi) - ∫ slope_i(s) P(θ_i < s) ds`.
    Deps: 3.1, 3.2, 1.5.  Lean: `M.IsBIC.integral_truthfulUtility_eq_lo`,
    `M.IsBIC.integral_truthfulUtility_eq_hi`.

3.4 **Envelope payments.**  `E.envelopePayment k i c s` is the interim expected value of type
    `s` minus `∫_c^s slope_i`; it is measurable in `s` and bounded on the interval.  If the
    interim payment of type `t` is `envelopePayment - d`, then `U_i(t) = ∫_c^t slope_i + d`.
    Deps: 3.1.  Lean: `E.measurable_envelopePayment`, `E.exists_abs_interim_value_le`,
    `E.exists_abs_integral_interimSlope_le`, `E.exists_abs_envelopePayment_le`,
    `M.truthfulUtility_eq_interim_sub_interim`, `M.truthfulUtility_eq_of_interim_payment`.

3.5 **Sufficiency.**  If every interim slope is monotone and `U_i(t) = ∫_{c_i}^t slope_i + d_i`
    on the interval, then `M` is incentive compatible.  Deps: 1.2.
    Lean: `M.isBIC_of_truthfulUtility_eq`.

## 4. Bilateral trade: setup and the identity (`BilateralTrade/Basic.lean`, `VirtualSurplus.lean`, `WorstOff.lean`, `Identity.lean`)

4.1 **Setup.**  Values, welfare, the type box, budget balance and interim expectations in
    coordinates: the interim expectation for the seller at `s` is `∫ f(s, v) dB.law(v)`, for the
    buyer `∫ f(v, s) dS.law(v)`.  The interim slopes are `-p̄₁` and `p̄₂`, both `p̄` lie in
    `[0, 1]`, and bounded measurable weights times a trade rule are integrable.  Deps: KP 2.2.
    Lean: `BT.value_zero`, `BT.value_one`, `BT.welfare_eq`, `BT.mem_typeBox_iff`,
    `BT.isBudgetBalanced_iff`, `BT.interim_zero`, `BT.interim_one`, `BT.interimSlope_zero`,
    `BT.interimSlope_one`, `BT.interim_coe_mem_Icc`, `BT.integrable_mul_coe`,
    `BT.exists_abs_sub_le`.

4.2 **Virtual gains.**  `virtualGain α = (θ 1 - θ 0) - α * informationRent`, affine and
    nonincreasing in `α`, jointly continuous, bounded on the type box uniformly in
    `α ∈ [0, 1]`.  Deps: 2.3, 2.4.  Lean: `BT.virtualGain_eq`, `BT.virtualGain_eq_combination`,
    `BT.virtualGain_anti`, `BT.continuous_virtualGain`, `BT.exists_abs_informationRent_le`,
    `BT.exists_abs_virtualGain_le`.

4.3 **The weighted objective.**  `E[virtualGain α * p] = (1 - α) gains p + α virtualSurplus p`,
    and `virtualSurplus p = gains p - E[lowerHazard(θ 0) p] - E[upperHazard(θ 1) p]`.
    The two hazard terms times `p` are integrable.  Deps: 4.1, 4.2.
    Lean: `BT.integral_virtualGain_mul`, `BT.integrable_lowerHazard_mul`,
    `BT.integrable_upperHazard_mul`, `BT.virtualSurplus_eq_gains_sub`.

4.4 **Monotonicity and worst-off types.**  Under incentive compatibility `p̄₁` is nonincreasing,
    `p̄₂` nondecreasing, the highest-cost seller and the lowest-value buyer are worst off, and
    `M.IsIR ↔ 0 ≤ U₀(S.hi) ∧ 0 ≤ U₁(B.lo)`.  Deps: 3.2, KP 3.4.
    Lean: `BT.antitoneOn_sellerTradeProb`, `BT.monotoneOn_buyerTradeProb`,
    `BT.truthfulUtility_zero_hi_le`, `BT.truthfulUtility_one_lo_le`, `BT.isIR_iff`.

4.5 **Expected information rents.**  `E[lowerHazard(θ 0) p] = ∫ p̄₁ F₁` and
    `E[upperHazard(θ 1) p] = ∫ p̄₂ (1 - F₂)`.  Deps: 2.5, tower property (KP 1.3).
    Lean: `BT.integral_lowerHazard_mul`, `BT.integral_upperHazard_mul`.

4.6 **Expected utilities.**  Under incentive compatibility
    `E[U₀] = U₀(S.hi) + E[lowerHazard(θ 0) p]` and `E[U₁] = U₁(B.lo) + E[upperHazard(θ 1) p]`;
    for any mechanism `E[U₀] + E[U₁] = gains p - E[payment 0] - E[payment 1]`.
    Deps: 3.3, 2.2, 4.5.  Lean: `BT.integral_truthfulUtility_zero`,
    `BT.integral_truthfulUtility_one`, `BT.integral_truthfulUtility_add`.

4.7 **The virtual surplus identity** (headline).  For every incentive compatible `M`:
    `U₀(S.hi) + U₁(B.lo) + E[payment 0] + E[payment 1] = virtualSurplus M.alloc`.  Under budget
    balance the payments cancel, the gains are `E[U₀] + E[U₁]`, and with individual rationality
    the virtual surplus is nonnegative.  Deps: 4.3, 4.4, 4.6.  Lean: `BT.virtualSurplus_eq`,
    `BT.virtualSurplus_eq_of_isBudgetBalanced`, `BT.gains_eq_of_isBudgetBalanced`,
    `BT.virtualSurplus_nonneg`.

## 5. Theorem 1: implementable trade rules (`BilateralTrade/EnvelopeMechanism.lean`, `Implementable.lean`)

5.1 **The envelope mechanism.**  Trade rule `p`; the buyer pays the seller
    `g₁(θ 1) - g₀(θ 0) - E[g₁]` with `g₀`, `g₁` the envelope payments based at `S.hi`, `B.lo`.
    Payments are measurable and bounded; the budget balances.  Deps: 3.4.
    Lean: `BT.envelopeMechanism`, `BT.integrable_sellerEnvelope`, `BT.integrable_buyerEnvelope`,
    `BT.measurable_envelopeTransfer`, `BT.exists_abs_envelopeTransfer_le`,
    `BT.isBudgetBalanced_envelopeMechanism`.

5.2 **Its utilities.**  Interim payments are `g₀(s)` and `g₁(s) - (E[g₀] + E[g₁])`, so
    `U₀(t) = ∫_t^{S.hi} p̄₁` and `U₁(t) = ∫_{B.lo}^t p̄₂ + E[g₀] + E[g₁]`.  Deps: 5.1, 3.4, 4.1.
    Lean: `BT.interim_envelopeTransfer_zero`, `BT.interim_envelopeTransfer_one`,
    `BT.truthfulUtility_envelopeMechanism_zero`, `BT.truthfulUtility_envelopeMechanism_one`.

5.3 **Incentive compatibility, worst-off utilities, individual rationality.**  If `p̄₁` is
    nonincreasing and `p̄₂` nondecreasing, the envelope mechanism is incentive compatible,
    `U₀(S.hi) = 0` and `U₁(B.lo) = virtualSurplus p`; it is individually rational when the
    virtual surplus is nonnegative.  Deps: 5.2, 3.5, 4.7, 4.4.
    Lean: `BT.isBIC_envelopeMechanism`, `BT.truthfulUtility_envelopeMechanism_zero_hi`,
    `BT.truthfulUtility_envelopeMechanism_one_lo`, `BT.isIR_envelopeMechanism`,
    `BT.exists_mechanism_of_virtualSurplus_nonneg`.

5.4 **Theorem 1** (headline).  A measurable `p` is the trade rule of an incentive compatible,
    individually rational, budget balanced mechanism iff `p̄₁` is nonincreasing, `p̄₂` is
    nondecreasing and `virtualSurplus p ≥ 0`.  Deps: 4.4, 4.7, 5.3.
    Lean: `BT.implementable_iff`.

## 6. The rules `p^α` and optimality (`BilateralTrade/TradeRule.lean`, `SecondBest.lean`)

6.1 **Measurability.**  The trade set of `p^α` is closed.  `p^0` is the efficient rule.
    Deps: 2.4.  Lean: `BT.isClosed_tradeSet`, `BT.measurable_tradeRule`, `BT.coe_tradeRule`,
    `BT.tradeRule_zero_eq_one_iff`.

6.2 **Pointwise maximization.**  `virtualGain α θ * x ≤ virtualGain α θ * p^α θ` for
    `x ∈ [0, 1]`; the right side is nonnegative; so `virtualSurplus p^1 ≥ 0` and
    `gains p^α ≥ 0` for `α ≥ 0`.  Deps: 4.2.  Lean: `BT.virtualGain_mul_le`,
    `BT.virtualGain_mul_tradeRule_nonneg`, `BT.virtualSurplus_tradeRule_one_nonneg`,
    `BT.gains_tradeRule_nonneg`.

6.3 **Monotonicity in `α`.**  For `α ≤ β`: `p^β ≤ p^α`; if also `β ≤ 1`,
    `virtualSurplus p^α ≤ virtualSurplus p^β`.  Deps: 4.2.  Lean: `BT.tradeRule_anti`,
    `BT.virtualGain_one_mul_tradeRule_mono`, `BT.virtualSurplus_tradeRule_mono`.

6.4 **Lagrangian inequality.**  For `α ∈ [0, 1]` and measurable `p`:
    `(1 - α) gains p + α virtualSurplus p ≤ (1 - α) gains p^α + α virtualSurplus p^α`.
    Deps: 4.3, 6.2.  Lean: `BT.lagrangian_le`.

6.5 **Optimality for `α < 1`.**  If `α ∈ [0, 1)` and `virtualSurplus p^α ≤ 0`, every incentive
    compatible, individually rational, budget balanced `M` has `gains M.alloc ≤ gains p^α`.
    Deps: 6.4, 4.7.  Lean: `BT.gains_le_gains_tradeRule_of_lt_one`.

6.6 **Optimality for `α = 1`.**  Limit of 6.5 along `β ↑ 1`.  Deps: 6.5, 6.3, 7.2.
    Lean: `BT.gains_le_gains_tradeRule_one`.

6.7 **Theorem 2, optimality** (headline).  If `α ∈ [0, 1]` and `virtualSurplus p^α = 0`, then
    `p^α` maximizes expected gains among all incentive compatible, individually rational,
    budget balanced mechanisms.  In the paper's form: a budget balanced incentive compatible
    mechanism whose trade rule is `p^α` on the type box and with `U₀(S.hi) = U₁(B.lo) = 0` is
    optimal (agreement on the type box is agreement almost everywhere, and the identity 4.7
    then gives `virtualSurplus p^α = 0`).  No regularity.
    Deps: 6.5, 6.6, 4.7.  Lean: `BT.gains_le_of_virtualSurplus_eq_zero`,
    `BT.gains_le_of_alloc_eq_tradeRule`.

## 7. Continuity in `α` (`BilateralTrade/Continuity.lean`)

7.1 **Pointwise left continuity.**  For every `θ`, `α ↦ p^α θ` is left continuous.  Deps: 4.2.
    Lean: `BT.continuousWithinAt_tradeRule`.

7.2 **Left continuity of expectations.**  For measurable `g` bounded on the type box,
    `α ↦ E[g p^α]` is left continuous; in particular the gains and the virtual surplus of `p^α`.
    Deps: 7.1, dominated convergence.  Lean: `BT.continuousWithinAt_integral_mul_tradeRule`,
    `BT.continuousWithinAt_gains_tradeRule`, `BT.continuousWithinAt_virtualSurplus_tradeRule`.

7.3 **Ties are null.**  If `c₁(·, 1)` is monotone and `α ∈ [0, 1)`, level sets of `c₁(·, α)`
    are `S.law`-null and the tie set `{virtualGain α = 0}` has probability zero.
    Deps: 2.6, 2.2, 4.1, tower property.  Lean: `BT.law_virtualCost_eq`,
    `BT.interim_indicator_tieSet`, `BT.prior_tieSet`.

7.4 **Continuity.**  Off the tie set `α ↦ p^α θ` is continuous at `α₀`; hence under seller
    regularity `α ↦ E[g p^α]` is continuous at every `α₀ ∈ [0, 1)` and
    `α ↦ virtualSurplus p^α` is continuous on `[0, 1]`.  Deps: 7.2, 7.3, dominated convergence.
    Lean: `BT.continuousAt_tradeRule`, `BT.continuousAt_integral_mul_tradeRule`,
    `BT.continuousOn_virtualSurplus_tradeRule`.

## 8. The pivot mechanism and existence (`BilateralTrade/Pivot.lean`, `Existence.lean`)

8.1 **Pivot mechanism.**  Efficient trade; under trade the buyer pays `max (θ 0) B.lo` and the
    seller receives `min (θ 1) S.hi`.  Truthful reporting is dominant; `U₀(S.hi) = U₁(B.lo) = 0`;
    if `B.lo ≤ S.hi` the payments sum to at most zero on the type box.  Deps: 6.1.
    Lean: `BT.pivotMechanism`, `BT.measurable_pivotTransfer`, `BT.exists_abs_pivotTransfer_le`,
    `BT.utility_pivotMechanism_zero`, `BT.utility_pivotMechanism_one`,
    `BT.utility_pivotMechanism_zero_update_le`, `BT.utility_pivotMechanism_one_update_le`,
    `BT.isDSIC_pivotMechanism`, `BT.truthfulUtility_pivotMechanism_zero_hi`,
    `BT.truthfulUtility_pivotMechanism_one_lo`, `BT.pivotTransfer_add_nonpos`.

8.2 **The efficient rule runs a deficit.**  `virtualSurplus p^0` is the expected budget surplus
    of the pivot mechanism, hence `≤ 0` when `B.lo ≤ S.hi`.  Deps: 8.1, 4.7.
    Lean: `BT.virtualSurplus_tradeRule_zero_eq`, `BT.virtualSurplus_tradeRule_zero_nonpos`.

8.3 **Existence of the multiplier** (headline).  If `c₁(·, 1)` is monotone and `B.lo ≤ S.hi`,
    some `α ∈ [0, 1]` has `virtualSurplus p^α = 0`.  Deps: 7.4, 8.2, 6.2, intermediate value
    theorem.  Lean: `BT.exists_virtualSurplus_tradeRule_eq_zero`.

8.4 **`p^α` is implementable under regularity.**  Monotone virtual types make `p^α` monotone in
    each report, hence `p̄₁` nonincreasing and `p̄₂` nondecreasing.  Deps: 2.6, 4.1, 5.3.
    Lean: `BT.tradeRule_anti_seller`, `BT.tradeRule_mono_buyer`,
    `BT.antitoneOn_sellerTradeProb_tradeRule`, `BT.monotoneOn_buyerTradeProb_tradeRule`,
    `BT.exists_mechanism_alloc_eq_tradeRule`.

8.5 **Theorem 2** (headline).  Under regularity and `B.lo ≤ S.hi` there are `α ∈ [0, 1]` and an
    incentive compatible, individually rational, budget balanced mechanism with trade rule
    `p^α` and `U₀(S.hi) = U₁(B.lo) = 0` that maximizes expected gains among all such mechanisms.
    Deps: 8.3, 8.4, 6.7.  Lean: `BT.exists_secondBest`.

## 9. Overlapping supports (`BilateralTrade/Overlap.lean`)

9.1 **Corner rectangles.**  `P(θ 0 < x, θ 1 > y) > 0` for `x > S.lo`, `y < B.hi`; a function
    that is nonnegative on the type box and positive on such a rectangle has positive
    expectation.  Deps: 2.2.  Lean: `BT.prior_corner_pos`, `BT.integral_pos_of_pos_on_corner`.

9.2 **Strict signs.**  If `S.lo < B.hi` then `virtualSurplus p^1 > 0`; if moreover
    `B.lo < S.hi` then `virtualSurplus p^0 < 0`.  For the first, `c₁(·, 1)` is below any level
    above `S.lo` just above `S.lo`, and `c₂(·, 1)` is above any level below `B.hi` just below
    `B.hi` (continuity), so the virtual gain is positive near the corner `(S.lo, B.hi)`.
    Deps: 9.1, 2.4, 4.2, 8.1, 8.2.  Lean: `VD.exists_gt_forall_virtualCost_lt`,
    `VD.exists_lt_forall_lt_virtualValue`, `BT.exists_corner_virtualGain_pos`,
    `BT.virtualSurplus_tradeRule_one_pos`,
    `BT.pivotTransfer_add_neg`, `BT.virtualSurplus_tradeRule_zero_neg`.

9.3 **Interior multiplier** (headline).  Under regularity and overlap, 8.3 and 8.5 hold with
    `0 < α < 1`.  Deps: 8.3, 8.5, 9.2.
    Lean: `BT.exists_virtualSurplus_tradeRule_eq_zero_of_overlap`,
    `BT.exists_secondBest_of_overlap`.

## 10. The double auction (`BilateralTrade/DoubleAuction.lean`)

Names in this section are relative to `BT.DoubleAuction`.

10.1 **Definitions.**  Ask `s`, bid `b`; trade at price `(s + b) / 2` iff `s ≤ b` (ties trade;
     with continuous types and strictly increasing strategies the tie rule does not matter).
     `sellerPayoff`, `buyerPayoff`; `IsBayesNash S B σ₁ σ₂` (no type gains from any real
     deviation); `IsAdmissible` (measurable, bounded on the intervals); the induced direct
     `mechanism`.  Deps: 4.1.  Lean: `measurable_alloc`, `measurable_transfer`,
     `exists_abs_transfer_le`, `isBudgetBalanced_mechanism`.

10.2 **Reports are bids.**  The interim utility of type `t` reporting `r` is the expected payoff
     of type `t` bidding as type `r`.  Deps: 10.1, 4.1.  Lean: `utility_mechanism_zero`,
     `utility_mechanism_one`, `interimUtility_mechanism_zero`, `interimUtility_mechanism_one`.

10.3 **Equilibrium gives a feasible mechanism.**  The mechanism induced by a Bayesian Nash
     equilibrium in admissible strategies is incentive compatible and, because each agent can
     avoid trade by an extreme bid, individually rational.  Deps: 10.2.
     Lean: `IsBayesNash.isBIC`, `exists_integral_sellerPayoff_eq_zero`,
     `exists_integral_buyerPayoff_eq_zero`, `IsBayesNash.isIR`.

## 11. Uniform types (`Examples/UniformBilateralTrade.lean`, `UniformLinearStrategies.lean`, `UniformBuyerBestResponse.lean`, `UniformSellerBestResponse.lean`, `UniformDoubleAuction.lean`)

Names in this section are relative to `BT.Uniform`; `U` is the uniform distribution on `[0, 1]`.

11.1 **Virtual types.**  `c₁(v, α) = (1 + α) v`, `c₂(v, α) = (1 + α) v - α` on `[0, 1]`; both
     monotone; `p^{1/3}` trades iff `θ 1 - θ 0 ≥ 1/4` on the type box.  The hypotheses of
     5.4 and 9.3 hold.  Deps: 2.3.  Lean: `lowerHazard_eq`, `upperHazard_eq`, `virtualCost_eq`,
     `virtualValue_eq`, `monotoneOn_virtualCost`, `monotoneOn_virtualValue`,
     `tradeRule_third_eq_one_iff`.

11.2 **Linear strategies.**  `ask v = 2v/3 + 1/4`, `bid v = 2v/3 + 1/12`;
     `ask v ≤ bid w ↔ v + 1/4 ≤ w`; admissible; truncation of integrals over `0..1`.
     Deps: none.  Lean: `ask_le_bid_iff`, `isAdmissible`, `integral_ite_le`, `integral_ite_ge`.

11.3 **Buyer's best response.**  Against `ask`, a bid `b` of a buyer of value `v` earns `0` if
     `b < 1/4`; `z (v - 1/4) - z²/2` with `z = 3(b - 1/4)/2` if `1/4 ≤ b ≤ 11/12`;
     `v - b/2 - 7/24` if `b > 11/12`.  This is at most `max(v - 1/4, 0)²/2`, with equality at
     `bid v`.  Deps: 11.2, 2.1.  Lean: `integral_buyerPayoff_of_lt`,
     `integral_buyerPayoff_of_mem`, `integral_buyerPayoff_of_gt`, `integral_buyerPayoff_le`,
     `integral_buyerPayoff_bid`.

11.4 **Seller's best response.**  Against `bid`, an ask `s` of a seller of cost `v` earns `0` if
     `s > 3/4`; `(1 - y)(y/2 + 1/4 - v)` with `y = 3(s - 1/12)/2` if `1/12 ≤ s ≤ 3/4`;
     `s/2 + 5/24 - v` if `s < 1/12`.  This is at most `max(3/4 - v, 0)²/2`, with equality at
     `ask v`.  Deps: 11.2, 2.1.  Lean: `integral_sellerPayoff_of_gt`,
     `integral_sellerPayoff_of_mem`, `integral_sellerPayoff_of_lt`, `integral_sellerPayoff_le`,
     `integral_sellerPayoff_ask`.

11.5 **Equilibrium** (headline).  `ask`, `bid` are a Bayesian Nash equilibrium.  Deps: 11.3,
     11.4.  Lean: `isBayesNash`.

11.6 **The induced mechanism.**  It is incentive compatible, individually rational and budget
     balanced; its trade rule is `p^{1/3}` on the type box; `U₀(v) = max(3/4 - v, 0)²/2` and
     `U₁(v) = max(v - 1/4, 0)²/2`.  Deps: 11.5, 10.3, 11.1.  Lean: `linearMechanism`,
     `isBIC_linearMechanism`, `isIR_linearMechanism`, `isBudgetBalanced_linearMechanism`,
     `alloc_linearMechanism`, `truthfulUtility_linearMechanism_zero`,
     `truthfulUtility_linearMechanism_one`.

11.7 **Zero virtual surplus and gains `9/64`** (headlines).  `virtualSurplus p^{1/3} = 0`
     because `U₀(1) = U₁(0) = 0` (4.7); `gains p^{1/3} = E[U₀] + E[U₁] = 2 · 9/128 = 9/64`; so by
     6.7 every incentive compatible, individually rational, budget balanced mechanism has gains
     at most `9/64`, and the linear equilibrium attains it.  Deps: 11.6, 4.7, 6.7.
     Lean: `virtualSurplus_tradeRule_third`, `integral_max_sub_sq`, `integral_max_sub_sq'`,
     `gains_linearMechanism`, `gains_tradeRule_third`, `gains_le`,
     `linearMechanism_isSecondBest`.

## Notes on the formalization

- **Every type.**  Incentive compatibility and individual rationality hold at every type of the
  interval, and the envelope formula 3.2 is proved at every type, not almost every type.
- **Budget balance** is ex post (the seller receives what the buyer pays at every profile of
  the type box), as in the paper.
- **Randomized rules.**  The mechanisms compared in 6.7, 8.5 and 11.7 may trade with any
  probability in `[0, 1]`.
- **Theorem 2 without regularity.**  Optimality (6.7) needs no monotonicity of virtual types;
  regularity is used only for continuity in `α` (seller's side, 7.3) and for implementability
  of `p^α` (8.4).
- **Overlap.**  Existence (8.3, 8.5) is proved under `B.lo ≤ S.hi`, which is weaker than
  overlap of the open intervals; then `α = 0` is possible (for instance when the intervals
  only touch).  Under overlap `0 < α < 1` (9.3).  If `S.hi < B.lo` the pivot mechanism runs a
  surplus, the efficient rule is implementable and no multiplier in `[0, 1]` exists.
- **Virtual types off the interval.**  The density of a `ValueDistribution` is arbitrary off
  the interval, so the hazard terms are defined by clamping; only their values on the interval
  matter.
- **Deliberate generalizations of Theorem 2.**  Compared with the paper: optimality (6.7)
  assumes neither regularity nor implementability of `p^α`; existence of the multiplier (8.3)
  assumes only the seller's regularity and `B.lo ≤ S.hi`; under overlap the multiplier lies in
  the open interval `(0, 1)` (9.3), which is sharper than the paper's `(0, 1]`.  The meaning of
  the theorem is unchanged.
- **The degenerate case `B.hi ≤ S.lo`** (no value above any cost) is not covered by 9.3: trade
  never gains anything, `p^α` trades with probability zero and its virtual surplus is zero for
  every `α ≥ 0`.  Then `B.lo ≤ S.hi` holds, so 8.3 and 8.5 still apply.
- **Direct mechanisms.**  Optimality (6.7, 8.5, 9.3, 11.7) is among direct incentive compatible,
  individually rational, budget balanced mechanisms, as in the paper's Theorem 2.  The paper's
  remark that the linear equilibrium is best among the equilibria of all bargaining games rests
  on the revelation principle, which is formalized here only for the double auction (10.3).
- **Equilibrium of the double auction.**  `IsBayesNash` compares Bochner integrals, which are
  genuine expectations only for admissible strategies; it is always used together with
  `IsAdmissible`.
- **The number `9/64`** is computed in 11.7; the paper's example gives `α = 1/3` and the
  threshold `1/4`.  The first-best gains `1/6` for uniform types, and the ratio `27/32` of the
  second best to them, are stated in `Auctions/Examples/UniformFirstBest.lean`
  (`Uniform.gains_tradeRule_zero`, `Uniform.gains_le_one_sixth`,
  `Uniform.gains_linearMechanism_div`, `Uniform.gains_le_mul_firstBest`; blueprint
  `findings.md`, 4.1).
- **Uniqueness** of the optimal mechanism is not claimed.
- **The pivot mechanism** replaces the paper's computation of the deficit of the efficient rule;
  8.2 with 9.2 also gives the paper's impossibility of ex post efficient trade under overlap,
  which is not stated separately here.
