# Finite instances and value laws with finite support (package finite-bridge)

Setting. A finite instance `I` (`Auctions/Partnership/Finite/Model.lean`) has values
`a_0 < … < a_{n-1}` with probabilities `p_i > 0` for partner `0` and values `b_0 < … < b_{m-1}`
with probabilities `q_j > 0` for partner `1`. A rule is a matrix `y_ij ∈ [0, 1]` (partner `0`'s
final share), with interim net shares `X_i = Σ_j q_j y_ij - 1/2` and `X'_j = 1/2 - Σ_i p_i y_ij`.
A triple `(y, u₀, u₁)` is feasible when `u₀, u₁ ≥ 0`, the incentive constraints
`u_{i'} + X_{i'} (a_i - a_{i'}) ≤ u_i` hold between every pair of types of each side, and
`Σ p_i u₀_i + Σ q_j u₁_j ≤ G(y)` (ex ante budget). Incentive compatibility and individual
rationality are imposed **at the types only**.

The setting of `Auctions/Partnership/Law/Basic.lean` takes two value laws `L₀`, `L₁` on intervals
`[lo₀, hi₀]`, `[lo₁, hi₁]` and imposes the constraints **at every value of the two intervals**.
Package law-surplus (`sharp-law-surplus.md`) reduces feasibility there to three conditions on a
measurable rule: monotone interim slopes on the intervals, and a nonnegative surplus
`G - minRent₀ - minRent₁`, where `minRent_i = E[envelope_i] - inf envelope_i` and
`envelope_i(t) = ∫_{lo_i}^t Q_i`.

Result. If `L₀ = Σ p_i δ_{a_i}` and `L₁ = Σ q_j δ_{b_j}` (on any intervals that carry them), then
`SB(I) ≤ SB_{1/2}(L₀, L₁)` and `FB_{1/2}(L₀, L₁) = FB(I)`; and every pair of laws with finite
support is of this form.

Idea. A feasible triple of `I` is extended to all real values. A value between two consecutive
types gets the mixture of the two neighbouring rows whose net share is the slope of the
utilities between the two types; then the envelope is the linear interpolation of the
utilities. A value below the lowest type gets the lowest row if its net share is `≤ 0` and the
constant rule `1/2` otherwise; a value above the highest type gets the highest row if its net
share is `≥ 0` and the constant rule `1/2` otherwise; then the envelope does not go below its
values at the types. Values outside the supports have probability zero, so gains, interim
quantities at the types and the budget are unchanged.

## 0. Files

| file | content | open statements |
|---|---|---|
| `Partnership/Sharp/BridgeWeights.lean` | definitions; slope of the utilities; position of a value (W1-W8) | 8 |
| `Partnership/Sharp/BridgeRows.lean` | the row weights in the four positions (R1-R8) | 7 |
| `Partnership/Sharp/BridgeSlope.lean` | the net share of the mixture is a nondecreasing step function (S1-S8) | 5 |
| `Partnership/Sharp/BridgeEnvelope.lean` | integrals of the step function (E1-E9) | 8 |
| `Partnership/Sharp/BridgeRule.lean` | the extended rule, gains, first best, interim slopes (B1-B10) | 8 |
| `Partnership/Sharp/FiniteBridge.lean` | least rents, surplus, the two headline statements (H1-H7) | 4 |

Each file uses only the statements of the files above it, so the six files can be proved
independently. The statements that only combine earlier ones (W1, S2, S3, S8 with S8a, E2, E9,
B1, B3, the second half of B4, H4, H5, H6, H7) are already proved from them, and so is R2 with
its two halves R2a and R2b.

## 1. One side: definitions (`BridgeWeights.lean`)

One side has values `v_0 < … < v_{N-1}`, net shares `X` and utilities `u` with the incentive
constraints (IC) `u_{i'} + X_{i'} (v_i - v_{i'}) ≤ u_i` for all `i, i'`. Sequences are extended
by zero outside `0..N-1` (`ext`).

    chordSlope v u h   = (u_{h+1} - u_h) / (v_{h+1} - v_h)                 (s_h)
    mixWeight v X u h  = (s_h - X_h) / (X_{h+1} - X_h)                      (λ_h; 0 if X_h = X_{h+1})
    rowWeight v X u t i = [t = v_i] + [v_i < t < v_{i+1}] (1 - λ_i) + [v_{i-1} < t < v_i] λ_{i-1}
                          + [i = 0, t < v_0, X_0 ≤ 0] + [i = N-1, t > v_{N-1}, X_{N-1} ≥ 0]
    bridgeSlope v X u t = Σ_i rowWeight v X u t i · X_i

**W1 `ext_lt_apply_iff`, `apply_lt_ext_iff`** (proved). `ext v h < v_i ⟺ h < i` and
`v_i < ext v h ⟺ i < h` for `h < N`: `v` is strictly increasing.

**W2 `exists_position`.** For `N > 0` and every real `t`: `t < v_0`, or `v_{N-1} < t`, or
`t = v_j` for some `j`, or `v_h < t < v_{h+1}` for some `h` with `h + 1 < N`. Proof: if
`v_0 ≤ t ≤ v_{N-1}`, take the largest `j` with `v_j ≤ t`; either `v_j = t`, or `v_j < t`, and
then `j` is not the last type and `t < v_{j+1}` by maximality.

**W3 `monotone_of_ic`.** IC implies that `X` is nondecreasing. Proof: for `i < i'` add the two
constraints of the pair: `(X_i - X_{i'}) (v_{i'} - v_i) ≤ 0`.

**W4 `chordSlope_mul`.** `s_h (v_{h+1} - v_h) = u_{h+1} - u_h` for `h + 1 < N` (the denominator
is positive).

**W5 `chordSlope_mem`.** `X_h ≤ s_h ≤ X_{h+1}` for `h + 1 < N`. Proof: the two constraints of
the pair `(h, h+1)` read `X_h d ≤ u_{h+1} - u_h ≤ X_{h+1} d` with `d = v_{h+1} - v_h > 0`.

**W6 `mixWeight_mem`.** `0 ≤ λ_h ≤ 1`. Proof: W5; numerator between `0` and the denominator
(when the denominator is `0` the quotient is `0`).

**W7 `mixWeight_combo`.** `(1 - λ_h) X_h + λ_h X_{h+1} = s_h`. Proof: if `X_h = X_{h+1}` then
`s_h = X_h` by W5 and `λ_h = 0`; otherwise clear the denominator.

**W8 `rowWeight_nonneg`, `measurable_rowWeight`.** Each of the five terms of `rowWeight` is
nonnegative (W6 for the two mixed terms), and each is a constant times the indicator of a
singleton or of an interval, hence measurable in `t`.

## 2. One side: the four positions (`BridgeRows.lean`)

`v` strictly increasing. The five indicators exclude each other.

**R1 `rowWeight_atom`.** `rowWeight (v_j) i = [i = j]`.

**R2 `rowWeight_gap`** (proved). For `v_h < t < v_{h+1}`: `rowWeight t i` is `1 - λ_h` at
`i = h`, `λ_h` at `i = h + 1`, and `0` elsewhere. It is split into two halves:

- **R2a `rowWeight_gap_of_le`** (proved). For `i ≤ h`: `v_i ≤ v_h < t`, so only the second
  indicator can be nonzero, and it is nonzero exactly when `i = h` (for `i < h`,
  `v_{i+1} ≤ v_h < t`); the weight is `1 - λ_h` if `i = h` and `0` otherwise.
- **R2b `rowWeight_gap_of_ge`** (proved). For `i ≥ h + 1`: `t < v_{h+1} ≤ v_i`, so only the
  third indicator can be nonzero, and it is nonzero exactly when `i = h + 1` (for `i > h + 1`,
  `t < v_{h+1} ≤ v_{i-1}`); the weight is `λ_h` if `i = h + 1` and `0` otherwise.

R2 follows, since every `i` has `i ≤ h` or `i ≥ h + 1`.

**R3 `rowWeight_below`.** For `t < v_0`: `rowWeight t i = [i = 0 and X_0 ≤ 0]`.

**R4 `rowWeight_above`.** For `t > v_{N-1}`: `rowWeight t i = [i = N-1 and X_{N-1} ≥ 0]`.

Proofs of R1, R3, R4: compare `t` with each `v_i` by W1; exactly the stated indicator survives.

**R5-R8 `sum_rowWeight_mul_atom`, `_gap`, `_below`, `_above`.** For every function `f` of the
type, `Σ_i rowWeight t i · f_i` is: `f_j` at `t = v_j`; `(1 - λ_h) f_h + λ_h f_{h+1}` for
`v_h < t < v_{h+1}`; `f_0` if `X_0 ≤ 0` and `0` otherwise for `t < v_0`; `f_{N-1}` if
`X_{N-1} ≥ 0` and `0` otherwise for `t > v_{N-1}`. Proofs: R1-R4 and the sum of an indicator
of one index.

## 3. One side: the step function (`BridgeSlope.lean`)

**S1 `sum_rowWeight_le_one`.** `Σ_i rowWeight t i ≤ 1`. Proof: W2 and R5-R8 with `f = 1`: the
sum is `1` at a type and strictly between two types, and `0` or `1` outside.

**S2 `bridgeSlope_atom`** (proved). `bridgeSlope (v_j) = X_j` (R5 with `f = X`).

**S3 `bridgeSlope_gap`** (proved). Under IC, `bridgeSlope t = s_h` for `v_h < t < v_{h+1}`
(R6 with `f = X`, and W7).

**S4 `bridgeSlope_below`, S5 `bridgeSlope_above`.** `bridgeSlope t = min(X_0, 0)` for
`t < v_0` and `max(X_{N-1}, 0)` for `t > v_{N-1}` (R7, R8 with `f = X`).

**S6 `le_bridgeSlope_of_le`.** Under IC, `v_i ≤ t` implies `X_i ≤ bridgeSlope t`. Proof: W2.
At a type `v_j`: `i ≤ j` and W3. Between `h` and `h + 1`: `i ≤ h`, so
`X_i ≤ X_h ≤ s_h` (W3, W5). Above the highest type: `X_i ≤ X_{N-1} ≤ max(X_{N-1}, 0)`. Below
the lowest type: impossible.

**S7 `bridgeSlope_le_of_le`.** Under IC, `t ≤ v_i` implies `bridgeSlope t ≤ X_i`. Mirror image
of S6.

**S8a `bridgeSlope_eq_of_forall_notMem_Icc`** (proved). Under IC, if `s ≤ t` and no type lies
in `[s, t]`, then `bridgeSlope s = bridgeSlope t`. Proof: take the position of `s` (W2). Below
the lowest type: `t < v_0` too (else `v_0` lies in `[s, t]`), and both values are
`min(X_0, 0)` (S4). Above the highest type: so is `t`, and both values are `max(X_{N-1}, 0)`
(S5). At a type: that type lies in `[s, t]`, impossible. Strictly between `h` and `h + 1`:
`t < v_{h+1}` too (else `v_{h+1}` lies in `[s, t]`), and both values are `s_h` (S3). With no
type at all both values are empty sums.

**S8 `monotone_bridgeSlope`** (proved). Under IC, `bridgeSlope` is nondecreasing on the real
line. Proof: let `s ≤ t`. If a type lies in `[s, t]`, S7 and S6 give
`bridgeSlope s ≤ X_i ≤ bridgeSlope t`. Otherwise S8a gives equality.

## 4. One side: integrals (`BridgeEnvelope.lean`)

Write `ξ = bridgeSlope v X u`.

**E1 `intervalIntegral_eq_of_eqOn_Ioo`.** If `f = c` on the open interval `(s, t)`, `s ≤ t`,
then `∫_s^t f = c (t - s)` (the endpoints have measure zero; no measurability needed).

**E2 `intervalIntegrable_bridgeSlope`** (proved). Under IC, `ξ` is interval integrable: it is
monotone (S8).

**E3 `integral_bridgeSlope_gap`.** For `v_h ≤ s ≤ t ≤ v_{h+1}`: `∫_s^t ξ = s_h (t - s)` (E1,
S3).

**E4 `integral_bridgeSlope_below`, E5 `integral_bridgeSlope_above`.** For `s ≤ t ≤ v_0`:
`∫_s^t ξ = min(X_0, 0) (t - s)`; for `v_{N-1} ≤ s ≤ t`: `∫_s^t ξ = max(X_{N-1}, 0) (t - s)`
(E1, S4, S5).

**E6 `integral_bridgeSlope_succ`.** `∫_{v_h}^{v_{h+1}} ξ = u_{h+1} - u_h` (E3, W4).

**E7 `integral_bridgeSlope_atoms`.** `∫_{v_i}^{v_j} ξ = u_j - u_i` for all types `i, j`. Proof:
by induction, `∫_{v_0}^{v_k} ξ = u_k - u_0` (E6 and additivity over adjacent intervals, E2);
subtract.

**E8 `integral_bridgeSlope_gap_le`, `exists_integral_bridgeSlope_le`.** Let `u ≥ 0`. For
`v_h ≤ t ≤ v_{h+1}`: `∫_t^{v_{h+1}} ξ = s_h (v_{h+1} - t) ≤ u_{h+1}`; indeed if `s_h ≤ 0` the
left side is `≤ 0`, and if `s_h ≥ 0` it is at most `s_h (v_{h+1} - v_h) = u_{h+1} - u_h`.
Consequently for every real `t` there is a type `j` with `∫_t^{v_j} ξ ≤ u_j`: by W2, `j = 0` if
`t < v_0` (the integral is `min(X_0, 0)(v_0 - t) ≤ 0`, E4), `j = N - 1` if `t > v_{N-1}` (the
integral is `-max(X_{N-1}, 0)(t - v_{N-1}) ≤ 0`, E5), `j` itself if `t = v_j`, and `j = h + 1`
if `v_h < t < v_{h+1}`.

**E9 `integral_bridgeSlope_le`** (proved). For `u ≥ 0` under IC, every real `t` and every type
`i`: `∫_t^{v_i} ξ ≤ u_i`. Proof: with the type `j` of E8,
`∫_t^{v_i} = ∫_t^{v_j} + ∫_{v_j}^{v_i} ≤ u_j + (u_i - u_j)` (E2, E7).

In words: a primitive of `ξ`, shifted so that its least value is `0`, is at most `u` at every
type.

## 5. The extended rule (`BridgeRule.lean`)

For an instance `I`, a rule `y` and utilities `u₀`, `u₁`, let `α(t) = rowWeight a X u₀ t` and
`β(s) = rowWeight b X' u₁ s`, and

    bridgeShare (t, s) = 1/2 + Σ_i Σ_j α_i(t) β_j(s) (y_ij - 1/2),

`bridgeRule` being its projection to `[0, 1]`.

**B1 `measurable_bridgeShare`, `measurable_bridgeRule`** (proved). A finite sum of products of
measurable functions of one coordinate (W8); the projection to `[0, 1]` is continuous.

**B2 `bridgeShare_row`, `bridgeShare_col`.** `bridgeShare (t, b_j) = 1/2 + Σ_i α_i(t)(y_ij -
1/2)` and `bridgeShare (a_i, s) = 1/2 + Σ_j β_j(s)(y_ij - 1/2)` (R5 on the other side).

**B3 `bridgeShare_atom`** (proved). `bridgeShare (a_i, b_j) = y_ij` (B2 and R5).

**B4 `bridgeShare_mem`, `coe_bridgeRule`** (the second proved from the first). For a feasible
triple `bridgeShare ∈ [0, 1]`, so the projection changes nothing. Proof:
`|Σ Σ α_i β_j (y_ij - 1/2)| ≤ (Σ α_i)(Σ β_j)/2 ≤ 1/2` by W8 and S1.

Now let `L₀ = Σ p_i δ_{a_i}` and `L₁ = Σ q_j δ_{b_j}`.

**B5 `integral_prior_eq_sum`.** For measurable integrable `f`,
`∫ f d(L₀ ⊗ L₁) = Σ_i Σ_j p_i q_j f(a_i, b_j)`. Proof: integrate the second coordinate first
(`integral_interim`, `LawTwoPartner.interim_zero`); each integral against a finite sum of point
masses is a finite sum (`ValueLaw.integral_eq_sum_of_law_eq`).

**B6 `firstBest_eq_fb`.** `FB_{1/2}(L₀, L₁) = FB(I)`. Proof: B5 and
`max(a, b) - (a + b)/2 = |a - b|/2`.

**B7 `gains_bridgeRule`.** For a feasible triple the gains of the extended rule under
`(L₀, L₁)` are `G(y)`. Proof: B5, B4, B3.

**B8 `interimSlope_bridgeRule_zero`.** For a feasible triple and every real `t`, partner `0`'s
interim slope of the extended rule at `t` is `bridgeSlope a X u₀ t`. Proof: the interim slope
is `Σ_j q_j (bridgeShare(t, b_j) - 1/2)` (`LawTwoPartner.interim_zero`, B4)
`= Σ_j q_j Σ_i α_i(t)(y_ij - 1/2)` (B2) `= Σ_i α_i(t) X_i`, because `Σ_j q_j = 1`.

**B9 `interimSlope_bridgeRule_one`.** The same for partner `1`: the interim slope at `s` is
`Σ_i p_i (1/2 - bridgeShare(a_i, s)) = Σ_j β_j(s) X'_j = bridgeSlope b X' u₁ s`.

## 6. Least rents and the headline statements (`FiniteBridge.lean`)

**H1 `LawTwoPartner.minRent_le_sum_of_law_eq`.** Let the law of partner `i` be
`Σ_k w_k δ_{v_k}` with `w ≥ 0`, let `y` be measurable, and suppose `∫_t^{v_k} Q_i ≤ u_k` for
every real `t` and every `k`. Then `minRent_i ≤ Σ_k w_k u_k`. Proof: let `m` be a worst-off type
(a minimizer of the envelope on the interval). Then
`minRent_i = Σ_k w_k envelope(v_k) - envelope(m) = Σ_k w_k ∫_m^{v_k} Q_i` since `Σ w_k = 1`,
and each integral is at most `u_k`.

**H2 `isInterimMonotone_bridgeRule`.** For a feasible triple the extended rule is interim
monotone (B8, B9, S8).

**H3 `minRent_bridgeRule_zero_le`, `minRent_bridgeRule_one_le`.** For a feasible triple,
`minRent₀ ≤ Σ p_i u₀_i` and `minRent₁ ≤ Σ q_j u₁_j` (H1, B8, B9, E9).

**H4 `surplus_bridgeRule_nonneg`** (proved). `surplus = G(y) - minRent₀ - minRent₁ ≥ G(y) - Σ
p_i u₀_i - Σ q_j u₁_j ≥ 0` (B7, H3, the budget constraint of the triple).

**H5 `gains_mem_feasibleGains_of_law`** (proved). `G(y)` is the gains of a Bayesian incentive
compatible, interim individually rational, ex post budget balanced mechanism for `(L₀, L₁)` at
equal shares (B1, H2, H4 and `LawTwoPartner.gains_mem_feasibleGains_of_surplus_nonneg`).

**H6 `FinPartnership.Instance.secondBest_le_of_law`** (headline; proved from H5 and B6).
`SB(I) ≤ SB_{1/2}(L₀, L₁)` and `FB_{1/2}(L₀, L₁) = FB(I)`: the supremum of the feasible gains
of `I` is at most the second best of the laws, since each feasible gain of `I` is a feasible
gain of the laws.

**H7 `ValueLaw.exists_instance_of_hasFiniteSupport`** (headline; proved). Two value laws with
finite support are the laws of the two sides of a finite instance
(`ValueLaw.HasFiniteSupport.exists_strictMono` on each side).

## 7. Checks

The one-side statements (nonnegative weights, R1, S1-S5, S8 on sample points, E7, E9, and that
the bound of E9 is attained up to the least utility) and the algebra of B3 and B6-B9 were
tested in exact rational arithmetic on 4,000 random sides and 1,500 random instances, including
sides with one type, equal neighbouring net shares, and net shares of either sign at the
extreme types. No statement failed.
