# Blueprint: dissolving a partnership efficiently

Source: P. Cramton, R. Gibbons and P. Klemperer, *Dissolving a partnership efficiently*,
Econometrica 55 (1987), Theorem 1 and Propositions 1 and 2.

The result is a corollary of the Krishna–Perry theorem ([krishna-perry.md](krishna-perry.md),
item 6.4): a partnership can be dissolved efficiently if and only if the VCG surplus of its
environment is nonnegative, and that surplus is computed in closed form.  The computation uses
distribution functions first (no density, no derivative) and converts to the paper's integrals
against a density at the very end, by one integration by parts.

Notation. Lean names are relative to the namespace `Auctions`; `F.` stands for
`ValueDistribution.`, `P.` for `Partnership.`, `T.` for `Partnership.TradingMechanism.` and `E.`
for `Environment.`.  "Deps" lists the earlier items a proof uses; "KP" refers to
krishna-perry.md.

## 0. Setting

- **Value distribution** (`ValueDistribution`). An interval `[lo, hi]` with `lo < hi` and a
  density `pdf` that is continuous and positive on the interval and integrates to one.
  `F.law` is the probability measure with this density, `F.cdf u = F.law (-∞, u]` its
  distribution function, `F.mean` its expectation.  `ValueDistribution.uniform a b` is the
  uniform distribution.
- **Highest of `m` draws.** `F.maxCdf m u = F.cdf u ^ m` and
  `F.maxPdf m u = m * F.cdf u ^ (m - 1) * F.pdf u`.
- **Partnership** (`Partnership ι`). Partners `ι` (finite, at least two for the theorems),
  shares `share i ≥ 0` with `∑ i, share i = 1`, and a value distribution `dist`.  Valuations are
  independent with law `dist.law`.  Write `n` for the number of partners, `r i = share i`,
  `F = dist.cdf`, `f = dist.pdf`.
- **Share vectors** (`shareSimplex ι`): the vectors `x : ι → ℝ` with nonnegative entries that
  sum to one.
- **The environment** (`P.env`). Alternatives are share vectors; partner `i` of valuation `t`
  values `x`, net of the initial share, at `(x i - r i) * t` (slope `q i x = x i - r i`,
  intercept `0`).  All type intervals are `[lo, hi]` and all type laws are `dist.law`.
- **Rivals.** `P.rivalCdf = G = F ^ (n - 1)` is the distribution function of the highest
  valuation among the other `n - 1` partners and `P.rivalPdf = g = (n - 1) F ^ (n - 2) f` its
  density.
- **Worst-off valuation.** `P.worstOffValue i = vᵢ*` is the valuation in `[lo, hi]` with
  `G vᵢ* = r i`.
- **The Cramton–Gibbons–Klemperer sum** (`P.dissolutionSurplus`):
  `∑ i, (∫ u in vᵢ*..hi, (1 - F u) u g u du - ∫ u in lo..vᵢ*, F u u g u du)`.
  The paper writes `dG(u)` for `g u du`.
- **Trading mechanisms** (`P.TradingMechanism`). Final shares `shares v ∈ shareSimplex ι` and
  transfers `transfer i v` as measurable functions of the reported profile `v`, the transfers
  integrable (also with the own report frozen).
  - `T.netUtility i t v = t * (shares v i - r i) + transfer i v`.
  - `T.interimUtility i t s`: expected net utility of valuation `t` reporting `s`.
  - `T.IsEfficient`: only partners with the highest valuation receive shares.
  - `T.IsIncentiveCompatible`, `T.IsIndividuallyRational`: Bayesian incentive compatibility
    and interim individual rationality, at every valuation of the interval.
  - `T.IsBudgetBalanced`: transfers sum to zero.
  - `P.IsDissolvable`: a trading mechanism with these four properties exists.

## 1. Expectations through distribution functions (`Auctions/MeasureTheory/LayerCake.lean`)

1.1 **Layer-cake formula for a truncated bounded variable.** For a random variable `X ≤ b`
    almost surely on a probability space and a level `s ≤ b`,
    `E[max(s, X)] = b - ∫ u in s..b, P(X ≤ u) du`.  Apply the layer-cake formula to
    `b - max(s, X) ∈ [0, b - s]` and substitute `u = b - t`.  Deps: none.
    Lean: `integral_max_eq_sub_intervalIntegral_measureReal`.

1.2 **Bounded variable.** If `a ≤ X ≤ b` almost surely then
    `E[X] = b - ∫ u in a..b, P(X ≤ u) du`.  Deps: 1.1.
    Lean: `integral_eq_sub_intervalIntegral_measureReal` (proved).

## 2. Value distributions (`Auctions/Probability/ValueDistribution.lean`)

2.1 **The law is a probability measure concentrated on `[lo, hi]`.**  The density integrates
    to one.  Deps: none.  Lean: `F.isProbabilityMeasure_law`, `F.law_Icc`, `F.ae_mem_Icc`
    (proved from `law_Icc`).

2.2 **The distribution function is the integral of the density** on the interval:
    `F.cdf u = ∫ x in lo..u, pdf x`; hence `cdf lo = 0`, `cdf hi = 1`, and increments are
    integrals of the density.  Deps: none.  Lean: `F.cdf_eq_integral`; proved consequences
    `F.cdf_lo`, `F.cdf_hi`, `F.cdf_sub_cdf`, `F.cdf_nonneg`, `F.cdf_le_one`, `F.monotone_cdf`.

2.3 **The distribution function is strictly increasing and continuous on the interval, with
    derivative `pdf` in the interior.**  Deps: 2.2.  Lean: `F.strictMonoOn_cdf`,
    `F.continuousOn_cdf`, `F.hasDerivAt_cdf`; proved consequences `F.cdf_pos`, `F.cdf_lt_one`,
    `F.exists_cdf_eq` (intermediate value theorem).

2.4 **Mean.** `F.mean = hi - ∫ u in lo..hi, F.cdf u`.  Deps: 1.2, 2.1.
    Lean: `F.mean_eq_sub_integral_cdf` (proved).

2.5 **Uniform distribution.** `(uniform a b).cdf u = (u - a) / (b - a)` on `[a, b]`.
    Deps: 2.2.  Lean: `ValueDistribution.cdf_uniform` (proved).

## 3. The highest of independent draws

Calculus (`Auctions/Probability/MaxDistribution.lean`):

3.1 **Elementary properties** (proved): `F.maxCdf m` is monotone with values in `[0, 1]`, equal
    to `0` at `lo` (for `m ≥ 1`) and `1` at `hi`, continuous and (for `m ≥ 1`) strictly
    increasing on the interval, and attains every level of `[0, 1]`; `F.maxPdf m` is nonnegative
    and continuous on the interval.  Deps: 2.2, 2.3.  Lean: `F.maxCdf_lo`, `F.maxCdf_hi`,
    `F.monotone_maxCdf`, `F.strictMonoOn_maxCdf`, `F.continuousOn_maxCdf`,
    `F.continuousOn_maxPdf`, `F.maxPdf_nonneg`, `F.exists_maxCdf_eq`.

3.2 **`maxPdf m` is the derivative of `maxCdf m`** in the interior, and
    `∫ u in s..t, maxPdf m u = maxCdf m t - maxCdf m s` on the interval.  Deps: 2.3, 3.1.
    Lean: `F.hasDerivAt_maxCdf`, `F.integral_maxPdf`.

3.3 **Integration by parts.**
    `∫ u in s..hi, u maxPdf m u = hi - s maxCdf m s - ∫ u in s..hi, maxCdf m u`.
    Deps: 3.1, 3.2.  Lean: `F.integral_id_mul_maxPdf`.

3.4 **One more draw.** `cdf u * maxPdf m u = m / (m + 1) * maxPdf (m + 1) u`; hence
    `∫ u in lo..hi, cdf u * u * maxPdf m u = m / (m + 1) * (hi - ∫ maxCdf (m + 1))` and
    `∫ u in lo..hi, cdf u * maxPdf m u = m / (m + 1)`.  Deps: 3.2, 3.3.
    Lean: `F.cdf_mul_maxPdf`, `F.integral_cdf_mul_id_mul_maxPdf`, `F.integral_cdf_mul_maxPdf`.

3.5 **Two inequalities.** For every `v`, `t`: `0 ≤ ∫ u in v..t, (maxCdf m u - maxCdf m v)`
    (monotonicity).  And `0 < ∫ u in lo..hi, maxCdf m u * (1 - cdf u)`.  Deps: 2.3, 3.1.
    Lean: `F.integral_maxCdf_sub_nonneg`, `F.integral_maxCdf_mul_one_sub_cdf_pos`.

Product measure (`Auctions/Probability/MaxExpectation.lean`), for profiles of independent
valuations:

3.6 **Almost every profile lies in the box; each coordinate has mean `F.mean`.**  Deps: 2.1.
    Lean: `F.ae_forall_mem_Icc`, `F.integral_eval`.

3.7 **Joint distribution function.** The valuations indexed by a finite set `s` are all at
    most `u` with probability `F.cdf u ^ |s|`.  Product measure of a box.  Deps: none.
    Lean: `F.pi_law_real_forall_le`.

3.8 **Expected highest valuation.** `E[max_j θ_j] = hi - ∫ u in lo..hi, F ^ n`; with the
    valuation of `i` fixed at `s ∈ [lo, hi]`,
    `E[max(s, max_{j ≠ i} θ_j)] = hi - ∫ u in s..hi, F ^ (n - 1)`.  Deps: 1.1, 1.2, 3.6, 3.7.
    Lean: `iSup_update_le_iff`, `F.integral_iSup`, `F.integral_iSup_update`.

## 4. The partnership environment (`Auctions/Partnership/Basic.lean`)

4.1 **Shares.** Each share is at most one; the others own `1 - r i`; if one partner owns
    everything the others own nothing.  Deps: none.  Lean: `P.share_le_one`,
    `P.sum_erase_share` (proved), `P.share_eq_zero_of_share_eq_one`.

4.2 **Values and welfare** (proved).  `value i x t = (x i - r i) * t` and
    `welfare x θ = ∑ i, x i θ i - ∑ i, r i θ i`.  Lean: `P.env_value`, `P.env_welfare`.

4.3 **A share vector realizes at most the highest valuation**, with equality exactly when only
    partners with the highest valuation hold shares.  Deps: none.
    Lean: `P.sum_mul_le_iSup`, `P.sum_mul_eq_iSup_iff`; `P.sum_vertex_mul` (proved).

4.4 **Welfare formula.** `maxWelfare θ = max_i θ_i - ∑ i, r i θ i`.  Deps: 4.2, 4.3.
    Lean: `P.env_maxWelfare`.

4.5 **Efficient rules.** A rule is efficient if and only if only partners with the highest
    valuation receive shares.  Deps: 4.2, 4.3.  Lean: `P.isEfficient_env_iff`.

4.6 **The efficient rule exists and is measurable.** Give the whole asset to a partner with the
    highest valuation, chosen by the measurable argmax (KP 1.6).  Deps: 4.5, KP 1.6.
    Lean: `P.exists_measurable_isEfficient`.

## 5. Worst-off valuations (`Auctions/Partnership/WorstOffType.lean`)

5.1 **Existence and uniqueness of `vᵢ*`** (proved).  `G` is continuous and strictly increasing
    from `0` to `1` on the interval and `r i ∈ [0, 1]`.  Deps: 3.1.
    Lean: `P.worstOffValue_spec`, `P.worstOffValue_mem`, `P.rivalCdf_worstOffValue`,
    `P.eq_worstOffValue`.

5.2 **Expected status quo.** With the valuation of `i` fixed at `s`,
    `E[∑ j, r j θ_j] = r i s + (1 - r i) * mean`.  Deps: 3.6, 4.1.
    Lean: `P.integral_sum_share_mul_update`.

5.3 **Interim welfare.** For `s ∈ [lo, hi]`,
    `interimWelfare i s = hi - ∫ u in s..hi, G u - r i s - (1 - r i) * mean`.
    Deps: 3.8, 4.4, 5.2.  Lean: `P.interimWelfare_env`.

5.4 **The worst-off valuation minimizes interim welfare.**
    `interimWelfare i t - interimWelfare i vᵢ* = ∫ u in vᵢ*..t, (G u - G vᵢ*) ≥ 0`.
    Deps: 3.5, 5.1, 5.3.  Lean: `P.isMinOn_interimWelfare_worstOffValue`.

5.5 **Least interim welfare** (proved from 5.3, 5.4, 3.3 and KP 3.1).
    `minInterimWelfare i = hi - ∫ u in vᵢ*..hi, G u - r i vᵢ* - (1 - r i) * mean
    = ∫ u in vᵢ*..hi, u g u - (1 - r i) * mean`.
    Lean: `P.minInterimWelfare_env`, `P.minInterimWelfare_env_eq_integral_rivalPdf`.

5.6 **Expected maximal welfare.** `expectedMaxWelfare = hi - ∫ u in lo..hi, F ^ n - mean`.
    Deps: 3.6, 3.8, 4.4.  Lean: `P.expectedMaxWelfare_env`.

## 6. The condition (`Auctions/Partnership/Condition.lean`, `SpecialCases.lean`)

6.1 **One term of the sum, in distribution functions.** For `v ∈ [lo, hi]`,
    `∫ u in v..hi, (1 - F) u maxPdf m - ∫ u in lo..v, F u maxPdf m
    = hi - v maxCdf m v - ∫ u in v..hi, maxCdf m - m / (m + 1) * (hi - ∫ maxCdf (m + 1))`.
    Deps: 3.3, 3.4.  Lean: `F.integral_one_sub_cdf_mul_sub_integral_cdf_mul`.

6.2 **The sum in distribution functions.**
    `dissolutionSurplus = ∑ i, (hi - vᵢ* r i - ∫ u in vᵢ*..hi, G) - (n - 1) (hi - ∫ F ^ n)`.
    Deps: 5.1, 6.1.  Lean: `P.dissolutionSurplus_eq`.

6.3 **The VCG surplus is the Cramton–Gibbons–Klemperer sum.**  Insert 5.5 and 5.6 in the
    definition of the VCG surplus; the mean cancels because `∑ i, (1 - r i) = n - 1`.
    Deps: 5.5, 5.6, 6.2.  Lean: `P.vcgSurplus_env`.

6.4 **Lower bound for one term.** For `v ∈ [lo, hi]` the term of 6.1 is at least
    `v * (1 - maxCdf m v - m / (m + 1))`: replace `u` by `v` in both integrals.
    Deps: 3.2, 3.4.  Lean: `F.mul_le_integral_one_sub_cdf_mul_sub_integral_cdf_mul`.

6.5 **Equal shares.** If `r i = 1 / n` for all `i` then the sum is nonnegative: by 6.4 each
    term is at least `vᵢ* (1 - 1 / n - (n - 1) / n) = 0`.  Deps: 5.1, 6.4.
    Lean: `P.dissolutionSurplus_nonneg_of_share_eq`.

6.6 **Sole ownership.** If `r i = 1` then `vᵢ* = hi`, the other worst-off valuations are `lo`,
    and the sum is `-(n - 1) ∫ u in lo..hi, G (1 - F) < 0`.  Deps: 3.5, 4.1, 5.1, 6.2.
    Lean: `P.worstOffValue_of_share_eq_one`, `P.worstOffValue_of_share_eq_zero` (proved),
    `P.dissolutionSurplus_of_share_eq_one`, `P.dissolutionSurplus_neg_of_share_eq_one` (proved
    from the previous one and 3.5).

## 7. The theorems (`Auctions/Partnership/TradingMechanism.lean`, `Main.lean`)

7.1 **Trading mechanisms are the direct mechanisms of the partnership environment** (proved).
    Payments are minus transfers; net utility is ex post utility; the four properties
    correspond (efficiency by 4.5).  Hence `P.IsDissolvable` holds if and only if `P.env` has
    an efficient, incentive compatible, individually rational, budget balanced direct
    mechanism.  Deps: 4.5.  Lean: `T.toMechanism`, `T.ofMechanism`, `T.utility_toMechanism`,
    `T.toMechanism_isEfficient_iff`, `T.toMechanism_isBIC_iff`, `T.toMechanism_isIR_iff`,
    `T.toMechanism_isBudgetBalanced_iff`, `P.isDissolvable_iff_exists_mechanism`.

7.2 **Headline: Theorem 1.** With at least two partners, the partnership can be dissolved
    efficiently if and only if `0 ≤ dissolutionSurplus`.  Deps: 4.6, 6.3, 7.1, KP 6.4.
    Lean: `P.isDissolvable_iff`, `P.exists_tradingMechanism_iff` (the same statement with all
    definitions spelled out; both proved from the items above).

7.3 **Headline: Proposition 1, equal shares.** A partnership with equal shares can be dissolved
    efficiently.  Deps: 6.5, 7.2.  Lean: `P.isDissolvable_of_share_eq` (proved from the items
    above).

7.4 **Headline: Proposition 2.** A partnership owned by one partner cannot be dissolved
    efficiently.  Deps: 6.6, 7.2.  Lean: `P.not_isDissolvable_of_share_eq_one` (proved from the
    items above).

### Proposition 1 in full (`Auctions/Partnership/DissolvableSet.lean`)

Fix the distribution `F` and let `D` be the set of share vectors `r` in the simplex whose
partnership can be dissolved efficiently (`F.dissolvableShares ι`); `Partnership.ofShares F r hr`
is the partnership with shares `r`.

7.5 **The worst-off valuations minimize the sum over thresholds.** For every profile `u` of
    thresholds in `[lo, hi]`, the sum is at most
    `∑ i, (hi - uᵢ rᵢ - ∫ x in uᵢ..hi, G x) - (n - 1) (hi - ∫ x in lo..hi, F x ^ n)`, with
    equality at `u = v*` (6.2).  Proof: the difference of the `i`-th terms is
    `∫ x in vᵢ*..uᵢ, G x - rᵢ (uᵢ - vᵢ*) ≥ 0`, since `G` is monotone and `G vᵢ* = rᵢ`.
    Deps: 3.2, 5.1, 6.2.  Lean: `P.dissolutionSurplus_le`.

7.6 **The sum is concave in the shares.** For share vectors `r₁`, `r₂` and weights `a, b ≥ 0`,
    `a + b = 1`: `a S(r₁) + b S(r₂) ≤ S(a r₁ + b r₂)`.  Proof: at the worst-off valuations of
    the mixed partnership the expression in 7.5 is affine in the shares; apply 7.5 to `r₁` and
    `r₂`.  Deps: 6.2, 7.5.  Lean: `Partnership.le_dissolutionSurplus_ofShares_add` (proved from
    7.5 and 6.2), `convex_shareSimplex`.

7.7 **The sum is symmetric in the shares.** `S(r ∘ σ) = S(r)` for every permutation `σ` of the
    partners, because `vᵢ*` depends only on `rᵢ`.
    Lean: `Partnership.dissolutionSurplus_ofShares_comp_perm` (proved).

7.8 **Headline: Proposition 1.** With at least two partners, `D` is a subset of the simplex
    that is nonempty, convex, invariant under permutations of the partners, and contains the
    equal-shares vector.  Deps: 7.2, 7.3, 7.6, 7.7.  Lean: `F.convex_dissolvableShares`,
    `comp_perm_mem_dissolvableShares`, `F.const_mem_dissolvableShares`,
    `F.dissolvableShares_nonempty`, `F.dissolvableShares_subset_convex_symmetric` (proved from
    the items above).

## 8. Example (`Auctions/Examples/UniformPartnership.lean`)

8.1 **Two partners, uniform valuations on `[0, 1]`, shares `r` and `1 - r`.**  Here `G u = u`,
    `g u = 1`, `vᵢ* = r i`, and the sum is `1 / 3 - (r ^ 2 + (1 - r) ^ 2) / 2`: `1 / 12` for
    equal shares, `-1 / 6` for a single owner.  Deps: 2.5, 5.1, 7.2.
    Lean: `uniformPartnership`, `uniformPartnership.worstOffValue_eq`,
    `uniformPartnership.dissolutionSurplus_eq`, `dissolutionSurplus_uniformPartnership_half`,
    `dissolutionSurplus_uniformPartnership_one`, `isDissolvable_uniformPartnership_half`,
    `not_isDissolvable_uniformPartnership_one`.

## Dependency graph

```
1.1 ─ 1.2 ─ 2.4
2.1, 2.2 ─ 2.3 ─ 3.1 ─ 3.2 ─ 3.3 ─ 3.4
                  3.1 ─ 3.5
1.1, 1.2, 3.6, 3.7 ─ 3.8
4.2, 4.3 ─ 4.4, 4.5 ─ 4.6 (with KP 1.6)
3.1 ─ 5.1
3.6, 4.1 ─ 5.2
3.8, 4.4, 5.2 ─ 5.3 ─ 5.4 (with 3.5, 5.1) ─ 5.5 (with 3.3)
3.6, 3.8, 4.4 ─ 5.6
3.3, 3.4 ─ 6.1 ─ 6.2 ─ 6.3 (with 5.5, 5.6)
3.2, 3.4 ─ 6.4 ─ 6.5
6.2, 3.5, 4.1, 5.1 ─ 6.6
4.5 ─ 7.1
4.6, 6.3, 7.1, KP 6.4 ─ 7.2 ─ 7.3 (with 6.5), 7.4 (with 6.6)
3.2, 5.1, 6.2 ─ 7.5 ─ 7.6;  7.2, 7.3, 7.6, 7.7 ─ 7.8
```
