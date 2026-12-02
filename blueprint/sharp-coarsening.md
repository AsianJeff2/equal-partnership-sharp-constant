# From laws with finite support to all value laws (package coarsening)

Setting (`Auctions/Partnership/Law/Basic.lean`, `blueprint/sharp-law-surplus.md`): shares `r`,
`1 - r`; independent values with laws `L₀`, `L₁`. A *value law* (`ValueLaw`) is a probability
law on the real line that gives mass one to a bounded interval `[lo, hi]`; the interval is part
of the data and may be larger than the support. A mechanism is feasible when it is Bayesian
incentive compatible, interim individually rational and ex post budget balanced, with the
incentive and participation constraints **at every value of the two intervals**. `FB` and `SB`
are the first-best and second-best gains, `Qᵢ` the interim slope of partner `i`, `G(y)` the
gains of a rule `y`, and `surplus y` its budget surplus with the cheapest transfers.

Purpose. Fix `r ∈ (0, 1)` and `c ≥ 0`. If `c · FB ≤ SB` for all pairs of value laws with finite
support, then `c · FB ≤ SB` for all pairs of value laws. The case `r = 1/2`, `c ∈ [0, 1]` is
the statement used for the constant at equal shares.

Method. Round each valuation down to a grid of width `w = 1 / (N + 1)` based at the lowest
valuation of its law. The laws of the rounded valuations (the *coarsened laws*) live on the
same intervals and have finite support. A rule for the coarsened laws, applied to the rounded
profile, is a rule for the given laws; its interim slopes are those of the original rule at the
rounded valuations, its gains change by at most `w`, and its surplus falls by at most `7 w`.
The package law-surplus turns a rule with surplus at least `-δ` into a feasible gain at a cost
proportional to `δ`. Then `N → ∞`.

Only upper and lower bounds of order `w` are used; no quantity is preserved exactly, and no
conditional expectation is needed.

## 0. Files

| file | content | open statements |
|---|---|---|
| `Partnership/Sharp/Cells.lean` | grid map, coarsened law, prior of two coarsened laws (C1-C8) | 2 |
| `Partnership/Sharp/MonotoneShift.lean` | lowering the argument of a monotone function (H0-H3) | 5 |
| `Partnership/Sharp/CoarseRule.lean` | a rule for the coarsened laws as a rule for the laws (R1-R5) | 2 |
| `Partnership/Sharp/CoarseRent.lean` | envelopes, least rents, surplus (T1-T8) | 6 |
| `Partnership/Sharp/Coarsening.lean` | the reduction (M1-M5) | 2 |

`Cells.lean` and `MonotoneShift.lean` do not depend on each other; `CoarseRule.lean` uses
`Cells.lean`; `CoarseRent.lean` uses the three; `Coarsening.lean` uses all. Every statement is
in place, so the five files can be proved independently. The statements that only combine
earlier ones (C1, C2, C6, C7, C8, H0, H1, H2, H3, R1, R2, R3, R4, R5, T6a, T6, T8, M3, M4, M5) are
already proved. The open statements are C3, C5; H1a, H1b, H2a, H2b, H2c; R4a, R5a; T1, T2, T3,
T4, T5, T7; M1, M2. Each open statement is one estimate or one bookkeeping step: a bound at a
point is stated separately from the integral that uses it.

## 1. The grid map and the coarsened law (`Cells.lean`)

    gridFloor a N u   =  a + ⌊(u - a)(N + 1)⌋ / (N + 1)
    L.coarsen N       =  the law of gridFloor lo N (v) for v ~ L, on the same interval [lo, hi]
    coarseMap θ       =  (gridFloor lo₀ N (θ₀), gridFloor lo₁ N (θ₁))

**C1 `gridFloor_le`, `sub_lt_gridFloor`, `abs_sub_gridFloor_le`** (proved). With `w = 1/(N+1)`:
`u - w < gridFloor a N u ≤ u`. From `x - 1 < ⌊x⌋ ≤ x` at `x = (u - a)(N + 1)`, divided by
`N + 1`.

**C2 `le_gridFloor`, `monotone_gridFloor`, `measurable_gridFloor`, `gridFloor_mem_Icc`**
(proved). For `u ≥ a` the floor is nonnegative, so `gridFloor a N u ≥ a`; the floor is
nondecreasing and measurable; with C1 the map sends `[a, b]` into `[a, b]`.

**C3 `finite_gridFloor_image`.** The image of `[a, b]` is finite. For `u ∈ [a, b]` the integer
`⌊(u - a)(N + 1)⌋` lies between `0` and `⌊(b - a)(N + 1)⌋`, so the image is contained in the
image of a finite set of integers under `k ↦ a + k / (N + 1)`.

**C4 `ValueLaw.coarsen`** (definition, complete). The image measure of `L.law` under
`gridFloor lo N` is a probability measure, and it gives mass one to `[lo, hi]` because the
preimage of `[lo, hi]` contains `[lo, hi]` (C2).

**C5 `ValueLaw.hasFiniteSupport_coarsen`.** The coarsened law has finite support: the
complement of the finite set of C3 (with `a = lo`, `b = hi`) has preimage inside the complement
of `[lo, hi]`, which is null for `L`.

**C6 `ValueLaw.integral_coarsen`, `ValueLaw.integrable_coarsen_iff`** (proved). For measurable
`f`: `∫ f d(L.coarsen N) = ∫ f(gridFloor lo N t) dL(t)`, and `f` is integrable for the coarsened
law exactly when `f ∘ gridFloor lo N` is integrable for `L`. Change of variables for an image
measure.

**C7 `LawTwoPartner.prior_coarsen`, `integral_prior_coarsen`, `integrable_prior_coarsen`**
(proved). The product of the two coarsened laws is the image of the product of the two laws
under `coarseMap` (the image of a product measure under a coordinatewise map is the product of
the images). Hence `∫ F d(prior of the coarsened laws) = ∫ F(coarseMap θ) d(prior)`.

**C8 `LawTwoPartner.coarseMap_update`, `coarseMap_apply_le`, `sub_lt_coarseMap_apply`**
(proved). Rounding commutes with replacing one coordinate of a profile; each coordinate
satisfies C1.

## 2. Lowering the argument of a monotone function (`MonotoneShift.lean`)

Let `Q` be nondecreasing on `[a, b]`, `δ ≥ 0`, and let `m` satisfy `a ≤ m u ≤ u` and
`u - δ ≤ m u` for `u ∈ [a, b]`, with `Q ∘ m` interval integrable.

**H0 `intervalIntegrable_of_monotoneOn_Icc`, `integral_sub_comp_nonneg`** (proved). `Q` is
interval integrable between any two points of `[a, b]` (a monotone function is). For
`a ≤ s ≤ t ≤ b`: `∫_s^t (Q u - Q(m u)) du ≥ 0`, because `m u ∈ [a, u]` and so the integrand is
nonnegative; this needs only `a ≤ m u ≤ u`, and no integrability.

**H1a `integral_sub_comp_sub_eq`.** If `a + δ ≤ b` then
`∫_{a+δ}^{b} (Q u - Q(u - δ)) du = ∫_{b-δ}^{b} Q - ∫_{a}^{a+δ} Q`. Proof: substituting `u - δ`
in the second term, the left side is `∫_{a+δ}^{b} Q - ∫_{a}^{b-δ} Q`; additivity of the interval
integral through the points `a + δ` and `b - δ` writes `∫_a^b Q` in two ways.

**H1b `integral_le_mul_of_monotoneOn`.** If `a + δ ≤ b` then `∫_{b-δ}^{b} Q ≤ δ Q(b)`. Proof:
`Q ≤ Q(b)` on `[b - δ, b]`.

**H1 `integral_sub_comp_sub_le`** (proved from H1a, H1b). If `a + δ ≤ b` then
`∫_{a+δ}^{b} (Q u - Q(u - δ)) du ≤ δ Q(b) - ∫_{a}^{a+δ} Q`.

**H2a `integral_sub_comp_le_of_le_add`.** If `b ≤ a + δ`:
`∫_a^b (Q u - Q(m u)) du ≤ δ (Q(b) - Q(a))`. Proof: `Q(a) ≤ Q(m u)` and `Q(u) ≤ Q(b)` on
`[a, b]`, so the integrand is at most `Q(b) - Q(a) ≥ 0`, and the interval has length at most `δ`.

**H2b `integral_sub_comp_le_integral_sub_mul`.** If `a + δ ≤ b`:
`∫_a^{a+δ} (Q u - Q(m u)) du ≤ ∫_a^{a+δ} Q - δ Q(a)`. Proof: `Q(m u) ≥ Q(a)`.

**H2c `integral_sub_comp_le_integral_sub_shift`.** If `a + δ ≤ b`:
`∫_{a+δ}^{b} (Q u - Q(m u)) du ≤ ∫_{a+δ}^{b} (Q u - Q(u - δ)) du`. Proof: on `[a + δ, b]` both
`u - δ` and `m u` lie in `[a, b]` and `u - δ ≤ m u`, so `Q(m u) ≥ Q(u - δ)`.

**H2 `integral_sub_comp_le_of_monotoneOn`** (proved from H2a, H2b, H2c, H1).
`∫_a^b (Q u - Q(m u)) du ≤ δ (Q(b) - Q(a))`. If `b ≤ a + δ` this is H2a. Otherwise split at
`a + δ`: H2b bounds the first part by `∫_a^{a+δ} Q - δ Q(a)`, H2c and H1 bound the second by
`δ Q(b) - ∫_a^{a+δ} Q`. Add.

**H3 `abs_integral_comp_sub_integral_le`** (proved from H0, H2). For `t ∈ [a, b]`:
`|∫_a^t Q(m u) du - ∫_a^t Q(u) du| ≤ δ (Q(b) - Q(a))`. The difference is
`-∫_a^t (Q - Q ∘ m)`; by H0 the integrals over `[a, t]` and `[t, b]` are nonnegative, and their
sum is the integral over `[a, b]`, which H2 bounds.

## 3. A rule for the coarsened laws as a rule for the laws (`CoarseRule.lean`)

    coarseRule y θ  =  y (coarseMap θ)

Write `ŷ` for a measurable rule, `L̂ᵢ = Lᵢ.coarsen N`, `Q̂ᵢ` for the interim slopes of `ŷ` under
`(L̂₀, L̂₁)`, and `z = coarseRule ŷ`.

**R1 `measurable_coarseRule`, `interimSlope_coarseRule`** (proved). `z` is measurable, and for
every `t`: `Qᵢ(z)(t) = Q̂ᵢ(gridFloor loᵢ N t)`. Proof: `Qᵢ(z)(t)` integrates
`q(ŷ(coarseMap(θ with θᵢ = t)))` over the prior; by C8 the argument is the rounded profile with
`i`-th coordinate `gridFloor loᵢ N t`, and by C7 the integral over the prior of a function of
the rounded profile is the integral over the prior of the coarsened laws.

**R2 `isInterimMonotone_coarseRule`** (proved). If the `Q̂ᵢ` are monotone on the type intervals,
so are the `Qᵢ(z)`: by R1 and C2 (rounding is nondecreasing and keeps the interval).

**R3 `gains_coarsen`** (proved). `Ĝ(ŷ) = E[(z - r) m₀ + ((1 - z) - (1 - r)) m₁]`, the expectation
under the prior of `(L₀, L₁)` with `mᵢ` the rounded valuations (C7).

**R4a `abs_gains_integrand_coarseRule_sub_le`.** For `r ∈ [0, 1]` and every profile `θ`, with
`mᵢ` the rounded valuations: the gains integrand of `z` at `θ` and the same expression with the
valuations rounded differ by at most `w`. Proof: the difference is
`(z - r)((v₀ - m₀) - (v₁ - m₁))`; `|z - r| ≤ 1` and both `vᵢ - mᵢ` lie in `[0, w]` (C1).

**R4 `abs_gains_coarseRule_sub_le`** (proved from R3, R4a). For `r ∈ [0, 1]`:
`|G(z) - Ĝ(ŷ)| ≤ w`. Both gains are integrals for the prior of `(L₀, L₁)` (R3) with integrable
integrands; integrate R4a.

**R5a `firstBest_integrand_le_coarseMap_add`.** For `r ∈ [0, 1]` and every profile:
`max(v₀, v₁) - (r v₀ + (1 - r) v₁) ≤ max(m₀, m₁) - (r m₀ + (1 - r) m₁) + w`. Proof:
`max(v₀, v₁) ≤ max(m₀, m₁) + w` and `r m₀ + (1 - r) m₁ ≤ r v₀ + (1 - r) v₁` (C1).

**R5 `firstBest_le_firstBest_coarsen_add`** (proved from C7, R5a). For `r ∈ [0, 1]`:
`FB(L₀, L₁) ≤ FB(L̂₀, L̂₁) + w`; that is, rounding lowers the first best by at most `w`. By C7,
`FB(L̂₀, L̂₁) = E[max(m₀, m₁) - (r m₀ + (1 - r) m₁)]`; integrate R5a.

## 4. Envelopes, least rents and the surplus (`CoarseRent.lean`)

Recall `envelope y i t = ∫_{loᵢ}^{t} Qᵢ(y)`, `minRent y i = E[envelope y i (vᵢ)] - inf of the
envelope over [loᵢ, hiᵢ]`, `surplus y = G(y) - minRent y 0 - minRent y 1`.

**T1 `abs_sInf_image_sub_sInf_image_le`.** If `|f - g| ≤ δ` on a nonempty set `T` on which both
are bounded below, then `|inf_T f - inf_T g| ≤ δ`. Proof: `f t ≥ g t - δ ≥ inf_T g - δ` for each
`t ∈ T`, so `inf_T f ≥ inf_T g - δ`; symmetrically.

**T2 `interimSlope_sub_interimSlope_le_one`.** For a measurable rule and any share,
`Qᵢ(t) - Qᵢ(s) ≤ 1`. Proof: the difference is the expectation of `±(y(·) - y(·))` with both
values in `[0, 1]`.

**T3 `abs_interimSlope_le_one`.** For `r ∈ [0, 1]`: `|Qᵢ(t)| ≤ 1`. Proof: `Qᵢ(t)` is the
expectation of `±(y - r)`, of absolute value at most `1`.

**T4 `abs_envelope_sub_le`.** For `r ∈ [0, 1]` and measurable `y`:
`|envelope y i t - envelope y i s| ≤ |t - s|`. Proof: the difference is `∫_s^t Qᵢ` and T3.

**T5 `abs_envelope_coarseRule_sub_le`.** Let `ŷ` be measurable with `Q̂ᵢ` monotone on the type
intervals. For `t ∈ [loᵢ, hiᵢ]`: `|envelope(z; L) i t - envelope(ŷ; L̂) i t| ≤ w`. Proof: by R1
the first envelope is `∫_{loᵢ}^{t} Q̂ᵢ(gridFloor loᵢ N u) du`, the second `∫_{loᵢ}^{t} Q̂ᵢ`. H3
with `Q = Q̂ᵢ`, `m = gridFloor loᵢ N`, `δ = w` (hypotheses from C1, C2; `Q ∘ m` is the interim
slope of `z`, hence interval integrable) bounds the difference by `w (Q̂ᵢ(hiᵢ) - Q̂ᵢ(loᵢ))`, and
the last factor is at most `1` by T2.

**T6a `envelope_coarseRule_le_envelope_gridFloor_add`** (proved from T4, T5, C1). For
`r ∈ [0, 1]` and `t ∈ [loᵢ, hiᵢ]`, with `Ê = envelope(ŷ; L̂) i`:
`envelope(z; L) i t ≤ Ê(gridFloor loᵢ N t) + 2w`. Indeed `envelope(z; L) i t ≤ Ê(t) + w` (T5) and
`Ê(t) ≤ Ê(gridFloor loᵢ N t) + w` (T4 and C1).

**T6 `integral_envelope_coarseRule_le`** (proved from C6, T6a). For `r ∈ [0, 1]`:
`E_{Lᵢ}[envelope(z; L) i] ≤ E_{L̂ᵢ}[envelope(ŷ; L̂) i] + 2w`. By C6 the right expectation is
`E_{Lᵢ}[Ê(gridFloor loᵢ N v)]`; almost every `v` lies in the type interval, where T6a applies.
Integrate.

**T7 `minRent_coarseRule_le`.** For `r ∈ [0, 1]`:
`minRent(z; L) i ≤ minRent(ŷ; L̂) i + 3w`. Proof: T6 for the expected envelopes; the two type
intervals are the same set, and by T5 and T1 the two infima differ by at most `w`.

**T8 `surplus_coarseRule_ge`** (proved from R4, T7). For `r ∈ [0, 1]`:
`surplus(z; L) ≥ surplus(ŷ; L̂) - 7w` (`w` from the gains, `3w` from each least rent).

## 5. The reduction (`Coarsening.lean`)

**M1 `le_of_forall_nat_le_add_div`.** If `x ≤ y + K / (N + 1)` for every natural `N`, then
`x ≤ y`. Proof: the right side tends to `y`.

**M2 `le_secondBest_add_of_mem_feasibleGains_coarsen`.** Let `r ∈ [0, 1]` and let `C` be such
that every measurable rule for `(L₀, L₁)` with monotone interim slopes and surplus at least `-δ`
(`δ ≥ 0`) has gains at most `SB(L₀, L₁) + C δ`. Then every feasible gain `g` for `(L̂₀, L̂₁)`
satisfies `g ≤ SB(L₀, L₁) + (1 + 7C) w`. Proof: by the necessity direction of law-surplus
(`exists_surplus_nonneg_of_mem_feasibleGains`) `g = Ĝ(ŷ)` for a measurable `ŷ` with monotone
`Q̂ᵢ` and `surplus(ŷ; L̂) ≥ 0`. Then `z = coarseRule ŷ` is measurable (R1), has monotone interim
slopes (R2) and surplus at least `-7w` (T8), so `G(z) ≤ SB + 7 C w`; and `g ≤ G(z) + w` (R4).

**M3 `exists_secondBest_coarsen_le`** (proved from M2). For `r ∈ (0, 1)` there is `C ≥ 0` with
`SB(L̂₀, L̂₁) ≤ SB(L₀, L₁) + C / (N + 1)` for all `N`: take the constant of
`exists_const_sub_le_secondBest` (law-surplus), apply M2 to every feasible gain and take the
supremum (the set of feasible gains is nonempty).

**M4 `mul_firstBest_le_secondBest_of_forall_finiteSupport_of_mem_Ioo`** (headline; proved from
R5, C5, M3, M1). Let `r ∈ (0, 1)`, `c ≥ 0`, and suppose `c · FB ≤ SB` for all pairs of laws
with finite support. For arbitrary `(L₀, L₁)` and every `N`:
`c FB(L) ≤ c FB(L̂) + c w ≤ SB(L̂) + c w ≤ SB(L) + (C + c) w` (R5 and `c ≥ 0`; the hypothesis for
`L̂`, which has finite support by C5; M3). Let `N → ∞` (M1).

**M5 `mul_firstBest_le_secondBest_of_forall_finiteSupport`** (headline; proved from M4). The
case `r = 1/2`, `c ∈ [0, 1]`.

## 6. Remarks

- The hypothesis of M4 and M5 quantifies over all value laws with finite support, with an
  arbitrary interval containing the support. This is what the proof uses: the coarsened law
  keeps the interval of the original law, which is in general larger than the convex hull of
  its finite support. Consequently the main reduction of the plan (M-R) has to supply the
  hypothesis for such laws: it depends on the primary statement of the package finite-bridge,
  which holds for an arbitrary interval, and the plan's fallback for that package (laws whose
  interval is the convex hull of the support) would not provide it. Replacing the interval of a
  coarsened law by the hull of its support does not help: a larger interval imposes more
  constraints, so the second best for the larger interval is at most the one for the hull, and
  the proof needs the bound for the larger interval.
- The constants (`w`, `2w`, `3w`, `7w`) are not optimized; any bound that tends to `0` with `w`
  serves.
- The case `lo = hi` needs no separate treatment: the grid is based at `lo`, the width does not
  depend on the length of the interval, and H2 covers intervals shorter than the width.

## 7. Deviations from the plan

The plan (`LEAN-SHARP-PLAN.md`, Layer 1, row coarsening, and the paragraph "Finite to general"
of its Section 2) is followed in its statement; the route and the layout differ as follows.

1. **Route: rounding down instead of cell means.** The plan replaces each law by the law of the
   conditional mean on cells and lets a type report its cell mean; gains are then preserved
   exactly and the surplus falls by `4 ε`. Here each valuation is rounded down to a grid point
   and the coarsened law is the law of the rounded valuation. No conditional expectation is
   needed; in exchange the gains are preserved only up to `w` (R4), the first best up to `w`
   (R5) and the surplus up to `7 w` (T8). The planned statement is not affected, since only
   bounds that tend to `0` with the width are used.
2. **Files.** The plan lists `Sharp/Cells.lean` and `Sharp/Coarsening.lean`. Three more files
   are used: `Sharp/MonotoneShift.lean` (the shift bound for monotone functions, a statement of
   real analysis), `Sharp/CoarseRule.lean` (the rounded rule, its interim slopes, gains, first best)
   and `Sharp/CoarseRent.lean` (envelopes, least rents, surplus).
3. **A second headline.** `mul_firstBest_le_secondBest_of_forall_finiteSupport_of_mem_Ioo` (M4)
   states the reduction for every share `r ∈ (0, 1)` and every `c ≥ 0`. The planned headline
   `mul_firstBest_le_secondBest_of_forall_finiteSupport` (M5: `r = 1/2`, `c ∈ [0, 1]`) has the
   plan's name and statement unchanged and is proved from M4.
4. **Fallback not used.** The plan's fallback (restrict to laws with `lo < hi` and treat
   `lo = hi` separately) is not needed: the statements hold for every value law, including
   `lo = hi` (Section 6).
5. **Names from law-surplus.** The statements are written against the declarations that exist:
   `LawTwoPartner.env`, `laws`, `prior`, `gains`, `firstBest`, `secondBest`, `feasibleGains`
   (`Law/Basic.lean`); `IsInterimMonotone`, `envelope`, `minRent`, `surplus`
   (`Law/SurplusDefs.lean`); `exists_surplus_nonneg_of_mem_feasibleGains` and
   `exists_const_sub_le_secondBest` (`Law/Surplus.lean`, `Law/SurplusSlater.lean`);
   `ValueLaw.HasFiniteSupport` (`Probability/FiniteSupport.lean`). The exact restoration of
   feasibility by mixing with a rule of positive surplus, described in the plan's route, is
   used through `exists_const_sub_le_secondBest` and is not repeated here.
6. **Class of laws.** `ValueLaw` is a probability law on the real line with mass one on a
   bounded interval `[lo, hi]` that is part of the data (bounded support, not only a finite
   mean); the headlines are stated for exactly this class.
