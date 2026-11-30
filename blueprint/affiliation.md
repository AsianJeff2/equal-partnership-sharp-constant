# Blueprint: symmetric auctions with affiliated signals

Sources: P. R. Milgrom and R. J. Weber, *A theory of auctions and competitive bidding*,
Econometrica 50 (1982), Theorems 6 (second-price), 14 (first-price) and 15 (ranking), checked
against the published text; V. Krishna, *Auction Theory* (2nd ed.), Chapter 6, whose reduced
two-variable presentation is followed.  Krishna's proposition numbers have not been checked
against the book and are not cited.  The statements below are self-contained; the section
"Differences from the sources" at the end says how they relate to the published theorems.

Status: every statement below is proved in Lean, with no `sorry`; the headline theorems (5.2,
5.4, 8.2 to 8.4, 10.4, 10.6, 11.3, 11.5 to 11.7 and 12.2) depend only on the three standard
axioms (`AxiomAudit.lean`).  Most docstrings also carry the informal proof.

The proof uses one kind of calculus fact: a function continuous on a closed interval whose
derivative has a sign on the open interval is monotone.  There is no derivative of the value
or of the density in the conditioning variable, no Stieltjes integral and no almost-everywhere
statement; every statement holds at every signal of `[0, w]`, endpoints included.

Notation. Lean names are relative to the namespace `Auctions`; `SD.` stands for
`SignalDensity.`, `SV.` for `SignalValue.`, `SA.` for `SymmetricAuction.`.  "Deps" lists the
earlier items a proof uses.

## 0. Setting

- **Signals.** `X` is a bidder's own signal, `Y` the highest rival signal, both in `[0, w]`.
  `h : SignalDensity` has `h.hi = w > 0` and `h.pdf x y`, continuous on the closed square and
  strictly positive for `y ∈ (0, w]`; it is the joint density up to a positive constant (no
  normalization: every object below is invariant under scaling).  It may vanish on the edge
  `y = 0`, as the density of the highest of two or more rival signals does (three independent
  uniform bidders: `h x y = 2 y`).  Functions are total on `ℝ`; values outside the square are
  not used.
- **Affiliation** is a predicate: `h.IsAffiliated` (log-supermodular on the square),
  `h.IsStrictlyAffiliated` (strict TP2 on `[0, w] × (0, w]`), `h.IsProduct` (independent
  signals).  `h.IsSymmetric` (`h x y = h y x`) is defined but assumed nowhere.
- **Conditional objects.** `h.cum x y = ∫ t in 0..y, h x t`, `h.marginal x = h.cum x w`,
  `h.condCdf x y = G(y | x)`, `h.condPdf x y = g(y | x)`, `h.revHazard x y = h x y / cum x y`
  (`= g / G`), `h.diagHazard t = h.revHazard t t`, `h.marginalPdf x = marginal x / mass`.
- **Values.** `v : SignalValue w`: `v x y = E[V | X = x, Y = y]`, continuous on the square,
  nondecreasing in each argument, `v 0 0 = 0`.  `v.IsStrictMono`: strictly increasing in `x`
  (assumed only where stated).  `v.diag y = v y y`.
- **Auctions.** Rivals use `b`.  `SA.winSet w b β = {y ∈ [0, w] | b y < β}` (ties lose).
  `SA.secondPricePayoff h v b x β = ∫ y in winSet, (v x y - b y) g(y | x)`,
  `SA.firstPricePayoff h v b x β = ∫ y in winSet, (v x y - β) g(y | x)`.
  `SA.IsEquilibrium w payoff b`: for every `x ∈ [0, w]`, `b x` is a best reply among all real
  bids when the rivals use `b`.  This is the condition of one bidder in the reduced form; in a
  symmetric model every bidder faces it, and then `b` is a symmetric Bayes–Nash equilibrium.
  Type deviations: `SA.secondPriceDev h v x z = ∫ y in 0..z, (v x y - v y y) g(y | x)`,
  `SA.firstPriceDev h v x z = ∫ y in 0..z, (v x y - b₁ z) g(y | x)`.
- **First-price strategy.** `SA.firstPriceBid h v x = ∫ y in 0..x, v y y dL(y | x)` with
  `L(y | x) = exp (-∫ t in y..x, h.diagHazard t) = integratingFactor h.diagHazard x y` and
  `dL` written as the density `h.diagHazard y * L(y | x)`.
- **Payments.** `SA.secondPricePayment h v x = ∫ y in 0..x, v y y g(y | x)`,
  `SA.firstPricePayment h v x = b₁ x * G(x | x)`; `SA.secondPriceRevenue`,
  `SA.firstPriceRevenue` are their integrals against `h.marginalPdf`: the ex ante expected
  payment of one bidder, which is the seller's expected revenue divided by the number of
  bidders.
- **Scope.** The statements are in reduced `(X, Y)` form and prove the best-reply property of
  one bidder.  For two bidders with `h.IsSymmetric` this is the game itself.  For `N ≥ 3`
  bidders `h` and `v` come from the joint distribution of all signals by passing to the highest
  rival signal; the hypotheses on `h` allow such densities (they vanish at `y = 0`), but the
  reduction itself (order statistics of affiliated signals, affiliation of `(X, Y)`,
  monotonicity of `v`) is not formalized.  Uniqueness of the equilibria is not covered.

## 1. Analysis (`Analysis/ParametricPrimitive.lean`, `Analysis/DeviationPayoff.lean`, `MeasureTheory/SignChange.lean`)

1.1 **Primitive on a rectangle**.  `F` continuous on `[a,b] × [c,d]` ⇒
    `(x, y) ↦ ∫ t in c..y, F x t` continuous there; along the diagonal and at `y = d` too.
    Lean: `continuousOn_parametric_primitive`, `continuousOn_primitive_diag`,
    `continuousOn_integral_left`.
1.2 **Deviation value**.  `deviationValue a k b z = ∫_0^z a - b z ∫_0^z k`.  For `a`, `k`
    continuous on `[0, w]` and `b' z` the derivative of `b` on `(0, w)`: continuous on `[0, w]`
    if `b` is, derivative `a z - (b' z ∫_0^z k + b z k z)` on `(0, w)`; nondecreasing on
    `[0, x]` if that is `≥ 0` on `(0, x)`, nonincreasing on `[x, w]` if `≤ 0` on `(x, w)`.
    Lean: `hasDerivAt_deviationValue`, `continuousOn_deviationValue`,
    `monotoneOn_deviationValue`, `antitoneOn_deviationValue`.
1.3 **Strict version.**  Strictly increasing on `[0, x]` if the derivative is `> 0` on
    `(0, x)`.  Deps: 1.2.  Lean: `strictMonoOn_deviationValue`.
1.4 **One sign change**.  `f` continuous on `[0, w]`, `≥ 0` on `[0, x]`, `≤ 0` on
    `[x, w]`, `S ⊆ [0, w]` measurable ⇒ `∫_S f ≤ ∫_0^x f`.
    Lean: `setIntegral_le_intervalIntegral_of_sign`.

## 2. Integrating factor (`Analysis/IntegratingFactor.lean`)

Hypotheses: `s` continuous and `≥ 0` on `(0, w]`, and `L(y | w) → 0` as `y → 0+` (that is,
`s` is not integrable at `0`).  `L(y | x)` is `integratingFactor s x y`.

2.1 `L(· | w)` has derivative `s y L(y | w)` on `(0, w)` and is continuous on
    `(0, w]`; extended by `0` it is continuous on `[0, w]`.  A sufficient condition for the
    limit: `c / t ≤ s t` with `c > 0`, since then `L(y | w) ≤ exp (c (log y - log w))`.
    Lean: `hasDerivAt_integratingFactor`, `continuousOn_integratingFactor`,
    `continuousOn_integratingFactorExt`, `integratingFactor_le`,
    `tendsto_integratingFactor_of_div_le`.
2.2 The density `s y L(y | w)` is integrable on `(0, w]` and
    `∫_0^x s y L(y | w) dy = L(x | w)`.  Deps: 2.1.
    Lean: `integrableOn_mul_integratingFactor`, `integral_mul_integratingFactor`.
2.3 `L(y | x) = L(y | w) / L(x | w)` on `(0, w]`.  Lean: `integratingFactor_eq_div`.
2.4 `∫_0^x s y L(y | x) dy = 1`: `L(· | x)` is a distribution function on `[0, x]`.
    Deps: 2.2, 2.3.  Lean: `integral_mul_integratingFactor_self`.

## 3. The average against the factor (`Analysis/FactorAverage.lean`)

`factorAverage s φ x = ∫_0^x φ y s y L(y | x) dy`, `φ` continuous on `[0, w]`.

3.1 Quotient form `factorAverage s φ x = B x / L(x | w)`,
    `B x = ∫_0^x φ y s y L(y | w) dy`; `B' x = φ x s x L(x | w)` on `(0, w)`.  Deps: 2.2, 2.3.
    Lean: `factorAverage_eq_div`, `hasDerivAt_factorPrimitive`, `intervalIntegrable_mul_factor`.
3.2 **Differential equation.**  `b' = (φ - b) s` on `(0, w)` for
    `b = factorAverage s φ`.  Deps: 2.1, 3.1.  Lean: `hasDerivAt_factorAverage`.
3.3 `φ` monotone ⇒ `b x ≤ φ x` on `(0, w]`; strictly monotone ⇒ `b x < φ x`.
    Deps: 2.2, 3.1.  Lean: `factorAverage_le`, `factorAverage_lt`.
3.4 `φ` monotone ⇒ `φ 0 ≤ b x` on `(0, w]`.  Deps: 2.2, 3.1.  Lean: `le_factorAverage`.
3.5 `B` is continuous on `[0, w]`; `b` is continuous on `(0, w]`.  Deps: 2.1, 3.1.
    Lean: `continuousOn_factorPrimitive`, `continuousOn_factorAverage_Ioc`.
3.6 `φ` monotone, `φ 0 = 0` ⇒ `b` continuous at `0` within `[0, w]` (squeeze), hence on
    `[0, w]`.  Deps: 3.3, 3.4, 3.5.  Lean: `continuousWithinAt_factorAverage_zero`,
    `continuousOn_factorAverage`.
3.7 `φ` monotone, `φ 0 = 0` ⇒ `b` monotone on `[0, w]`; strictly if `φ` is.
    Deps: 3.2, 3.3, 3.6.  Lean: `monotoneOn_factorAverage`, `strictMonoOn_factorAverage`.

## 4. Densities (`Affiliation/LogSupermodular.lean`, `Affiliation/Density.lean`, `Affiliation/Conditional.lean`)

4.1 Log-supermodular on a product of sets in linear orders ⇔ TP2:
    `f x y' f x' y ≤ f x y f x' y'` for `x ≤ x'`, `y ≤ y'`; strict TP2 ⇒ TP2; products are TP2.
    Lean: `logSupermodularOn_uncurry_iff_tp2On`, `StrictTP2On.tp2On`, `tp2On_mul`,
    `SD.isAffiliated_iff`, `SD.IsAffiliated.tp2`.
4.2 Independent signals are affiliated.  Deps: 4.1.  Lean: `SD.IsProduct.isAffiliated`.
4.3 `h ≥ 0` on the square (limit at `y = 0`); TP2 on `[0, w] × (0, w]` extends to
    the square by the same limit, so strict affiliation implies affiliation.
    Lean: `SD.pdf_nonneg`, `SD.isAffiliated_of_tp2On`, `SD.IsStrictlyAffiliated.isAffiliated`.
4.4 `cum x y > 0` for `y ∈ (0, w]`; `cum x` strictly increasing; derivative `h x y` on
    `(0, w)`.  Lean: `SD.cum_pos`, `SD.strictMonoOn_cum`, `SD.hasDerivAt_cum`.
4.5 `cum` is jointly continuous on the square, hence along the diagonal;
    `marginal` is continuous.  Deps: 1.1.  Lean: `SD.continuousOn_cum_uncurry`,
    `SD.continuousOn_cum_diag`, `SD.continuousOn_marginal`.
4.6 `G(· | x)` is a distribution function with density `g(· | x)`; `revHazard = g / G`.
    Deps: 4.4.  Lean: `SD.integral_condPdf`, `SD.condCdf_hi`,
    `SD.monotoneOn_condCdf`, `SD.hasDerivAt_condCdf`, `SD.revHazard_eq_div`.
4.7 `mass > 0`; the marginal density integrates to one.
    Lean: `SD.mass_pos`, `SD.integral_marginalPdf`.
4.8 `revHazard x` is continuous on `(0, w]` and
    `∫_y^z revHazard x = log (cum x z) - log (cum x y)` for `0 < y ≤ z ≤ w`: the rate is not
    integrable at `0`.  Deps: 4.4.  Lean: `SD.continuousOn_revHazard`, `SD.integral_revHazard`.

## 5. Consequences of affiliation (`Affiliation/StochasticOrder.lean`)

5.1 **Workhorse.**  `x ≤ x'`, `0 ≤ y ≤ s ≤ w`:
    `h x s cum x' y ≤ h x' s cum x y` (integrate TP2 over `t ∈ [0, y]`).  Deps: 4.1.
    Lean: `SD.IsAffiliated.pdf_mul_cum_le`.
5.2 **Headline (a1): reverse hazard rate order.**  `x ≤ x'` ⇒
    `revHazard x y ≤ revHazard x' y` for `y ∈ [0, w]`.  Deps: 4.4, 5.1 at `s = y`.
    Lean: `SD.IsAffiliated.revHazard_mono`.
5.3 `(∫_y^w h x) cum x' y ≤ (∫_y^w h x') cum x y`, hence
    `marginal x cum x' y ≤ marginal x' cum x y`.  Deps: 5.1.
    Lean: `SD.IsAffiliated.integral_pdf_mul_cum_le`, `SD.IsAffiliated.marginal_mul_cum_le`.
5.4 **Headline (a2): first-order stochastic dominance.**  `x ≤ x'` ⇒ `G(y | x') ≤ G(y | x)`.
    Deps: 5.3.  Lean: `SD.IsAffiliated.condCdf_anti`.

## 6. The diagonal reverse hazard rate (`Affiliation/DiagonalHazard.lean`)

6.1 `diagHazard` is continuous on `(0, w]`.  Deps: 4.4, 4.5.  Lean: `SD.continuousOn_diagHazard`.
6.2 **No atom at zero.**  Affiliated ⇒
    `L(y | w) ≤ G(y | 0)` for `y ∈ (0, w]`, hence `L(y | w) → 0` as `y → 0+`: by 5.2 the
    diagonal rate dominates the rate of the lowest type, whose integral over `[y, w]` is
    `-log G(y | 0)` by 4.8.  No lower bound on the density is used.  Deps: 4.4, 4.8, 5.2, 6.1.
    Lean: `SD.IsAffiliated.integratingFactor_diagHazard_le`,
    `SD.IsAffiliated.tendsto_integratingFactor_diagHazard`.
6.3 **Hazard comparison.**  `z ∈ (0, w]`: `diagHazard z cum x z ≤ h x z` if `z ≤ x`;
    `h x z ≤ diagHazard z cum x z` if `x ≤ z`.  Deps: 5.1 with `y = s = z`.
    Lean: `SD.IsAffiliated.diagHazard_mul_cum_le`, `SD.IsAffiliated.pdf_le_diagHazard_mul_cum`.
6.4 Independent signals: equality in 6.3.
    Lean: `SD.IsProduct.pdf_mul_cum_eq`, `SD.IsProduct.diagHazard_mul_cum_eq`.
6.5 Strict affiliation: strict inequality in 5.1 (`x < x'`, `y > 0`) and in 6.3 (`0 < z < x`).
    Lean: `SD.IsStrictlyAffiliated.pdf_mul_cum_lt`, `SD.IsStrictlyAffiliated.diagHazard_mul_cum_lt`.

## 7. Auctions: setting (`SymmetricAuction/Basic.lean`)

7.1 `v.diag` is continuous and monotone on `[0, w]`, strictly monotone if `v.IsStrictMono`.
    Lean: `SV.continuousOn_diag`, `SV.monotoneOn_diag`, `SV.IsStrictMono.strictMonoOn_diag`.
7.2 Win sets: measurable for `b` continuous; `winSet w b (b z) = [0, z)` for `b` strictly
    increasing; trichotomy (empty, everything, or `[0, z)` with `b z = β`) for `b` continuous
    and strictly increasing.  Lean: `SA.measurableSet_winSet`, `SA.winSet_eq_Ico`,
    `SA.winSet_trichotomy`.
7.3 `secondPricePayoff h v v.diag x (v z z) = secondPriceDev h v x z`.  Deps: 7.1, 7.2.
    Lean: `SA.secondPricePayoff_diag`.

## 8. Second-price auction (`SymmetricAuction/SecondPrice.lean`)

8.1 The integrand `(v x y - v y y) g(y | x)` is continuous, `≥ 0` on `[0, x]`, `≤ 0` on
    `[x, w]`.  Lean: `SA.continuousOn_secondPriceIntegrand`, `SA.secondPriceIntegrand_nonneg`,
    `SA.secondPriceIntegrand_nonpos`.
8.2 **Headline (b): any win set.**  `∫_S (v x y - v y y) g(y | x) ≤ secondPriceDev h v x x`
    for measurable `S ⊆ [0, w]`.  Deps: 1.4, 8.1.  Lean: `SA.setIntegral_le_secondPriceDev`.
8.3 **Headline (b): type deviations.**  `secondPriceDev h v x z ≤ secondPriceDev h v x x`.
    Deps: 8.2.  Lean: `SA.secondPriceDev_le`.
8.4 **Headline (b): equilibrium.**  `v.IsStrictMono` ⇒
    `IsEquilibrium w (secondPricePayoff h v) v.diag`.  Deps: 7.2, 7.3, 8.2.
    Lean: `SA.secondPricePayoff_le`, `SA.isEquilibrium_secondPrice`.
    Finding: affiliation is not used; monotonicity in `y` is not used.

## 9. First-price strategy (`SymmetricAuction/FirstPriceBid.lean`)

9.1 Affiliated ⇒ `b₁' x = (v x x - b₁ x) diagHazard x` on `(0, w)`;
    `b₁ x ≤ v x x` on `(0, w]` (`<` if `v.IsStrictMono`); `b₁` continuous and monotone on `[0, w]` (strictly if
    `v.IsStrictMono`); `∫_0^x dL(y | x) = 1`.  Deps: 2.4, 3.2, 3.3, 3.6, 3.7, 6.1, 6.2.
    Lean: `SA.hasDerivAt_firstPriceBid`, `SA.firstPriceBid_le`, `SA.firstPriceBid_lt`,
    `SA.continuousOn_firstPriceBid`, `SA.monotoneOn_firstPriceBid`,
    `SA.strictMonoOn_firstPriceBid`, `SA.integral_diagHazard_mul_integratingFactor`.
9.2 `0 ≤ b₁ x` on `[0, w]`.  Deps: 3.4.  Lean: `SA.firstPriceBid_nonneg`.
9.3 `firstPricePayoff h v b₁ x (b₁ z) = firstPriceDev h v x z` if `v.IsStrictMono`.
    Deps: 7.2, 9.1.  Lean: `SA.firstPricePayoff_firstPriceBid`.

## 10. First-price auction (`SymmetricAuction/FirstPrice.lean`, `SymmetricAuction/FirstPriceEquilibrium.lean`)

10.1 `firstPriceDev h v x z = deviationValue (v x · * h x ·) (h x ·) b₁ z / marginal x`.
     Lean: `SA.firstPriceDev_eq_div`.
10.2 **Sign of the slope.**  With `s = diagHazard z`: for `z ∈ (0, x)`,
     `(v z z - b₁ z) s cum x z + b₁ z h x z ≤ v x z h x z`; for `z ∈ (x, w)` the reverse.
     Deps: 6.3, 9.1.  Lean: `SA.firstPrice_slope_le`, `SA.firstPrice_le_slope`.
10.3 `firstPriceDev h v x` is nondecreasing on `[0, x]` and nonincreasing on `[x, w]`.
     Deps: 1.2, 9.1, 10.1, 10.2.  Lean: `SA.monotoneOn_firstPriceDev`,
     `SA.antitoneOn_firstPriceDev`.
10.4 **Headline (c): type deviations.**  Affiliated ⇒
     `firstPriceDev h v x z ≤ firstPriceDev h v x x` for all `x, z ∈ [0, w]`.  Deps: 10.3.
     Lean: `SA.firstPriceDev_le`, `SA.firstPriceDev_nonneg`.
10.5 A bid above `b₁ w` earns at most `firstPriceDev h v x w`; every real bid earns at most
     `firstPriceDev h v x x`.  Deps: 7.2, 9.1, 9.3, 10.4.
     Lean: `SA.firstPricePayoff_le_of_winSet_eq_Icc`, `SA.firstPricePayoff_le`.
10.6 **Headline (c): equilibrium.**  Affiliated and `v.IsStrictMono` ⇒
     `IsEquilibrium w (firstPricePayoff h v) b₁`.  Deps: 10.5.
     Lean: `SA.isEquilibrium_firstPrice`.

## 11. Revenue ranking (`SymmetricAuction/RevenueRanking.lean`, `Independent.lean`, `StrictRanking.lean`)

`paymentGap h v x z = deviationValue (v · · * h x ·) (h x ·) b₁ z`.

11.0 The payments are the equilibrium payments: the equilibrium payoff is the
     expected value of winning minus the payment,
     `secondPriceDev h v x x = ∫_0^x v x y g(y | x) - secondPricePayment h v x` and
     `firstPriceDev h v x x = ∫_0^x v x y g(y | x) - firstPricePayment h v x`.
     Lean: `SA.secondPriceDev_self`, `SA.firstPriceDev_self`.

11.1 `secondPricePayment - firstPricePayment = paymentGap h v x x / marginal x` (algebra).
     Lean: `SA.secondPricePayment_sub_firstPricePayment`.
11.2 For `z ∈ (0, x)`: `(v z z - b₁ z) s cum x z + b₁ z h x z ≤ v z z h x z`; so the gap is
     nondecreasing on `[0, x]` and `≥ 0` at `x`.  Deps: 1.2, 6.3, 9.1.
     Lean: `SA.paymentGap_slope_le`, `SA.monotoneOn_paymentGap`, `SA.paymentGap_nonneg`.
11.3 **Headline (d): type by type.**  Affiliated ⇒
     `firstPricePayment h v x ≤ secondPricePayment h v x` for every `x ∈ [0, w]`.  Deps: 11.1,
     11.2.  Lean: `SA.firstPricePayment_le_secondPricePayment`.
11.4 Both payments are continuous in `x` on `[0, w]` (the first-price one under
     affiliation).  Deps: 1.1, 4.5, 9.1.
     Lean: `SA.continuousOn_secondPricePayment`, `SA.continuousOn_firstPricePayment`.
11.5 **Headline (d): revenue.**  Affiliated ⇒ `firstPriceRevenue ≤ secondPriceRevenue`.
     Deps: 11.3, 11.4.  Lean: `SA.firstPriceRevenue_le_secondPriceRevenue`.
11.6 **Headline (d): independent signals.**  `h.IsProduct` ⇒ the slope inequality of 11.2 is
     an equality, the gap is also nonincreasing, hence `0`; the payments and the revenues are
     equal, and `b₁ x = (∫_0^x v y y g(y | x)) / G(x | x)`.  Deps: 1.2, 4.2, 6.4, 11.1, 11.2.
     Lean: `SA.paymentGap_slope_eq`, `SA.antitoneOn_paymentGap`, `SA.paymentGap_eq_zero`,
     `SA.firstPricePayment_eq_secondPricePayment`, `SA.firstPriceRevenue_eq_secondPriceRevenue`,
     `SA.firstPriceBid_eq_condExp`.
11.7 **Headline (d): strict ranking.**  Strictly affiliated and `v.IsStrictMono` ⇒ the slope
     inequality is strict, the gap is strictly increasing, the payments are strictly ranked on
     `(0, w]` and so are the revenues.  Deps: 1.3, 6.5, 9.1, 11.1, 11.4.
     Lean: `SA.paymentGap_slope_lt`, `SA.strictMonoOn_paymentGap`, `SA.paymentGap_pos`,
     `SA.firstPricePayment_lt_secondPricePayment`, `SA.firstPriceRevenue_lt_secondPriceRevenue`.

## 12. Example (`Examples/AffiliatedExample.lean`)

12.1 `h x y = 1 + x y` on `[0, 1]²` is a `SignalDensity`, symmetric and strictly affiliated:
     `(1 + x y)(1 + x' y') - (1 + x y')(1 + x' y) = (x' - x)(y' - y)`; `v x y = x` is a
     `SignalValue`, strictly increasing.  So the hypotheses of every theorem above are jointly
     satisfiable.  Lean: `SA.Example.density`, `SA.Example.value`,
     `SA.Example.density_isSymmetric`, `SA.Example.density_isStrictlyAffiliated`,
     `SA.Example.value_isStrictMono`.
12.2 **Headline (e)**: both equilibria and the strict ranking hold in the example.
     Deps: 8.4, 10.6, 11.7.  Lean: `SA.Example.isEquilibrium_secondPrice`,
     `SA.Example.isEquilibrium_firstPrice`, `SA.Example.firstPricePayment_lt_secondPricePayment`,
     `SA.Example.firstPriceRevenue_lt_secondPriceRevenue`.
12.3 Closed forms: `cum x y = y + x y² / 2`, `marginal x = 1 + x / 2`, second-price payment
     `(x² / 2 + x⁴ / 3) / (1 + x / 2)`.  Lean: `SA.Example.cum_eq`, `SA.Example.marginal_eq`,
     `SA.Example.secondPricePayment_eq`.  The closed form of `b₁`, with
     `b₁ 1 = 2 √6 / 9 < 5 / 9`, and the expected second-price payment `14 / 75` are in
     `Auctions/Examples/AffiliatedClosedForm.lean` (`SA.Example.firstPriceBid_eq`, `SA.Example.firstPriceBid_one`,
     `SA.Example.firstPriceBid_one_lt`, `SA.Example.secondPriceRevenue_eq`; blueprint
     `findings.md`, 4.3).
12.4 Uniform density `1` with `v x y = x`: equal payments.  Deps: 11.6.
     Lean: `SA.Example.uniform_firstPricePayment_eq_secondPricePayment`.
12.5 Three bidders with independent uniform signals and private
     values: `h x y = 2 y` is a `SignalDensity` (it vanishes at `y = 0`) and a product; the
     first-price equilibrium and equal payments hold.  Deps: 10.6, 11.6.
     Lean: `SA.Example.threeBidderDensity`,
     `SA.Example.threeBidderDensity_isProduct`, `SA.Example.threeBidder_isEquilibrium_firstPrice`,
     `SA.Example.threeBidder_firstPricePayment_eq_secondPricePayment`.

## Assumption findings

- The second-price results (Section 8) use neither affiliation, nor monotonicity of `v` in
  `y`, nor `v 0 0 = 0`; 8.2 and 8.3 need only that `v` is nondecreasing in `x`.
- Strict monotonicity of `v` in `x` is used only for equilibrium against all real bids (to
  identify win sets) and for the strict ranking; type deviations and the weak ranking need
  weak monotonicity.
- `v 0 0 = 0` is used only for continuity of `b₁` at `0` (3.6, through 9.1), on which the
  monotonicity of `b₁` and Sections 10 and 11 rest, and for `0 ≤ b₁` (9.2), which no headline
  theorem uses.  Sections 5, 6 and 8 do not use it.  It could probably be dropped from 10.4
  and 11.3 by proving continuity of the deviation value at `0` from boundedness of `b₁`; this
  is not attempted.
- The density must be positive only for `y > 0`.  That `L(0+ | x) = 0` follows from
  affiliation (6.2), not from a lower bound on the density, so the reduced form of three or
  more bidders satisfies the hypotheses.  The properties of `b₁` in Section 9 therefore assume
  affiliation.
- Symmetry of the density is assumed nowhere: every theorem is about one bidder.
- The weak rankings 11.3 and 11.5 do not assume `v.IsStrictMono`.  They compare the payment
  formulas; these are the payments of an equilibrium where 10.6 applies, that is, when `v` is
  strictly increasing in `x`.

## Differences from the sources

- **Reduced form.**  Milgrom and Weber state Theorems 6, 14 and 15 for `n` bidders with a
  joint density symmetric in the rivals' signals; their proofs check the best-reply inequality
  of one bidder in the variables `(X, Y)`, which is what is proved here.  The passage from the
  `n`-bidder model to `(h, v)` is not formalized.
- **Equilibrium.**  `IsEquilibrium` is that best-reply inequality for every signal and every
  real bid.  It is a symmetric equilibrium of a game only together with the symmetry of the
  model (two bidders: `h.IsSymmetric`).  The two-bidder game itself is not stated as a
  separate theorem.  Uniqueness of the equilibria is not claimed.
- **Values.**  `v` is any function with the properties of `SignalValue`.  That it is the
  conditional expectation `E[V | X = x, Y = y]` of a value in an underlying model, and that
  this is nondecreasing (which Milgrom and Weber derive from affiliation), is not formalized.
- **Revenue.**  Milgrom and Weber compare expected selling prices; here the expected payments
  of one bidder are compared, type by type and ex ante.  In a symmetric model with `n`
  bidders the expected selling price is `n` times the ex ante payment of one bidder, so the
  ranking is the same.  The payment formulas
  are tied to the payoffs by 11.0.
- **Regularity.**  Here the density is continuous on a compact square and positive for
  `y > 0`, and `v` is continuous.  Milgrom and Weber allow general supports and treat a
  first-price strategy that may be discontinuous; that case is excluded.  In the other
  direction, no differentiability of `v` or of the density is assumed, as a derivation of
  `b₁` from the first-order condition would use.
- **Additions.**  Milgrom and Weber state no strict ranking; 11.7 adds one under strict
  affiliation.  The second-price result without affiliation and against every measurable win
  set, and optimality at every signal including `x = 0`, go beyond the statements of their
  Theorems 6 and 14.
