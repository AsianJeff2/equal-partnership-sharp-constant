# What is formalized

This file lists, area by area, what the Lean library in `Auctions/` proves, with the files where
each result lives, and what it does not prove. `RESULTS.md` summarizes the main results and
`Results.lean` checks that summary; `AxiomAudit.lean` lists every headline theorem.

## Audit

`scripts/check.sh` builds the library and finds no `sorry`, `admit`, `native_decide` or `axiom`
declaration; the 213 headline theorems in `AxiomAudit.lean`, all 11049 declarations of the library
(checked by `AxiomAuditAll.lean`) and the statements of `Results.lean` depend only on the three
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Proved

- Krishna–Perry theorems proved in full: `Auctions/Mechanism/KrishnaPerry.lean`,
  `Finite.lean`, `SingleObject.lean`.
- Cramton–Gibbons–Klemperer theorems proved in full:
  `Auctions/Partnership/Main.lean`, `DissolvableSet.lean`; uniform example in
  `Auctions/Examples/UniformPartnership.lean`.
- Myerson–Satterthwaite theorems proved in full: Theorem 1 in
  `Auctions/BilateralTrade/Implementable.lean` (with the virtual surplus identity
  in `Identity.lean`); Theorem 2 in `SecondBest.lean` (optimality, no
  regularity), `Existence.lean` (existence under regularity and
  `B.lo ≤ S.hi`) and `Overlap.lean` (multiplier in `(0, 1)` under overlap).
  Supporting results: the envelope formula at every type
  (`Auctions/Mechanism/Envelope.lean`, `Analysis/MonotonePrimitive.lean`,
  `MeasureTheory/PrimitiveExpectation.lean`), hazard terms and virtual types
  (`Probability/LawIntegral.lean`, `VirtualType.lean`).
- Chatterjee–Samuelson double auction proved: equilibria give incentive
  compatible, individually rational, budget balanced mechanisms
  (`Auctions/BilateralTrade/DoubleAuction.lean`); with uniform types the linear
  equilibrium attains the second best, gains `9/64`
  (`Auctions/Examples/UniformDoubleAuction.lean`, built on
  `UniformBilateralTrade.lean`, `UniformLinearStrategies.lean`,
  `UniformBuyerBestResponse.lean`, `UniformSellerBestResponse.lean`).
- Mailath–Postlewaite free-rider theorem proved in full: the revenue bound in
  `Auctions/PublicGood/Revenue.lean`; the bound on the provision probability
  (general cost, per-capita cost of order `1/n`, different distributions) in
  `Bound.lean`, with the centred sum of virtual values in `Centred.lean`; the
  limit theorem, also for different distributions and general costs, in
  `Limit.lean`; constant mechanisms (the hypotheses are satisfiable, and the
  cost must exceed the sum of the lowest values) in `Constant.lean`; the
  efficient benchmark in `Efficient.lean`; the setting in `Basic.lean`; uniform
  example, bound `1/(3 n c²)`, in `Auctions/Examples/UniformPublicGood.lean`.
  Supporting results: the mean and variance of the virtual value
  (`Auctions/Probability/VirtualMoments.lean`), second moments of sums of
  independent variables and Chebyshev's inequality below the mean
  (`Auctions/MeasureTheory/SecondMoment.lean`), conditioning on the own type
  (`Auctions/Mechanism/OwnType.lean`).
- Milgrom–Weber theorems on auctions with affiliated signals proved in full, in the
  reduced form of Krishna, Chapter 6 (own signal and highest rival signal): the reverse
  hazard rate order and stochastic dominance in
  `Auctions/Affiliation/StochasticOrder.lean` (setting in `LogSupermodular.lean`,
  `Density.lean`, `Conditional.lean`; the diagonal rate in `DiagonalHazard.lean`); the
  second-price equilibrium, without affiliation, in
  `Auctions/SymmetricAuction/SecondPrice.lean` (setting in `Basic.lean`); the
  first-price strategy in `FirstPriceBid.lean`, optimality among type deviations in
  `FirstPrice.lean`, the equilibrium against all real bids in
  `FirstPriceEquilibrium.lean`; the revenue ranking, type by type and ex ante, in
  `RevenueRanking.lean`; equality for independent signals in `Independent.lean`; the
  strict ranking under strict affiliation in `StrictRanking.lean`; the density `1 + x y`,
  the uniform density and three uniform bidders in
  `Auctions/Examples/AffiliatedExample.lean`. Supporting results: the integrating factor
  and the average against it (`Auctions/Analysis/IntegratingFactor.lean`,
  `FactorAverage.lean`), the deviation value (`DeviationPayoff.lean`), primitives on a
  rectangle (`ParametricPrimitive.lean`), one sign change
  (`Auctions/MeasureTheory/SignChange.lean`).
- Extensions from `FINDINGS.md` proved in full (blueprint `blueprint/findings.md`):
  Proposition 5.6 for any number of agents (`Auctions/Mechanism/FewAgents.lean`); ties
  and the agent-by-agent payment bound: the payment difference between two generalized
  VCG mechanisms, the characterization of when the bound holds, and the impossibility of
  maximizing every agent's payment when two efficient rules give an agent different
  expected values (`Auctions/Mechanism/Ties.lean`), with two examples, every alternative
  efficient (`Auctions/Mechanism/Favorite.lean`) and a single object whose bidders tie
  with probability one (`Auctions/Examples/TiedAuction.lean`,
  `TiedAuctionPayments.lean`); Cramton–Gibbons–Klemperer for an arbitrary law of the
  valuations and for atomless laws (`Auctions/Probability/ValueLaw.lean`,
  `Auctions/Partnership/General.lean`, `Atomless.lean`); the first-price results without
  `v 0 0 = 0` (`Auctions/SymmetricAuction/Unnormalized.lean`); the numbers first-best
  gains `1/6` and ratio `27/32` (`Auctions/Examples/UniformFirstBest.lean`), efficient
  provision at least `74/75` (`UniformPublicGoodBound.lean`), and `b₁(1) = 2√6/9 < 5/9`
  and `14/75` in the affiliated example (`AffiliatedClosedForm.lean`).
- Benchmarks and the tightness of the constant `1/2` proved in full: the first and second
  best, `0 ≤ secondBest ≤ firstBest`, the second-best program, attainment under regularity
  and the same second best under weak budget balance in
  `Auctions/HalfEfficiency/Benchmarks.lean` (with `Auctions/Mechanism/WeakBudgetBalance.lean`
  and `Auctions/BilateralTrade/WeakBudgetBalance.lean`); the layer-cake formula for the first
  best in `FirstBest.lean` (with `Auctions/Probability/CdfTail.lean`); the weak-duality bound,
  with no regularity, in `DualBound.lean`; the smoothed tight family in `TightFamily.lean`
  (with `Auctions/Analysis/PositivePartSq.lean`), its estimates in `TightEstimates.lean`, the
  tight pair in `TightPair.lean` (with the reflection `c - v` in
  `Auctions/Probability/Reflect.lean`); tightness for budget balanced and for weakly budget
  balanced mechanisms in `Tightness.lean`. The lower bound `firstBest / 2 ≤ secondBest` is
  the subject of the next two items.
- The lower bound reduced to a discrete statement, proved in full: the headline
  `BilateralTrade.half_firstBest_le_secondBest_of_hasCertificate`
  (`Auctions/HalfEfficiency/LowerBound.lean`) takes the certificate property
  `Discrete.HasCertificate` as a hypothesis and gives `firstBest / 2 ≤ secondBest` for every
  seller with a nondecreasing virtual cost and every buyer, with densities on both sides. The
  discrete model and its identity (`Auctions/HalfEfficiency/Discrete`), the discretization on
  a grid (`Discretization`, with `Auctions/Probability/CellIntegral.lean`) and strong duality
  by separation (`Duality`) are proved. It does not follow the paper's chain of reductions;
  see `blueprint/half-efficiency.md`, sections 7 and 8.
- The certificate property proved, and with it the lower bound for sellers with
  nondecreasing virtual cost: `BilateralTrade.Discrete.hasCertificate`
  (`Auctions/HalfEfficiency/Certificate/`, ten files: threshold rows and the row identity,
  the virtual sequence, mass solutions, merging the two lowest seller types, splicing, closed
  forms, the comparison sequence with constant virtual cost, two single-crossing lemmas, the
  core inequality, and the induction on the size of the support), by a route different from
  the paper's analysis of its greedy algorithm (blueprint, section 7.7). Combined with the
  reduction it gives `BilateralTrade.half_firstBest_le_secondBest_of_monotoneOn`
  (`Auctions/HalfEfficiency/LowerBoundRegular.lean`): `firstBest / 2 ≤ secondBest` for every
  seller whose virtual cost is nondecreasing and every buyer, both with continuous positive
  densities. Both theorems depend only on the three standard axioms.
- The mirror symmetry of bilateral trade and the lower bound for regular buyers:
  `BilateralTrade.firstBest_mirror` and `BilateralTrade.secondBest_mirror`
  (`Auctions/BilateralTrade/Mirror.lean`): for every `c`, the pair with seller `B.reflect c`
  and buyer `S.reflect c` has the same first and second bests as `(S, B)`, with no regularity
  assumed. With it, `BilateralTrade.half_firstBest_le_secondBest_of_monotoneOn_virtualValue`
  (`Auctions/HalfEfficiency/LowerBoundMirror.lean`) gives `firstBest / 2 ≤ secondBest` for
  every buyer whose virtual value is nondecreasing and every seller, and
  `BilateralTrade.half_firstBest_le_secondBest_of_monotoneOn_or` whenever one of the two
  traders is regular in this sense. Both are special cases of the lower bound for all pairs
  in the next item, with their own, shorter proofs.
- The certificate without regularity proved, and with it the lower bound for all pairs:
  `BilateralTrade.Discrete.hasGeneralCertificate` and
  `BilateralTrade.Discrete.hasCertificate_of_nonneg`
  (`Auctions/HalfEfficiency/Certificate/CertificateAll.lean`, built on `CumCost`, `Hull`,
  `ChainCost`, `Blocks`, `Envelope`, `IronedRow`, `FineScheme`, `FineMass`, `FineComparison`
  and `ConvexMinorant`: the lower hull of the seller's cumulative virtual cost by gift
  wrapping, a weakly regular seller on a finer grid that follows the hull, one application of
  the regular case to that seller, and ironed rows on the original grid), and
  `BilateralTrade.half_firstBest_le_secondBest` (`Auctions/HalfEfficiency/LowerBoundAll.lean`):
  `firstBest S B / 2 ≤ secondBest S B` for every seller `S` and every buyer `B` with
  continuous positive densities, with no regularity, through the reduction
  `half_firstBest_le_secondBest_of_hasGeneralCertificate`
  (`Auctions/HalfEfficiency/LowerBoundGeneral.lean`). The chain of lemmas is
  `blueprint/general-certificate.md`.
- Public goods, closer to the printed statements, proved in full (blueprint Part II, items
  12 to 22), for continuous densities: a density bounded below by `κ` gives a virtual value
  of variance at most `1 / κ²` (`Auctions/Probability/DensityBound.lean`); Mailath and
  Postlewaite's Theorem 2, first part, as printed, for the supremum `maxProvisionProb` of the
  provision probability, under their conditions (ii) and (iv) alone, with the bound
  `1 / (κ² ε² n)` (`Auctions/PublicGood/MailathPostlewaite.lean`); the second part for
  different distributions (`EfficientHeterogeneous.lean`); the first part of their Corollary
  (`Subsidy.lean`). Rob's settlement model in `Auctions/PublicGood/Settlement/`: the
  environment and the change of sign (`Basic.lean`); for a profit `r` per resident below the
  highest damage, the bound `τ² / (n (x̄ - r)²)` on the probability of operating for
  incentive compatible, individually rational mechanisms with nonnegative expected profit
  (`Bound.lean`); his Theorems 2 and 3 for `μ < r < x̄` (`Efficiency.lean`, `Welfare.lean`,
  `WelfareLimit.lean`). Supporting results: one-sided Chebyshev bounds
  (`Auctions/MeasureTheory/Chebyshev.lean`), conditional probabilities as ratios
  (`CondReal.lean`), the law of a reflected distribution (`Probability/ReflectLaw.lean`) and
  the moments of the virtual cost (`Probability/VirtualCostMoments.lean`).
- Public goods for values that need not have a continuous density, proved in full
  (`Auctions/PublicGood/General/`, seven files). A hazard law (`HazardLaw.lean`) is a value law
  on an interval with a square integrable hazard term that turns integrals against the
  survival function into expectations; no density, continuity or positivity is assumed. For
  such values the revenue identity (`Revenue.lean`), the free-rider bound
  `General.provisionProb_le`, `General.provisionProb_le_perCapita` (`Bound.lean`) and the
  limit `General.tendsto_provisionProb_zero` (`Limit.lean`) hold as in the continuous case,
  which they contain (`Continuous.lean`). Measurable densities bounded below by `κ > 0`
  (`LowerBoundedDensity.lean`) and value laws that give every set at least `κ` times its
  length in the interval, atoms allowed (`LowerBoundedLaw.lean`), are hazard laws with a
  virtual value of variance at most `1 / κ²`; so Mailath and Postlewaite's Theorem 2, first
  part, holds for them (`General.tendsto_maxProvisionProb_zero_of_le_pdf`,
  `General.tendsto_maxProvisionProb_zero_of_smul_volume_le`). Not formalized: the second part
  of Theorem 2 and the first part of the Corollary for such values, and the fact that the
  hazard term of a lower bounded law with a density is `S / f` almost surely.
- Two-person partnership with different value distributions, partner `0` owning the share
  `r` (`Auctions/Partnership/TwoPartner.lean`, `TwoLot.lean`, `Relabel.lean`,
  `HalfEfficiency.lean`, `Mixing.lean`, `EfficientRule.lean`, `NetGain.lean`,
  `EfficientShare.lean`, `UniformBound.lean`; supporting results in
  `Auctions/Probability/CdfLine.lean` and `Auctions/BilateralTrade/PostedPrice.lean`;
  blueprint `blueprint/partnership-ratio.md`). Proved: the first best is the share-weighted
  sum of the two bilateral first bests; the second best is at least the share-weighted sum
  of the two bilateral second bests (the two-lot mechanism, the two-partner case of the
  reduction of partnership dissolving to bilateral trade of Blumrosen and Dobzinski,
  arXiv:1604.04876, Section 5.1, which is stated there for welfare), so one half holds at
  every share for every pair of distributions (`TwoPartner.half_firstBest_le_secondBest`, from the bilateral bound for all
  pairs; the case of two nondecreasing virtual costs keeps its own proof); mixing feasible
  mechanisms at two shares, so the second best is concave in the share on `[0, 1]`; at a share `r` with `D₁.cdf m = r` and `D₀.cdf m = 1 - r` an
  efficient feasible mechanism exists and the second best equals the first best, and such a
  share exists for every pair; posted prices; and the uniform bound
  `2 √(1 - R) / (1 + √(1 - R)) · FB(r) ≤ SB(r)` with `R = max r (1 - r)`, so
  `(2 √2 - 2) FB ≤ SB` at equal shares, without any lower bound for bilateral trade; and,
  with the bilateral bound for all pairs at the share of a single owner, the larger constant
  `FB(r) / (2 R) ≤ SB(r)` whenever `R ≥ 3/4`
  (`TwoPartner.firstBest_div_two_mul_max_le_secondBest`, in `HalfEfficiency.lean`).
  Explained in section 10 of `docs/how-the-proofs-work.md`.
- Two-person partnership with arbitrary value laws, atoms and gaps allowed
  (`Auctions/Partnership/Law/`, namespace `LawTwoPartner`; supporting results in
  `Auctions/Probability/CdfLeft.lean`; blueprint `blueprint/partnership-laws.md`). Proved: for
  `r` in `[0, 1]` the second best is the supremum of a nonempty set of gains that is bounded
  above, and `0 ≤ SB(r) ≤ FB(r)`; for laws with densities both benchmarks agree with those of
  `TwoPartner`; the first best is affine and the second best concave in the share, and
  exchanging the partners exchanges `r` and `1 - r`; with `m` the least point where
  `F₀(m) + F₁(m) ≥ 1`, the shares between `max(F₁(m-), 1 - F₀(m))` and
  `min(F₁(m), 1 - F₀(m-))` form a nonempty interval on which `SB(r) = FB(r)`
  (`LawTwoPartner.secondBest_eq_firstBest_of_mem_Icc`); posted prices are feasible at every
  share, with the posted-price lemma at the price `m`; and the uniform bound
  `2 √(1 - R) / (1 + √(1 - R)) · FB(r) ≤ SB(r)` for every pair of laws, without any lower
  bound for bilateral trade (`LawTwoPartner.lowerRatio_mul_firstBest_le_secondBest`). The
  worst-case ratio `LawTwoPartner.rho r`, the infimum of `SB(r) / FB(r)` over the pairs of laws
  with `FB(r) > 0`, is defined in `Ratio.lean`; for `r` in `[0, 1]` the set of ratios is
  nonempty and lies in `[0, 1]`, and the library proves
  `2 √(1 - R) / (1 + √(1 - R)) ≤ rho r ≤ 1`, `2 √2 - 2 ≤ rho (1/2)`, `rho (1 - r) = rho r` and
  `min (rho r') (rho r'') ≤ rho (a r' + (1 - a) r'')`. At equal shares, `7/8 · FB ≤ SB` for
  every pair of laws, so `7/8 ≤ rho (1/2)`
  (`LawTwoPartner.seven_eighths_mul_firstBest_le_secondBest`,
  `LawTwoPartner.seven_eighths_le_rho_half`, `SevenEighths.lean`), through a rule that is
  efficient outside two squares of the value plane determined by the two medians and a cut;
  supporting results: from a nonnegative expected surplus to ex post budget balance for two
  agents (`Auctions/Mechanism/ExAnteBudget.lean`) and an inequality for a monotone and an
  antitone function on an interval (`Auctions/Analysis/MonotonePair*.lean`). The incentive and
  participation constraints are imposed at every valuation of each law's interval, also
  outside its support. Explained in section 10, Steps 7 and 8, of `docs/how-the-proofs-work.md`.
  Not formalized for arbitrary laws: the bounds that use the bilateral one-half theorem
  (`FB(r) / 2 ≤ SB(r)` and `FB(r) / (2R) ≤ SB(r)`).
- The budget surplus of a reallocation rule, for arbitrary laws and every share:
  `Auctions/Partnership/Law/SurplusDefs.lean`, `SurplusMix.lean`, `Surplus.lean`,
  `GapPrice.lean`, `SurplusSlater.lean`, and `Auctions/Probability/FiniteSupport.lean`. The
  surplus of a rule is its gains minus the least expected rents of the two partners. A real
  number is a feasible gain exactly when it is the gain of a measurable rule with monotone
  interim slopes and nonnegative surplus (`LawTwoPartner.gains_mem_feasibleGains_of_surplus_nonneg`,
  `LawTwoPartner.exists_surplus_nonneg_of_mem_feasibleGains`, `LawTwoPartner.mem_feasibleGains_iff`).
  The surplus is concave under pointwise mixtures of rules (`LawTwoPartner.surplus_mix_ge`); for
  a share in `(0, 1)` and a positive first best, a rule built from two posted prices with a gap
  has positive surplus (`LawTwoPartner.exists_slater`), and there is a constant `C ≥ 0` such that
  every such rule with surplus at least `-δ` has gains at most `SB + C · δ`
  (`LawTwoPartner.exists_const_sub_le_secondBest`). Laws with finite support are finite sums of
  point masses (`ValueLaw.HasFiniteSupport.exists_strictMono`). Explained in section 10, Step 14,
  of `docs/how-the-proofs-work.md`.
- From laws with finite support to all laws: `Auctions/Partnership/Sharp/` (`Cells.lean`,
  `MonotoneShift.lean`, `CoarseRule.lean`, `CoarseRent.lean`, `Coarsening.lean`). For a share in
  `(0, 1)` and `c ≥ 0`, if `c · FB ≤ SB` for every pair of value laws with finite support, then
  for every pair of value laws
  (`LawTwoPartner.mul_firstBest_le_secondBest_of_forall_finiteSupport_of_mem_Ioo`); at equal
  shares for `c` in `[0, 1]` (`LawTwoPartner.mul_firstBest_le_secondBest_of_forall_finiteSupport`).
  Values are rounded down to a grid of width `1 / (N + 1)` (`ValueLaw.coarsen`, with finite
  support); a rule for the coarsened laws composed with the rounding has gains within one width,
  least rents at most three widths higher and surplus at most seven widths lower
  (`surplus_coarseRule_ge`), and the first best falls by at most one width under coarsening
  (`firstBest_le_firstBest_coarsen_add`). Explained in section 10, Step 20, of
  `docs/how-the-proofs-work.md`. The bound at the sharp constant is in the last item of this list.
- Upper bounds on the worst-case ratio from an explicit family of laws:
  `Auctions/Partnership/Extremal/` (namespace `Extremal`) and `Auctions/Partnership/Law/Rent.lean`.
  For `0 < x < 1/2` and `0 < k < 1`, partner `0`'s law has the survival function
  `P(v > t) = (x/t)^k` on `[x, 1)` and an atom of mass `x^k` at `1`, and partner `1`'s law is its
  mirror image `1 - v`; both are constructed as `ValueLaw`s on their supports `[x, 1]` and
  `[0, 1 - x]`, with their distribution functions, means and atoms (`Law.lean`, `Cdf.lean`,
  `Moments.lean`). The rent inequality (`LawTwoPartner.rent_inequality`) bounds the gains of a
  Bayesian incentive compatible, interim individually rational, budget balanced mechanism from
  below by integrals of the interim net shares against the tails of the laws; with a Lagrange
  multiplier and pointwise maximization it gives `SB(q) ≤ UB q x k` for this family at every
  share `q` in `[0, 1]` (`Extremal.secondBest_le_UB`, `Dual.lean`). The first best of the family
  is `FB q x k` in closed form, with an incomplete beta integral, and is positive
  (`Extremal.firstBest_family`, `Extremal.FB_pos`, `FirstBest.lean`). Hence
  `rho q ≤ UB q x k / FB q x k` and `rho (1 - q) ≤ UB q x k / FB q x k`
  (`Extremal.rho_le_UB_div_FB`, `Extremal.rho_one_sub_le_UB_div_FB`, `Main.lean`), and `rho q`
  is at most the infimum `Extremal.B q` of these ratios over the parameters. At
  `x = (11/13)^13`, `k = 1/13` the truncated binomial series of `Series.lean` and rational
  bounds give `rho (1/2) ≤ 0.968582` (`Extremal.rho_half_le`, `Numeric.lean`), with no
  floating-point evaluation. Explained in section 10, Step 9, of `docs/how-the-proofs-work.md`.
- Finite instances at equal shares and the duality step behind the sharp constant:
  `Auctions/Partnership/Finite/` (namespace `FinPartnership`) and
  `Auctions/Analysis/PlanarSeparation.lean`. Each partner has finitely many types with strictly
  increasing values and positive probabilities; incentive compatibility and individual
  rationality are imposed at these types and the budget is ex ante (`Model.lean`). For one side,
  every nonnegative incentive compatible utility vector has expectation at least the rent
  `sideRent` at any anchor weights, with equality for some utilities and anchor weights when the
  interim net shares are nondecreasing, and the rent is then concave in the anchor weights
  (`sideRent_le_sum`, `exists_sum_eq_sideRent`, `concaveOn_sideRent`, `Rent.lean`). Hence a
  rule with nondecreasing interim net shares is feasible exactly when its gains cover the two
  rents at every pair of anchor weights (`Instance.exists_isFeasible_iff`). With one budget
  multiplier from strict separation in the plane and Sion's minimax theorem for the anchor
  weights, lower bounds on the Lagrangian give lower bounds on the second best
  (`Instance.le_secondBest_of_forall_lagrangian`, `Duality.lean`); strong duality of linear
  programming is not used. Explained in section 10, Step 10, of `docs/how-the-proofs-work.md`.
  The evaluation of the Lagrangian that gives the sharp constant is in the last item of this list.
- Virtual values of the finite-type dual (`Auctions/Partnership/Finite/`, namespace
  `FinPartnership`), a step toward the sharp constant at equal shares. For one side with values
  `v`, probabilities `w > 0`, anchor weights `M` (nonnegative, sum one) and `D = gap w M`, the
  virtual value of the shared model (`Model.lean`) satisfies
  `w i * α i = (w i + c i + d i) * v i - c i * v (i + 1) - d i * v (i - 1)` with
  `c i = k * (D i)⁺` and `d i = k * (D (i - 1))⁻` (`mul_virtualValue_eq`), and
  `∑ i, w i * α i * X i = ∑ i, w i * v i * X i - k * sideRent v w M X` for every vector `X`
  (`sum_mul_virtualValue`, `Virtual.lean`). Hence, for every rule `y`, every `κ ≥ 0` and all
  anchor weights, the Lagrangian of an instance is `(1 + κ)` times the expectation of
  `(y - 1/2)` times the difference of the two virtual values at `κ / (1 + κ)`
  (`FinPartnership.Instance.lagrangian_eq`). The virtual map is linear, fixes constants and,
  for `k ≥ 0` and `w > 0`, satisfies a minimum principle and is injective (`VirtualMap.lean`);
  for `k ∈ (0, 1)` its inverse is a matrix with nonnegative entries and row sums one that is a
  two-sided inverse and preserves nondecreasing vectors (`FinPartnership.exists_kernel`,
  `Kernel.lean`). The inverse image of the indicator of
  the types above `j` is the indicator itself when `D j = 0`, and an explicit product over the
  maximal stretch of positive (negative) gaps ending (starting) at `j` otherwise
  (`threshold_of_gap_eq_zero`, `FinPartnership.threshold_of_gap_pos`,
  `FinPartnership.threshold_of_gap_neg`, `Threshold.lean`, with `ThresholdPos.lean`,
  `ThresholdNeg.lean`); the gaps satisfy `D j ≤ 1 - cum w j`, `D i ≤ D (i + 1) + w (i + 1)` and
  `-D i ≤ cum w i`. Explained in section 10, Step 11, of `docs/how-the-proofs-work.md`.
  The value at equal shares is the last item of this list.
- Threshold laws dominated by mixtures of power laws: `Auctions/Partnership/Finite/Contraction.lean`
  and `Contraction/` (namespace `FinPartnership`, the block inequality in `Extremal`). Let the
  virtual values of `v` be the indicator of the types above `j`. If `D j > 0` there is a
  probability measure `ρ` on `[0, 1]` with `∫ x^k dρ = 1 - cum w j` and
  `∑ i, w i * |v i - τ| ≤ ∫ Extremal.potential x k τ dρ(x)` for every `τ`
  (`FinPartnership.exists_measure_of_gap_pos`); if `D j < 0` the same holds for `1 - v` with
  `∫ x^k dρ = cum w j` (`FinPartnership.exists_measure_of_gap_neg`). The proof builds `ρ` with
  atoms at `0`, `1` and one point for each type of the stretch of the threshold, from the block
  inequality `|moment - τ · mass| + (x/y)^k Φ(y, τ) ≤ Φ(x, τ)` of the power law on `[x, y)`
  (`Block.lean`). Explained in section 10, Step 22, of `docs/how-the-proofs-work.md`.
  The value at equal shares is the last item of this list.
- The inequality for a regular dual point: `Auctions/Partnership/Finite/Regular.lean` and
  `Regular/` (namespace `FinPartnership`, the potential as a function of the parameter in
  `Extremal`). For `k ∈ (0, 1)`, `c ∈ [0, 1]` with `c * Dxy x y k ≤ psi (x^k) (y^k)` on the
  unit square, and anchor weights `M₀`, `M₁` at which both virtual values `α`, `β` are
  nondecreasing, `c * (1 - k) * ∑ i, ∑ j, p i * q j * |a i - b j|` is at most
  `∑ i, ∑ j, p i * q j * |α i - β j|` (`FinPartnership.Instance.regular_bound`). The proof writes
  both virtual values as integrals of level indicators over the level, bounds the images of the
  level indicators by mixtures of power laws (Step 22, with two-point laws for zero gaps), and
  applies the scalar inequality to the mixtures at each level. Explained in section 10, Step 23,
  of `docs/how-the-proofs-work.md`. The value at equal shares is the last item of this list.
- The inequality for an arbitrary dual point: `Auctions/Partnership/Finite/Vertex.lean` and
  `Vertex/` (namespace `FinPartnership`). Under the hypotheses of `regular_bound` but without
  monotonicity of the virtual values, `c * (1 - k) * ∑ i, ∑ j, p i * q j * |a i - b j|` is at
  most `∑ i, ∑ j, p i * q j * |iron p α i - iron q β j|` (`FinPartnership.Instance.ironed_bound`).
  The proof takes the convex compact set of the nondecreasing vectors whose cumulative virtual
  values dominate those of the ironing, shows that its extreme points are tight at the ends of
  their runs, merges the runs into an instance with nondecreasing virtual values to apply
  `regular_bound`, and extends the inequality by convexity (Krein-Milman). Explained in
  section 10, Step 24, of `docs/how-the-proofs-work.md`.
  The value at equal shares is the last item of this list.
- Ironing of a finite weighted sequence: `Auctions/Partnership/Finite/Ironing.lean` and
  `Ironing/` (namespace `FinPartnership`), with finite instances of the problem at equal shares
  in `Finite/Model.lean`. For positive weights, `iron w f` (the weighted least-squares projection
  on the nondecreasing sequences) is nondecreasing, leaves nondecreasing sequences unchanged,
  has the same weighted sum as `f` against any sequence constant on its level sets, and has
  cumulative sums below those of `f` with equality at the last index and at the ends of its
  runs of equal values; it is the only nondecreasing sequence with these properties of the
  cumulative sums (`FinPartnership.iron_monotone`, `iron_of_monotone`, `sum_mul_iron`,
  `cum_iron_le`, `cum_iron_eq`, `iron_eq_iff`). Explained in section 10, Step 12, of
  `docs/how-the-proofs-work.md`.
- Interval arithmetic for kernel evaluation proved in full: `Auctions/Analysis/FixedPoint/`.
  An interval is a pair of integers read at scale `2^P` (`Ivl.Contains`). Rational input with
  outward rounding, sum, difference, negation, product for all sign combinations, square and
  quotient by an interval with positive lower end (`Basic.lean`, `Mul.lean`), the exponential
  (`Ivl.exp_sound`, `Exp.lean`, `ExpSeries.lean`), the logarithm of an interval with positive
  lower end (`Ivl.log_sound`, `Log.lean`, `LogSeries.lean`), the real power `r ^ s` with a
  computable range test (`Ivl.pow_sound`, `Pow.lean`) and truncated power series with a
  recursively computed coefficient (`Series.lean`) each contain the exact real value. All
  operations use integer and natural-number arithmetic and recursion on a natural-number
  counter, so `decide +kernel` evaluates them; `Bench.lean` encloses
  `exp 1`, `log 2` and `(11/13)^(1/13)` to 12, 17 and 30 digits at `P = 48`, `64` and `110`.
  Explained in section 10, Step 13, of `docs/how-the-proofs-work.md`.
- Series bounds for the incomplete beta integral `J z k = ∫_0^z t^(-k) (1 - t)^(-k) dt`
  (`Auctions/Partnership/Scalar/`, namespace `Extremal`), the integral in the denominator of the
  scalar problem behind the sharp constant at equal shares. For `z ∈ [0, 1/2]`, `0 ≤ k < 1` and
  every `N`, with `c n = binomCoeff k n`,
  `z^(1-k) ∑_{n<N} c n z^n / (n + 1 - k) ≤ J z k ≤ z^(1-k) (∑_{n<N} c n z^n / (n + 1 - k) + 2 z^N / (N + 1 - k))`
  (`Extremal.J_lower`, `Extremal.J_upper`, `JSeries.lean`). The integral `Hint x y k` over
  `[x, 1 - y]` is `2 J (1/2) k - J x k - J y k` for `x, y ∈ [0, 1/2]` and `J (1 - x) k - J y k`
  for `x ≥ 1/2`, `x + y ≤ 1` (`Extremal.Hint_eq_of_le_half`, `Extremal.Hint_eq_of_half_le`,
  `JBasic.lean`). Also proved: the reflection rule `J (1 - z) k = J 1 k - J z k`, monotonicity
  of `J` in `z` and in `k`, `J (1/2) k ≤ 2` for `k ≤ 1/2`, the two-sided pointwise bounds for the
  binomial series of `(1 - u)^(-k)` and the recursion of its coefficients (`BinomBounds.lean`),
  and termwise integration against `t^(-k)` (`PowerIntegral.lean`). Explained in section 10,
  Step 9, of `docs/how-the-proofs-work.md`. The value at equal shares is the last item of this list.
- Power laws on `[0, 1]` and the expectation `E|V_x + V_y - 1|`:
  `Auctions/Partnership/Scalar/` (namespace `Extremal`). `powerMeasure x k` is the law of
  partner `0` in the family above for `0 < x < 1`, extended by the point masses at `0` and `1`
  for `x = 0` and `x = 1`; it is a probability measure on `[0, 1]` with mass `x^k` at `1` and mean
  `(x^k - k x) / (1 - k)` (`PowerMeasure.lean`). Its potential `τ ↦ E|V_x - τ|` has a closed
  form, is convex and 1-Lipschitz in `τ`, is bounded by `1 + |τ|` and is continuous in `x` on
  `[0, 1]` (`Potential.lean`). For independent `V_x`, `V_y` with `x, y` in `[0, 1]` and
  `0 < k < 1`, `(1 - k) E|V_x + V_y - 1| = Dxy x y k` in closed form, in the overlap case
  `x + y < 1`, the ordered case `1 ≤ x + y` and at the endpoints
  (`Extremal.integral_abs_powerMeasure`), and `(1 - k) E[(V_x - V_y)⁺] ≤ x^k (1 - y^k)`
  (`Extremal.integral_posPart_same_le`); for `0 < x < 1/2`, `Dxy x x k` is
  `2 (1 - k)` times the first best of the family at equal shares
  (`Extremal.Dxy_self_eq_firstBest`) (`PairInterior.lean`, `Pair.lean`).
  These results prepare the value at equal shares, the last item of this list.
- The scalar problem behind the constant at equal shares: `Auctions/Partnership/Scalar/` and
  `Auctions/Analysis/ChebyshevIntegral.lean` (namespace `Extremal`). With `A = x^k`, `B = y^k`
  for `x, y` in `[0, 1]` and `0 < k < 1`, the numerator is `psi A B = 1 - A - B + 2AB` and the
  denominator `Dxy x y k` is the closed form of `(1 - k) E|V_x + V_y - 1|` for two laws of the
  family (`Defs.lean`). On the diagonal, `UB (1/2) x k / FB (1/2) x k = psi / Dxy`
  (`Extremal.UB_div_FB_half_eq`, `Diagonal.lean`). Proved in `Boundary.lean`: `0 ≤ Dxy`
  (`Extremal.Dxy_nonneg`); `Dxy ≤ psi` when `1 ≤ x + y` (`Extremal.Dxy_le_psi_of_ordered`),
  when `A ≤ 1/2` or `B ≤ 1/2` (`Extremal.Dxy_le_psi_of_mass_le_half`, a derivative argument in
  `Slope.lean` and `MassHalf.lean`), and when `A, B, k ≥ 1/2`
  (`Extremal.Dxy_le_psi_of_half_le`); `(1 - k) Dxy ≤ psi` everywhere
  (`Extremal.one_sub_mul_Dxy_le_psi`, with Chebyshev's integral inequality); hence, for every
  `c ≤ 31/32`, `c · Dxy ≤ psi` outside the bounded box `1/2 ≤ A`, `1/2 ≤ B`,
  `1/32 ≤ k ≤ 1/2`, `x + y < 1` (`Extremal.mul_Dxy_le_psi_of_not_box`). Inside the box the
  inequality is proved at `c = B(1/2)` (see the entry on the scalar inequality at `B(1/2)`
  below). Explained in section 10, Step 15, of `docs/how-the-proofs-work.md`.
- Reduction of the scalar problem to its diagonal (`Auctions/Partnership/Scalar/`, namespace
  `Extremal`), a step toward the sharp constant at equal shares. For `0 < k < 1` and atom masses
  `A`, `B ∈ (0, 1)`: on the overlap region `A^(1/k) + B^(1/k) < 1` the first derivatives of `DAB`
  in `A` and in `B` (`hasDerivAt_DAB_left`, `hasDerivAt_DAB_right`) and its second derivatives
  `∂²DAB/∂A² = -(1-k) x/(k A²) (2B(1-x)^(-k) - 1)` and `∂²DAB/∂A∂B = 2(1-k) Hint x y k`
  with `x = A^(1/k)`, `y = B^(1/k)` (`deriv_deriv_DAB_left`, `deriv_deriv_DAB_mixed`,
  `Derivatives.lean`); continuity of `DAB` on `[0, 1]² × (0, 1)`, across the boundary
  `x + y = 1` of the overlap region (`continuousOn_DAB`, `Continuity.lean`); and, if the segment
  from `(B, A)` to `(A, B)` lies in the overlap region and `4 ≤ c (1 - k) antiS` on it, then
  `psi - c * DAB` at `((A + B)/2, (A + B)/2)` is at most its value at `(A, B)`
  (`psi_sub_mul_DAB_antidiag`, `Antidiagonal.lean`), together with the first and second
  derivative of `psi - c * DAB` along the diagonal.
- The derivative in `k` of the scalar denominator (`Auctions/Partnership/Scalar/`, namespace
  `Extremal`), a step toward the sharp constant at equal shares. With
  `JK z k = ∫_0^z -log (t (1 - t)) t^(-k) (1 - t)^(-k) dt` and `HintK x y k` the same integral over
  `[x, 1 - y]` (`JKBasic.lean`): `JK z k` is the derivative of `κ ↦ J z κ` at `k` for
  `z ∈ (0, 1)`, `k < 1` (`Extremal.hasDerivAt_J_k`, `JDerivK.lean`); for `0 < k < 1`,
  `A, B ∈ (0, 1)` and `A^(1/k) + B^(1/k) < 1`, `κ ↦ DAB A B κ` has derivative `DABk A B k` at
  `k`, an explicit expression in `x = A^(1/k)`, `y = B^(1/k)`, `HintK x y k` and `Hint x y k`
  (`Extremal.hasDerivAt_DAB_k`, `DerivK.lean`); `HintK x y k` is `2 JK (1/2) k - JK x k - JK y k`
  for `x, y ∈ [0, 1/2]` and `JK (1 - x) k - JK y k` for `x ≥ 1/2`, `x + y ≤ 1`
  (`Extremal.HintK_eq_of_le_half`, `Extremal.HintK_eq_of_half_le`); and for `z ∈ [0, 1/2]`,
  `0 < k < 1` and every `N`, with `c n = binomCoeff k n`, `h n = harm k n = ∑_{i<n} 1/(k + i)`
  and `S = ∑_{n<N} c n z^n / (n + 1 - k) (h n + 1/(n + 1 - k) - log z)`,
  `z^(1-k) S ≤ JK z k ≤ z^(1-k) (S + 2 z^N / (N + 1 - k) (1/k + N + 1 + 1/(N + 1 - k) - log z))`
  (`Extremal.JK_lower`, `Extremal.JK_upper`, `JSeriesK.lean`, with the bounds for the binomial
  series of `-log (1 - u) (1 - u)^(-k)` in `HarmBounds.lean`). Explained in section 10, Step 9,
  of `docs/how-the-proofs-work.md`. The value at equal shares is the last item of this list.
- An evaluator of the scalar inequality (`Auctions/Partnership/Scalar/Eval/`, namespace
  `Scalar`), a step toward the sharp constant at equal shares. A `Box` is a product of three
  rational intervals for `(A, B, k)`; `checkLeaf P c kind b` is a Boolean test computed with the
  fixed-point intervals at scale `2^P`, of three kinds (a box in `1 ≤ x + y`; an enclosure of
  `DAB` of order zero; a centred form of first order on a box in `x + y < 1`). If it returns
  `true`, then `c * DAB A B k ≤ psi A B` on the whole box (`Scalar.checkLeaf_sound`). If
  `checkUpper P c a b k` returns `true` at a rational point, then `psi a b ≤ c * DAB a b k`
  (`Scalar.checkUpper_sound`); if `checkAnti P c b` returns `true`, then
  `4 ≤ c (1 - k) antiS A B k` and `A^(1/k) + B^(1/k) < 1` on the box
  (`Scalar.checkAnti_sound`). The proofs go one evaluator step at a time: interval formulas
  (`Formula.lean`), the truncated sums for `J`, `JK`, `Hint` and `HintK` (`JSum.lean`), the real
  inequalities used by the centred form (`Real.lean`) and the enclosures of each step
  (`SoundPre.lean`, `Sound.lean`). Explained in section 10, Step 16, of
  `docs/how-the-proofs-work.md`.
- Covers of the scalar problem by boxes that the evaluator accepts
  (`Auctions/Partnership/Scalar/Cover/`), each box evaluated by the kernel. With
  `K = [1/2, 1]² × [1/32, 1/2]` and `C = [163/200, 7/8]² × [3/50, 1/10]` in `(A, B, k)`:
  `968582/10^6 * DAB A B k ≤ psi A B` on `K` outside the interior of `C`
  (`Scalar.outer_cover`, 11,152 boxes with `A ≤ B` and the symmetry in `A`, `B`);
  `4 ≤ 7/8 (1 - k) antiS A B k` and `A^(1/k) + B^(1/k) < 1` on `C` (`Scalar.anti_cover`, 64
  boxes); `968579669716/10^12 * DAB A A k ≤ psi A A` for `A ∈ [1/2, 1]`, `k ∈ [1/32, 1/2]`
  (`Scalar.diag_cover`, 3,300 boxes); and `psi a a ≤ 968579669717/10^12 * DAB a a k` at one
  rational point of `C` (`Scalar.upper_point`). The files of leaves and the trees of splitting
  lemmas are generated by `scripts/gen_cover.py` from a search that runs the library's
  evaluator (`scripts/gen_cover.lean`); the generator is not trusted, since Lean checks its
  output. Explained in section 10, Step 17, of `docs/how-the-proofs-work.md`.
- The scalar inequality at `B(1/2)`, its minimum and twelve digits (namespace `Extremal`;
  `Auctions/Partnership/Scalar/Ratio.lean`, `Scalar/Main.lean`,
  `Auctions/Partnership/Extremal/Minimum.lean`, `Extremal/Enclosure.lean`), from the covers,
  the boundary lemmas and the reduction to the diagonal. Here `B(1/2)` is the infimum of
  `UB (1/2) x k / FB (1/2) x k` over `0 < x < 1/2`, `0 < k < 1` (`Extremal.B`). Proved:
  `B(1/2) · Dxy x y k ≤ psi (x^k) (y^k)` for `x, y ∈ [0, 1]`, `0 < k < 1`
  (`Extremal.B_half_mul_Dxy_le_psi`, in multiplied form, with no assumption on the sign of
  `Dxy`); the infimum is attained (`Extremal.B_half_isLeast`); and
  `968579669716/10^12 ≤ B(1/2) ≤ 968579669717/10^12` (`Extremal.B_half_enclosure`).
  Explained in section 10, Step 18, of `docs/how-the-proofs-work.md`.
  The step from the scalar inequality to `rho(1/2) = B(1/2)` is the last item of this list.
- Finite instances and value laws with finite support (`Auctions/Partnership/Sharp/`), a step
  toward the sharp constant at equal shares. Two value laws with finite support are the laws of
  the two sides of a finite instance (`ValueLaw.exists_instance_of_hasFiniteSupport`), and for a
  finite instance whose two sides have the laws `L₀`, `L₁` (on any intervals that carry them),
  the second best of the instance is at most the second best of `(L₀, L₁)` at equal shares and
  the first bests agree (`FinPartnership.Instance.secondBest_le_of_law`, `FiniteBridge.lean`).
  Explained in section 10, Step 19, of `docs/how-the-proofs-work.md`.
- The reduction to finite instances at equal shares (`Auctions/Partnership/Sharp/Reduction.lean`).
  For `c` in `[0, 1]`, if `c · I.fb ≤ I.secondBest` for every finite instance `I`, then
  `c ≤ rho (1/2)` (`LawTwoPartner.le_rho_half_of_forall_instance`); the ratio form for every
  real `c` is `LawTwoPartner.le_rho_half_of_forall_instance_ratio`, and above `rho (1/2)` there is
  a finite instance with positive first best and a smaller ratio
  (`LawTwoPartner.exists_instance_ratio_lt_of_rho_half_lt`). Explained in section 10, Step 21,
  of `docs/how-the-proofs-work.md`.
  The bound for finite instances at the sharp constant is in the next item.
- The value at equal shares (`Auctions/Partnership/Finite/Main.lean`,
  `Auctions/Partnership/Sharp/Main.lean`). A constant `c` in `[0, 1]` with
  `c * Dxy x y k ≤ psi (x^k) (y^k)` for `0 < k < 1` and `x`, `y` in `[0, 1]` has
  `c · I.fb ≤ I.secondBest` for every finite instance `I`
  (`FinPartnership.Instance.mul_fb_le_secondBest`): at each dual point the rule that gives the
  asset to the partner with the larger ironed virtual value, and half to each at a tie
  (`Instance.ironedRule`), has nondecreasing interim net shares
  (`Instance.ironedRule_mem_monotoneRules`) and its Lagrangian is `(1 + κ) / 2` times the
  expected distance of the ironed virtual values (`Instance.lagrangian_ironedRule`), which
  `Instance.ironed_bound` bounds from below. At `c = B(1/2)` the hypothesis is
  `Extremal.B_half_mul_Dxy_le_psi`, so `B(1/2) · I.fb ≤ I.secondBest` for every finite instance
  (`FinPartnership.Instance.B_half_mul_fb_le_secondBest`) and, by the reduction to finite
  instances, `B(1/2) · FB ≤ SB` for every pair of value laws
  (`LawTwoPartner.B_half_mul_firstBest_le_secondBest`). With `Extremal.rho_le_B` this gives
  `rho (1/2) = B(1/2)` (`LawTwoPartner.rho_half_eq`), and with `Extremal.B_half_enclosure`
  `968579669716/10^12 ≤ rho (1/2) ≤ 968579669717/10^12` (`LawTwoPartner.rho_half_enclosure`).
  The infimum `rho (1/2)` is attained by a pair of laws of the family
  (`LawTwoPartner.exists_family_ratio_eq_rho_half`), and `B(1/2)` is also the infimum of the
  ratios of the finite instances (`FinPartnership.Instance.B_half_le_secondBest_div_fb`,
  `LawTwoPartner.exists_instance_ratio_lt_of_B_half_lt`). The model: value laws on bounded
  intervals, the incentive and participation constraints at every value of the two intervals,
  ex post budget balance. `B(1/2)` is the infimum over all parameters `0 < x < 1/2`,
  `0 < k < 1`; the paper's `B(1/2)` is the infimum over the admissible parameters only, and that
  the two are equal (the minimizing parameters are admissible) is not formalized; the enclosure
  of `rho (1/2)` does not depend on it. Explained in section 10, Steps 25 and 26, of
  `docs/how-the-proofs-work.md`.

## Not formalized

- Distributions with atoms, gaps in the support or vanishing densities for the bilateral-trade
  results and for the two-partner bounds that use them (`FB(r) / 2 ≤ SB(r)`,
  `FB(r) / (2R) ≤ SB(r)`): there the class of value distributions is that of continuous
  densities that are positive on a compact interval (`Auctions/Probability/ValueDistribution.lean`).
  The bilateral theorem of Liu, Qin, Ren and Wang covers every distribution on `[0, 1]`.
- From the paper's upper-bound section: the limit at the endpoints; the value
  `rho(1/2) = B(1/2)` with `968579669716/10^12 <= rho(1/2) < 968579669717/10^12` in the
  generality of the paper (Theorem 4.12: laws with finite means and unbounded supports, the
  strict upper inequality, the uniqueness of the minimizing instance; proved on paper,
  computer-assisted; the library proves the value and the enclosure with `<=` for laws on
  bounded intervals, see above); that the minimizing parameters are admissible, so that the
  library's `B(1/2)`, the infimum over all parameters, is the paper's `B(1/2)`, the infimum over
  the admissible parameters; and the conjecture that the family is extremal at the other
  interior shares: these are on paper only (`paper/`, `certificates/`).
- For public goods: the second part of Mailath and Postlewaite's Theorem 2 and the first part of
  their Corollary for densities that are not continuous, the second part of their Corollary,
  Rob's Theorems 2 and 3 for a profit per resident at most the mean damage, and his Theorem 4.
- For affiliated signals (Milgrom and Weber): the scope limits listed at the end of section 7 of
  `docs/how-the-proofs-work.md` (reduced form; the full game only for two bidders with a
  symmetric density; no reduction for `n` bidders; no uniqueness).
