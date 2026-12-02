/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Affiliation.Conditional
import Auctions.Affiliation.Density
import Auctions.Affiliation.DiagonalHazard
import Auctions.Affiliation.LogSupermodular
import Auctions.Affiliation.StochasticOrder
import Auctions.Analysis.ChebyshevIntegral
import Auctions.Analysis.DeviationPayoff
import Auctions.Analysis.FactorAverage
import Auctions.Analysis.FixedPoint.Basic
import Auctions.Analysis.FixedPoint.Bench
import Auctions.Analysis.FixedPoint.Exp
import Auctions.Analysis.FixedPoint.ExpSeries
import Auctions.Analysis.FixedPoint.IntOps
import Auctions.Analysis.FixedPoint.IntRound
import Auctions.Analysis.FixedPoint.Log
import Auctions.Analysis.FixedPoint.LogSeries
import Auctions.Analysis.FixedPoint.Mul
import Auctions.Analysis.FixedPoint.Pow
import Auctions.Analysis.FixedPoint.Round
import Auctions.Analysis.FixedPoint.Series
import Auctions.Analysis.IntegratingFactor
import Auctions.Analysis.IntervalRestrict
import Auctions.Analysis.MonotonePair
import Auctions.Analysis.MonotonePairBound
import Auctions.Analysis.MonotonePairRefined
import Auctions.Analysis.MonotonePrimitive
import Auctions.Analysis.ParametricPrimitive
import Auctions.Analysis.PlanarDuality
import Auctions.Analysis.PlanarSeparation
import Auctions.Analysis.PositivePartSq
import Auctions.Analysis.PrimitiveSubst
import Auctions.Analysis.SevenEighthsCubic
import Auctions.Analysis.SubgradientSandwich
import Auctions.BilateralTrade.Basic
import Auctions.BilateralTrade.Continuity
import Auctions.BilateralTrade.DoubleAuction
import Auctions.BilateralTrade.EnvelopeMechanism
import Auctions.BilateralTrade.Existence
import Auctions.BilateralTrade.Identity
import Auctions.BilateralTrade.Implementable
import Auctions.BilateralTrade.Mirror
import Auctions.BilateralTrade.Overlap
import Auctions.BilateralTrade.Pivot
import Auctions.BilateralTrade.PostedPrice
import Auctions.BilateralTrade.SecondBest
import Auctions.BilateralTrade.TradeRule
import Auctions.BilateralTrade.VirtualSurplus
import Auctions.BilateralTrade.WeakBudgetBalance
import Auctions.BilateralTrade.WorstOff
import Auctions.Examples.AffiliatedClosedForm
import Auctions.Examples.AffiliatedExample
import Auctions.Examples.BilateralTrade
import Auctions.Examples.TiedAuction
import Auctions.Examples.TiedAuctionPayments
import Auctions.Examples.UniformBilateralTrade
import Auctions.Examples.UniformBuyerBestResponse
import Auctions.Examples.UniformDoubleAuction
import Auctions.Examples.UniformFirstBest
import Auctions.Examples.UniformLinearStrategies
import Auctions.Examples.UniformPartnership
import Auctions.Examples.UniformPublicGood
import Auctions.Examples.UniformPublicGoodBound
import Auctions.Examples.UniformSellerBestResponse
import Auctions.HalfEfficiency.Benchmarks
import Auctions.HalfEfficiency.Certificate.Blocks
import Auctions.HalfEfficiency.Certificate.Certificate
import Auctions.HalfEfficiency.Certificate.CertificateAll
import Auctions.HalfEfficiency.Certificate.ChainCost
import Auctions.HalfEfficiency.Certificate.Comparison
import Auctions.HalfEfficiency.Certificate.ConvexMinorant
import Auctions.HalfEfficiency.Certificate.CoreInequality
import Auctions.HalfEfficiency.Certificate.Crossing
import Auctions.HalfEfficiency.Certificate.CumCost
import Auctions.HalfEfficiency.Certificate.DecayProd
import Auctions.HalfEfficiency.Certificate.Envelope
import Auctions.HalfEfficiency.Certificate.FineComparison
import Auctions.HalfEfficiency.Certificate.FineMass
import Auctions.HalfEfficiency.Certificate.FineScheme
import Auctions.HalfEfficiency.Certificate.General
import Auctions.HalfEfficiency.Certificate.Hull
import Auctions.HalfEfficiency.Certificate.IronedRow
import Auctions.HalfEfficiency.Certificate.Masses
import Auctions.HalfEfficiency.Certificate.Merge
import Auctions.HalfEfficiency.Certificate.Splice
import Auctions.HalfEfficiency.Certificate.ThresholdRow
import Auctions.HalfEfficiency.Certificate.VirtualSeq
import Auctions.HalfEfficiency.Discrete.General
import Auctions.HalfEfficiency.Discrete.Identity
import Auctions.HalfEfficiency.Discrete.Model
import Auctions.HalfEfficiency.Discretization.CellFormula
import Auctions.HalfEfficiency.Discretization.Cells
import Auctions.HalfEfficiency.Discretization.FirstBest
import Auctions.HalfEfficiency.Discretization.Gains
import Auctions.HalfEfficiency.Discretization.Grid
import Auctions.HalfEfficiency.Discretization.Index
import Auctions.HalfEfficiency.Discretization.Masses
import Auctions.HalfEfficiency.Discretization.Regular
import Auctions.HalfEfficiency.Discretization.StepRule
import Auctions.HalfEfficiency.Discretization.Surplus
import Auctions.HalfEfficiency.DualBound
import Auctions.HalfEfficiency.Duality.Convex
import Auctions.HalfEfficiency.Duality.InterimMonotone
import Auctions.HalfEfficiency.Duality.Separation
import Auctions.HalfEfficiency.Duality.Slater
import Auctions.HalfEfficiency.FirstBest
import Auctions.HalfEfficiency.LowerBound
import Auctions.HalfEfficiency.LowerBoundAll
import Auctions.HalfEfficiency.LowerBoundGeneral
import Auctions.HalfEfficiency.LowerBoundMirror
import Auctions.HalfEfficiency.LowerBoundRegular
import Auctions.HalfEfficiency.TightEstimates
import Auctions.HalfEfficiency.TightFamily
import Auctions.HalfEfficiency.TightPair
import Auctions.HalfEfficiency.Tightness
import Auctions.MeasureTheory.Argmax
import Auctions.MeasureTheory.Chebyshev
import Auctions.MeasureTheory.CondReal
import Auctions.MeasureTheory.LayerCake
import Auctions.MeasureTheory.PiUpdate
import Auctions.MeasureTheory.PrimitiveExpectation
import Auctions.MeasureTheory.SecondMoment
import Auctions.MeasureTheory.SignChange
import Auctions.Mechanism.AGV
import Auctions.Mechanism.Balanced
import Auctions.Mechanism.Basic
import Auctions.Mechanism.Envelope
import Auctions.Mechanism.Environment
import Auctions.Mechanism.ExAnteBudget
import Auctions.Mechanism.Favorite
import Auctions.Mechanism.FewAgents
import Auctions.Mechanism.Finite
import Auctions.Mechanism.InterimWelfare
import Auctions.Mechanism.KrishnaPerry
import Auctions.Mechanism.OwnType
import Auctions.Mechanism.PayoffEquivalence
import Auctions.Mechanism.SingleObject
import Auctions.Mechanism.Ties
import Auctions.Mechanism.VCG
import Auctions.Mechanism.Value
import Auctions.Mechanism.WeakBudgetBalance
import Auctions.Mechanism.Welfare
import Auctions.Partnership.Atomless
import Auctions.Partnership.Basic
import Auctions.Partnership.Condition
import Auctions.Partnership.DissolvableSet
import Auctions.Partnership.EfficientRule
import Auctions.Partnership.EfficientShare
import Auctions.Partnership.Extremal.Cdf
import Auctions.Partnership.Extremal.Closed
import Auctions.Partnership.Extremal.Dual
import Auctions.Partnership.Extremal.Enclosure
import Auctions.Partnership.Extremal.FirstBest
import Auctions.Partnership.Extremal.Law
import Auctions.Partnership.Extremal.Main
import Auctions.Partnership.Extremal.Minimum
import Auctions.Partnership.Extremal.Moments
import Auctions.Partnership.Extremal.Numeric
import Auctions.Partnership.Extremal.Series
import Auctions.Partnership.Finite.Model
import Auctions.Partnership.Finite.Cum
import Auctions.Partnership.Finite.Duality
import Auctions.Partnership.Finite.Rent
import Auctions.Partnership.Finite.RentAnchor
import Auctions.Partnership.Finite.RentUtility
import Auctions.Partnership.Finite.Rules
import Auctions.Partnership.Finite.RulesTopology
import Auctions.Partnership.Finite.Saddle
import Auctions.Partnership.Finite.SecondBest
import Auctions.Partnership.Finite.SideRent
import Auctions.Partnership.Finite.Kernel
import Auctions.Partnership.Finite.Threshold
import Auctions.Partnership.Finite.ThresholdNeg
import Auctions.Partnership.Finite.ThresholdPos
import Auctions.Partnership.Finite.Virtual
import Auctions.Partnership.Finite.VirtualMap
import Auctions.Partnership.Finite.Contraction
import Auctions.Partnership.Finite.Contraction.Atomic
import Auctions.Partnership.Finite.Contraction.Atoms
import Auctions.Partnership.Finite.Contraction.Block
import Auctions.Partnership.Finite.Contraction.Flow
import Auctions.Partnership.Finite.Contraction.Index
import Auctions.Partnership.Finite.Contraction.Negative
import Auctions.Partnership.Finite.Contraction.Positive
import Auctions.Partnership.Finite.Contraction.Stretch
import Auctions.Partnership.Finite.Regular
import Auctions.Partnership.Finite.Regular.Dominated
import Auctions.Partnership.Finite.Regular.LevelIntegral
import Auctions.Partnership.Finite.Regular.Levels
import Auctions.Partnership.Finite.Regular.Mixing
import Auctions.Partnership.Finite.Regular.Mixture
import Auctions.Partnership.Finite.Regular.Pair
import Auctions.Partnership.Finite.Ironing
import Auctions.Partnership.Finite.Ironing.Abel
import Auctions.Partnership.Finite.Ironing.Characterization
import Auctions.Partnership.Finite.Ironing.Projection
import Auctions.Partnership.Finite.Ironing.Variational
import Auctions.Partnership.Finite.Vertex
import Auctions.Partnership.Finite.Vertex.Extreme
import Auctions.Partnership.Finite.Vertex.Merge
import Auctions.Partnership.Finite.Vertex.MergeVirtual
import Auctions.Partnership.Finite.Vertex.Polytope
import Auctions.Partnership.Finite.Vertex.RunEnds
import Auctions.Partnership.Finite.Vertex.Runs
import Auctions.Partnership.Finite.Vertex.Tight
import Auctions.Partnership.Finite.Main
import Auctions.Partnership.General
import Auctions.Partnership.HalfEfficiency
import Auctions.Partnership.Law.Anchored
import Auctions.Partnership.Law.Basic
import Auctions.Partnership.Law.Density
import Auctions.Partnership.Law.EfficientRule
import Auctions.Partnership.Law.EfficientShare
import Auctions.Partnership.Law.GapPrice
import Auctions.Partnership.Law.LayerCake
import Auctions.Partnership.Law.Median
import Auctions.Partnership.Law.MedianSplit
import Auctions.Partnership.Law.MedianSplitBudget
import Auctions.Partnership.Law.MedianSplitGains
import Auctions.Partnership.Law.Mixing
import Auctions.Partnership.Law.NetGain
import Auctions.Partnership.Law.PostedGains
import Auctions.Partnership.Law.PostedPrice
import Auctions.Partnership.Law.Prior
import Auctions.Partnership.Law.Quantile
import Auctions.Partnership.Law.Ratio
import Auctions.Partnership.Law.Rent
import Auctions.Partnership.Law.Relabel
import Auctions.Partnership.Law.SevenEighths
import Auctions.Partnership.Law.Surplus
import Auctions.Partnership.Law.SurplusDefs
import Auctions.Partnership.Law.SurplusMix
import Auctions.Partnership.Law.SurplusSlater
import Auctions.Partnership.Law.UniformBound
import Auctions.Partnership.Main
import Auctions.Partnership.Mixing
import Auctions.Partnership.NetGain
import Auctions.Partnership.Relabel
import Auctions.Partnership.Scalar.Defs
import Auctions.Partnership.Scalar.BinomBounds
import Auctions.Partnership.Scalar.JBasic
import Auctions.Partnership.Scalar.JSeries
import Auctions.Partnership.Scalar.PowerIntegral
import Auctions.Partnership.Scalar.Pair
import Auctions.Partnership.Scalar.PairInterior
import Auctions.Partnership.Scalar.Potential
import Auctions.Partnership.Scalar.PowerMeasure
import Auctions.Partnership.Scalar.Boundary
import Auctions.Partnership.Scalar.Bounds
import Auctions.Partnership.Scalar.Diagonal
import Auctions.Partnership.Scalar.MassHalf
import Auctions.Partnership.Scalar.Overlap
import Auctions.Partnership.Scalar.Reverse
import Auctions.Partnership.Scalar.Slope
import Auctions.Partnership.Scalar.Survival
import Auctions.Partnership.Scalar.Antidiagonal
import Auctions.Partnership.Scalar.Continuity
import Auctions.Partnership.Scalar.Derivatives
import Auctions.Partnership.Scalar.HintCalculus
import Auctions.Partnership.Scalar.DerivK
import Auctions.Partnership.Scalar.HarmBounds
import Auctions.Partnership.Scalar.JDerivK
import Auctions.Partnership.Scalar.JKBasic
import Auctions.Partnership.Scalar.JSeriesK
import Auctions.Partnership.Scalar.Cover.Assemble
import Auctions.Partnership.Scalar.Cover.Basic
import Auctions.Partnership.Scalar.Cover.Conv.Leaves00
import Auctions.Partnership.Scalar.Cover.Conv.Tree
import Auctions.Partnership.Scalar.Cover.Diag.Leaves00
import Auctions.Partnership.Scalar.Cover.Diag.Leaves01
import Auctions.Partnership.Scalar.Cover.Diag.Leaves02
import Auctions.Partnership.Scalar.Cover.Diag.Leaves03
import Auctions.Partnership.Scalar.Cover.Diag.Tree
import Auctions.Partnership.Scalar.Cover.OuterHighA.Leaves00
import Auctions.Partnership.Scalar.Cover.OuterHighA.Leaves01
import Auctions.Partnership.Scalar.Cover.OuterHighA.Tree
import Auctions.Partnership.Scalar.Cover.OuterHighB.Leaves00
import Auctions.Partnership.Scalar.Cover.OuterHighB.Leaves01
import Auctions.Partnership.Scalar.Cover.OuterHighB.Leaves02
import Auctions.Partnership.Scalar.Cover.OuterHighB.Tree
import Auctions.Partnership.Scalar.Cover.OuterHighC.Leaves00
import Auctions.Partnership.Scalar.Cover.OuterHighC.Tree
import Auctions.Partnership.Scalar.Cover.OuterLow.Leaves00
import Auctions.Partnership.Scalar.Cover.OuterLow.Leaves01
import Auctions.Partnership.Scalar.Cover.OuterLow.Leaves02
import Auctions.Partnership.Scalar.Cover.OuterLow.Tree
import Auctions.Partnership.Scalar.Cover.OuterMidLeft.Leaves00
import Auctions.Partnership.Scalar.Cover.OuterMidLeft.Leaves01
import Auctions.Partnership.Scalar.Cover.OuterMidLeft.Leaves02
import Auctions.Partnership.Scalar.Cover.OuterMidLeft.Tree
import Auctions.Partnership.Scalar.Cover.OuterMidRight.Leaves00
import Auctions.Partnership.Scalar.Cover.OuterMidRight.Tree
import Auctions.Partnership.Scalar.Cover.OuterMidTop.Leaves00
import Auctions.Partnership.Scalar.Cover.OuterMidTop.Leaves01
import Auctions.Partnership.Scalar.Cover.OuterMidTop.Tree
import Auctions.Partnership.Scalar.Eval.Formula
import Auctions.Partnership.Scalar.Eval.JSum
import Auctions.Partnership.Scalar.Eval.Leaf
import Auctions.Partnership.Scalar.Eval.Real
import Auctions.Partnership.Scalar.Eval.Sound
import Auctions.Partnership.Scalar.Eval.SoundPre
import Auctions.Partnership.Scalar.Main
import Auctions.Partnership.Scalar.Ratio
import Auctions.Partnership.Sharp.BridgeWeights
import Auctions.Partnership.Sharp.BridgeRows
import Auctions.Partnership.Sharp.BridgeSlope
import Auctions.Partnership.Sharp.BridgeEnvelope
import Auctions.Partnership.Sharp.BridgeRule
import Auctions.Partnership.Sharp.FiniteBridge
import Auctions.Partnership.Sharp.Cells
import Auctions.Partnership.Sharp.CoarseRent
import Auctions.Partnership.Sharp.CoarseRule
import Auctions.Partnership.Sharp.Coarsening
import Auctions.Partnership.Sharp.MonotoneShift
import Auctions.Partnership.Sharp.Reduction
import Auctions.Partnership.Sharp.Main
import Auctions.Partnership.SpecialCases
import Auctions.Partnership.TradingMechanism
import Auctions.Partnership.TwoLot
import Auctions.Partnership.TwoPartner
import Auctions.Partnership.UniformBound
import Auctions.Partnership.WorstOffType
import Auctions.PublicGood.Basic
import Auctions.PublicGood.Bound
import Auctions.PublicGood.Centred
import Auctions.PublicGood.Constant
import Auctions.PublicGood.Efficient
import Auctions.PublicGood.EfficientHeterogeneous
import Auctions.PublicGood.General.Bound
import Auctions.PublicGood.General.Continuous
import Auctions.PublicGood.General.HazardLaw
import Auctions.PublicGood.General.Limit
import Auctions.PublicGood.General.LowerBoundedDensity
import Auctions.PublicGood.General.LowerBoundedLaw
import Auctions.PublicGood.General.Revenue
import Auctions.PublicGood.Limit
import Auctions.PublicGood.MailathPostlewaite
import Auctions.PublicGood.Revenue
import Auctions.PublicGood.Settlement.Basic
import Auctions.PublicGood.Settlement.Bound
import Auctions.PublicGood.Settlement.Efficiency
import Auctions.PublicGood.Settlement.Welfare
import Auctions.PublicGood.Settlement.WelfareLimit
import Auctions.PublicGood.Subsidy
import Auctions.Probability.CdfLeft
import Auctions.Probability.CdfLine
import Auctions.Probability.CdfTail
import Auctions.Probability.CellIntegral
import Auctions.Probability.DensityBound
import Auctions.Probability.FiniteSupport
import Auctions.Probability.LawIntegral
import Auctions.Probability.MaxDistribution
import Auctions.Probability.MaxExpectation
import Auctions.Probability.Reflect
import Auctions.Probability.ReflectLaw
import Auctions.Probability.ValueDistribution
import Auctions.Probability.ValueLaw
import Auctions.Probability.VirtualCostMoments
import Auctions.Probability.VirtualMoments
import Auctions.Probability.VirtualType
import Auctions.SymmetricAuction.Basic
import Auctions.SymmetricAuction.FirstPrice
import Auctions.SymmetricAuction.FirstPriceBid
import Auctions.SymmetricAuction.FirstPriceEquilibrium
import Auctions.SymmetricAuction.Independent
import Auctions.SymmetricAuction.RevenueRanking
import Auctions.SymmetricAuction.SecondPrice
import Auctions.SymmetricAuction.StrictRanking
import Auctions.SymmetricAuction.Unnormalized

/-!
# Auctions: efficient mechanism design over continuous type spaces

This library formalizes results on efficient and second-best mechanisms when every agent has a
private one-dimensional type drawn independently from a probability law on an interval, the set
of alternatives is a measurable space, and values are affine in the own type.  It also contains
the theory of Milgrom and Weber of symmetric auctions in which the bidders' signals are
affiliated, and so need not be independent.

The main results are the theorems of Krishna and Perry (also Williams) in
`Auctions.Mechanism.KrishnaPerry`: the generalized VCG mechanism maximizes expected payments
among efficient, Bayesian incentive compatible, interim individually rational mechanisms, and
such a mechanism can balance the budget ex post if and only if the generalized VCG mechanism
runs an expected surplus.

As an application, `Auctions.Partnership.Main` proves the theorems of Cramton, Gibbons and
Klemperer on dissolving a partnership: a partnership can be dissolved efficiently if and only
if their integral condition holds; equal shares satisfy it and sole ownership violates it; the
set of share vectors that satisfy it is convex and symmetric
(`Auctions.Partnership.DissolvableSet`).

For bilateral trade, the modules `Auctions.BilateralTrade.*` prove the theorems of Myerson and
Satterthwaite (1983).  Theorem 1 (`Auctions.BilateralTrade.Implementable`): a trade rule is
implemented by an incentive compatible, interim individually rational, ex post budget balanced
mechanism if and only if the seller's interim probability of trade is nonincreasing, the
buyer's is nondecreasing, and the virtual surplus is nonnegative.  Theorem 2
(`Auctions.BilateralTrade.SecondBest`, `Auctions.BilateralTrade.Existence`,
`Auctions.BilateralTrade.Overlap`): no such mechanism has larger expected gains from trade than
a trade rule `p^α`, `α ∈ [0, 1]`, with zero virtual surplus, with no regularity assumption;
under regularity and `B.lo ≤ S.hi` such an `α` and a mechanism implementing `p^α` exist, and
`0 < α < 1` when the supports overlap.  With uniform types the linear equilibrium of the
Chatterjee–Samuelson double auction attains the second best, expected gains `9 / 64`
(`Auctions.Examples.UniformDoubleAuction`).

The modules `Auctions.HalfEfficiency.*` compare the second-best gains from trade with the first
best, after Liu, Qin, Ren and Wang, *Second-Best Bilateral Trade is 1/2 Efficient*
(arXiv:2606.03849).  The first best `firstBest` and the second best `secondBest` satisfy
`0 ≤ secondBest ≤ firstBest`, and weak budget balance gives the same second best
(`Auctions.HalfEfficiency.Benchmarks`); for every multiplier `α ∈ [0, 1]`,
`(1 - α) * secondBest` is at most the expected positive part of the virtual gain at `α`, with no
regularity (`Auctions.HalfEfficiency.DualBound`).  For every `ε > 0` some pair of distributions
with continuous positive densities on `[0, 1]` has `0 < firstBest` and
`secondBest ≤ (1 / 2 + ε) * firstBest`, also for weakly budget balanced mechanisms, so no
constant above `1 / 2` works for all pairs (`Auctions.HalfEfficiency.Tightness`).  The proof of
tightness takes a different, shorter route than the paper (the duality bound on a smoothed
family of densities) without formalizing the paper's closed forms.  The lower bound
`firstBest / 2 ≤ secondBest` is proved for sellers with a nondecreasing virtual cost and any
buyer, both with densities (`half_firstBest_le_secondBest_of_monotoneOn` in
`Auctions.HalfEfficiency.LowerBoundRegular`).  The proof has two parts: a reduction to a
discrete statement, `Discrete.HasCertificate` (`Auctions.HalfEfficiency.LowerBound`: the
discrete model, strong duality for the second best by separation, and the discretization on a
grid), and a proof of that statement (`Discrete.hasCertificate` in
`Auctions.HalfEfficiency.Certificate.Certificate`).  The certificate is not obtained by the
paper's greedy algorithm but by an induction on the size of the seller's support.  By the
mirror symmetry of bilateral trade (`Auctions.BilateralTrade.Mirror`: the seller's cost becomes
`c` minus the buyer's value and conversely), the bound also holds for buyers with a
nondecreasing virtual value and any seller (`Auctions.HalfEfficiency.LowerBoundMirror`).  The
lower bound for all pairs, with no regularity, is `half_firstBest_le_secondBest` in
`Auctions.HalfEfficiency.LowerBoundAll`: the reduction is repeated for rules that may trade
above the diagonal (`Auctions.HalfEfficiency.LowerBoundGeneral`), and the certificate without
regularity (`Discrete.hasGeneralCertificate`, `Discrete.hasCertificate_of_nonneg` in
`Auctions.HalfEfficiency.Certificate.CertificateAll`) applies the regular case once to a seller
on a finer grid that follows the lower hull of the seller's cumulative virtual cost.  The two
regular cases remain as special cases with their own, shorter proofs.

For public goods, the modules `Auctions.PublicGood.*` contain the free-rider theorem of Mailath
and Postlewaite (1990): the first part of their Theorem 2, for continuous densities and without
its regularity condition.  An incentive compatible, individually rational
mechanism collects at most the expected virtual surplus of its provision rule
(`Auctions.PublicGood.Revenue`).  Hence, if expected payments must cover a cost that exceeds
the sum of the lowest values, the good is provided with probability at most the sum of the
variances of the virtual values divided by the square of the excess; with `n` identically
distributed agents and a cost of `c` per agent this is of order `1 / n`
(`Auctions.PublicGood.Bound`), so the provision probability tends to zero as `n` grows
(`Auctions.PublicGood.Limit`, also for different distributions with bounded variances), even
when the cost per agent is below the mean value and efficient provision has probability
tending to one (`Auctions.PublicGood.Efficient`).  With uniform values the bound is
`1 / (3 * n * c ^ 2)` (`Auctions.Examples.UniformPublicGood`).

Theorem 2 of Mailath and Postlewaite is also proved as printed, for continuous densities.  A
density bounded below by `κ > 0` gives a virtual value of variance at most `1 / κ ^ 2`
(`Auctions.Probability.DensityBound`).  So, under their conditions (ii) and (iv) alone (the
cost exceeds the sum of the lowest values by at least `n * ε`), the supremum of the provision
probability over incentive compatible, individually rational mechanisms that cover the cost is
at most `1 / (κ ^ 2 * ε ^ 2 * n)` and tends to zero (`Auctions.PublicGood.MailathPostlewaite`);
under (ii) and (v) efficient provision has probability tending to one, also for different
distributions (`Auctions.PublicGood.EfficientHeterogeneous`); and the first part of their
Corollary on per-capita subsidies follows from (ii) alone (`Auctions.PublicGood.Subsidy`).
The first part of Theorem 2 also holds for densities that need not be continuous
(`Auctions.PublicGood.General.*`): the revenue identity, the bound and the limit hold for value
laws with a square integrable hazard term (`Auctions.PublicGood.General.HazardLaw`), which
include measurable densities bounded below by `κ > 0`
(`Auctions.PublicGood.General.LowerBoundedDensity`) and laws that dominate `κ` times Lebesgue
measure on their interval, atoms allowed (`Auctions.PublicGood.General.LowerBoundedLaw`).
Rob (1989) studies the settlement of pollution claims: residents with private damages, and a
firm that operates a plant if a settlement is reached.  The change of sign that turns damages
into negative values makes it a public-good problem (`Auctions.PublicGood.Settlement.Basic`).
With identically distributed damages on `[x̲, x̄]`, of mean `μ`, and a profit `r < x̄` per
resident, every incentive compatible, individually rational mechanism with nonnegative
expected profit operates the plant with probability at most `τ² / (n * (x̄ - r) ^ 2)`, with
`τ²` the variance of the virtual cost (`Auctions.PublicGood.Settlement.Bound`).  For
`μ < r < x̄` his Theorems 2 and 3 follow, for his rule and for every such mechanism, Theorem 3
with the explicit bound `(x̄ - x̲) * τ² / (n * (x̄ - r) ^ 2 * (r - μ))`
(`Auctions.PublicGood.Settlement.Efficiency`, `Auctions.PublicGood.Settlement.WelfareLimit`).
Rob imposes no budget constraint on the firm, so nonnegative expected profit is a hypothesis
here.  The range `r ≤ μ` of his Theorems 2 and 3, his Theorem 4, and the second part of the
Corollary of Mailath and Postlewaite are not covered.

For symmetric auctions with affiliated signals, the modules `Auctions.Affiliation.*` and
`Auctions.SymmetricAuction.*` contain the theory of Milgrom and Weber (1982) in the reduced
form of Krishna, *Auction Theory*, Chapter 6: a bidder's own signal and the highest rival
signal have a continuous joint density on a square, positive where the rival signal is
positive and affiliated when it is log-supermodular.  The theorems are about one bidder's best
reply when the rivals use the same strategy, which is a symmetric equilibrium in a symmetric
model.  Affiliation orders the conditional distributions by the reverse hazard rate
and by first-order stochastic dominance (`Auctions.Affiliation.StochasticOrder`); bidding
`v x x` is an equilibrium of the second-price auction (`Auctions.SymmetricAuction.SecondPrice`);
the strategy `∫ v y y dL(y | x)` is an equilibrium of the first-price auction
(`Auctions.SymmetricAuction.FirstPrice`, `Auctions.SymmetricAuction.FirstPriceEquilibrium`);
every type expects to pay at least as much in the second-price auction, so its expected revenue
is at least as high (`Auctions.SymmetricAuction.RevenueRanking`), with equality for independent
signals (`Auctions.SymmetricAuction.Independent`) and strict inequality under strict
affiliation (`Auctions.SymmetricAuction.StrictRanking`).  The density `1 + x * y` on the unit
square is an example of strict affiliation (`Auctions.Examples.AffiliatedExample`); the same
module treats independent uniform signals, for two bidders and, through the density `2 * y`
of the reduced form, for three.  The passage from an `n`-bidder model to the reduced form is
not formalized, and uniqueness of the equilibria is not claimed.

Beyond the statements of the sources, and with no claim that they are new, the library proves:
Proposition 5.6 for any number of agents (`Auctions.Mechanism.FewAgents`); the theorem of
Cramton, Gibbons and Klemperer for an arbitrary law of the valuations, with the condition
written in distribution functions (`Auctions.Partnership.General`,
`Auctions.Partnership.Atomless`); and the first-price results without the normalization
`v 0 0 = 0` (`Auctions.SymmetricAuction.Unnormalized`).  It also shows that the agent-by-agent
form of Proposition 5.5 needs its hypothesis on ties: the generalized VCG mechanism of an
efficient rule `k` collects the most from agent `i` if and only if `k` gives agent `i` the
largest expected value among measurable efficient rules, and when two efficient rules give an
agent different expected values no mechanism maximizes every agent's expected payment
(`Auctions.Mechanism.Ties`).  Two examples make this concrete: an environment in which every
alternative is efficient (`Auctions.Mechanism.Favorite`) and a single object whose two bidders
tie with probability one (`Auctions.Examples.TiedAuction`,
`Auctions.Examples.TiedAuctionPayments`).  Several numbers of the examples are theorems as
well: first-best gains `1 / 6` and the ratio `27 / 32` for uniform bilateral trade
(`Auctions.Examples.UniformFirstBest`), efficient provision with probability at least
`74 / 75` for 100 uniform agents (`Auctions.Examples.UniformPublicGoodBound`), and
`b₁ 1 = 2 √6 / 9 < 5 / 9` and `14 / 75` in the affiliated example
(`Auctions.Examples.AffiliatedClosedForm`).

## Layout

Measure theory and analysis, independent of economics:

* `Auctions.MeasureTheory.PiUpdate` — interim expectations
  `∫ θ, f (Function.update θ i s) ∂Measure.pi μ` on a product of probability spaces and the
  tower property.
* `Auctions.MeasureTheory.Argmax` — measurable choice of a maximizer among finitely many
  measurable functions.
* `Auctions.Analysis.SubgradientSandwich` — two real functions on an interval with a common
  subgradient selection differ by a constant.
* `Auctions.Analysis.MonotonePrimitive` — the primitive of a monotone function has it as a
  subgradient selection; the envelope formula at every point.
* `Auctions.Analysis.ParametricPrimitive` — the partial primitive of a function continuous on a
  rectangle is continuous on the rectangle.
* `Auctions.Analysis.DeviationPayoff` — monotonicity of a deviation value from the sign of its
  derivative on an open interval.
* `Auctions.Analysis.IntegratingFactor`, `Auctions.Analysis.FactorAverage` — the integrating
  factor of a linear differential equation with a coefficient that is not integrable at `0`,
  and the solution as an average against it.
* `Auctions.MeasureTheory.SignChange` — a function that changes sign once has its largest
  integral over the set where it is nonnegative.
* `Auctions.MeasureTheory.PrimitiveExpectation` — the expectation of a primitive as an integral
  against a tail probability (one exchange of integrals, no density).
* `Auctions.MeasureTheory.LayerCake` — the expectation of a bounded random variable through its
  distribution function.
* `Auctions.MeasureTheory.SecondMoment` — a second-moment bound and the Cauchy–Schwarz
  inequality for a weight in `[0, 1]`; moments of sums of functions of independent coordinates;
  Chebyshev's inequality below the mean.
* `Auctions.Probability.ValueDistribution` — distributions of valuations with a continuous
  positive density on an interval.
* `Auctions.Probability.LawIntegral` — integrals against the law of a valuation; no atoms.
* `Auctions.Probability.VirtualType` — hazard terms, virtual costs and virtual values.
* `Auctions.Probability.VirtualMoments` — the virtual value is bounded, with mean the lowest
  valuation; its variance.
* `Auctions.Probability.MaxDistribution`, `Auctions.Probability.MaxExpectation` — the
  distribution and the expectation of the highest of independent valuations.

Mechanism design:

* `Auctions.Mechanism.Environment` — environments: type intervals, type laws, the prior, the
  type box.
* `Auctions.Mechanism.Value` — values, welfare, efficient allocation rules, interim slopes.
* `Auctions.Mechanism.Basic` — direct mechanisms; Bayesian and dominant-strategy incentive
  compatibility, interim individual rationality, ex post budget balance.
* `Auctions.Mechanism.Welfare` — maximal welfare: Lipschitz continuity, measurability,
  integrability.
* `Auctions.Mechanism.InterimWelfare` — interim welfare, worst-off types, the VCG surplus.
* `Auctions.Mechanism.PayoffEquivalence` — payoff equivalence for efficient Bayesian incentive
  compatible mechanisms and the resulting bounds on expected payments.
* `Auctions.Mechanism.VCG` — the VCG mechanism with a basis.
* `Auctions.Mechanism.AGV` — the expected-externality mechanism and its budget balance.
* `Auctions.Mechanism.Balanced` — incentive compatibility of the expected-externality mechanism
  and the adjusted mechanism that is individually rational when the VCG surplus is nonnegative.
* `Auctions.Mechanism.KrishnaPerry` — the headline theorems (Krishna, *Auction Theory*,
  Propositions 5.5 and 5.6).
* `Auctions.Mechanism.Finite` — the corollaries for a finite set of alternatives.
* `Auctions.Mechanism.SingleObject` — a single object and atomless type laws: Proposition 5.5
  agent by agent.
* `Auctions.Mechanism.FewAgents` — Proposition 5.6 for any number of agents: with at most one
  agent the mechanism that charges nothing replaces the expected-externality mechanism.
* `Auctions.Mechanism.Ties` — how the generalized VCG payment of one agent depends on the
  efficient rule; when ties matter, no mechanism maximizes every agent's expected payment.
* `Auctions.Mechanism.Favorite` — an environment in which every alternative is efficient and
  the generalized VCG payments of the constant rules are computed, for arbitrary type laws.
* `Auctions.Mechanism.Envelope` — incentive compatibility as monotone interim slopes plus the
  envelope formula, at every type; envelope payments.
* `Auctions.Mechanism.OwnType` — conditioning on the own type: an allocation weighted by a
  function of the own type, through the interim slope.

Partnerships (Cramton, Gibbons and Klemperer):

* `Auctions.Partnership.Basic` — partnerships as environments; the welfare formula and the
  efficient rule.
* `Auctions.Partnership.WorstOffType` — interim welfare and the worst-off valuation.
* `Auctions.Partnership.Condition` — the VCG surplus of a partnership is the
  Cramton–Gibbons–Klemperer sum.
* `Auctions.Partnership.SpecialCases` — the sum for equal shares and for a single owner.
* `Auctions.Partnership.TradingMechanism` — the dissolution problem in the paper's terms.
* `Auctions.Partnership.Main` — the headline theorems (their Theorem 1, the equal-shares case
  of Proposition 1, and Proposition 2).
* `Auctions.Partnership.DissolvableSet` — their Proposition 1: the set of dissolvable share
  vectors is nonempty, convex, symmetric and contains the equal-shares vector.
* `Auctions.Probability.ValueLaw` — laws of valuations on an interval without a density, and
  the expected highest of independent valuations in terms of the distribution function.
* `Auctions.Partnership.General` — their Theorem 1 for an arbitrary law of the valuations
  (atoms allowed, one partner allowed), with the condition written in distribution functions.
* `Auctions.Partnership.Atomless` — the atomless case, where the worst-off valuations solve
  `F v ^ (n - 1) = rᵢ`, and the link with the density case.

Bilateral trade (Myerson and Satterthwaite; Chatterjee and Samuelson):

* `Auctions.BilateralTrade.Basic` — the environment: a seller, a buyer, probabilities of trade;
  interim probabilities of trade and expected gains from trade.
* `Auctions.BilateralTrade.VirtualSurplus` — virtual gains and the virtual surplus of a trade
  rule.
* `Auctions.BilateralTrade.WorstOff` — monotone interim probabilities of trade; the worst-off
  types.
* `Auctions.BilateralTrade.Identity` — the virtual surplus identity.
* `Auctions.BilateralTrade.EnvelopeMechanism`, `Auctions.BilateralTrade.Implementable` — their
  Theorem 1: the implementable trade rules.
* `Auctions.BilateralTrade.TradeRule` — the trade rules that maximize virtual gains and the
  Lagrangian inequality.
* `Auctions.BilateralTrade.Continuity` — continuity of the virtual surplus in the multiplier.
* `Auctions.BilateralTrade.SecondBest` — their Theorem 2, optimality.
* `Auctions.BilateralTrade.Pivot` — the pivot mechanism; the efficient rule runs a deficit.
* `Auctions.BilateralTrade.Existence`, `Auctions.BilateralTrade.Overlap` — their Theorem 2,
  existence of the second-best mechanism; the multiplier is interior under overlap.
* `Auctions.BilateralTrade.DoubleAuction` — the split-the-difference double auction, Bayesian
  Nash equilibria and the induced direct mechanism.
* `Auctions.BilateralTrade.Mirror` — the mirror symmetry: exchanging and reflecting the two
  traders leaves the first and second bests unchanged.

First-best and second-best gains from trade, tightness of the constant `1 / 2`, and the lower
bound of one half (after Liu, Qin, Ren and Wang, *Second-Best
Bilateral Trade is 1/2 Efficient*, arXiv:2606.03849).  The benchmarks, weak duality and
tightness are proved.  The lower bound `firstBest / 2 ≤ secondBest` is proved for sellers with a
nondecreasing virtual cost and any buyer: it is reduced to a discrete statement
(`Discrete.HasCertificate`), and that statement is proved by induction on the size of the
seller's support.  The lower bound for all pairs is proved through a certificate without
regularity.

* `Auctions.Probability.CdfTail` — the distribution function off the interval; the expected
  excess over a threshold.
* `Auctions.Probability.Reflect` — the reflection `c - v` of a value distribution; it exchanges
  virtual costs and virtual values.
* `Auctions.Analysis.PositivePartSq` — the square of the positive part is differentiable.
* `Auctions.Mechanism.WeakBudgetBalance` — weak budget balance: payments sum to a nonnegative
  amount.
* `Auctions.BilateralTrade.WeakBudgetBalance` — in bilateral trade, weak and ex post budget
  balance implement the same trade rules.
* `Auctions.HalfEfficiency.Benchmarks` — `firstBest`, `secondBest` and their basic properties;
  the second best is the same under weak budget balance.
* `Auctions.HalfEfficiency.FirstBest` — the layer-cake formula for the first best.
* `Auctions.HalfEfficiency.DualBound` — weak duality: an upper bound on the second best from any
  multiplier, with no regularity.
* `Auctions.HalfEfficiency.TightFamily`, `Auctions.HalfEfficiency.TightEstimates` — the functions
  of the tight family and their estimates.
* `Auctions.HalfEfficiency.TightPair` — the tight pair of distributions: constant virtual cost
  and virtual value away from the smeared atoms.
* `Auctions.HalfEfficiency.Tightness` — for every `ε > 0` a pair of densities on `[0, 1]` with
  `secondBest ≤ (1 / 2 + ε) * firstBest`; no constant above `1 / 2` works, for budget balanced
  and for weakly budget balanced mechanisms.
* `Auctions.HalfEfficiency.Discrete.Model`, `Auctions.HalfEfficiency.Discrete.Identity` — the
  discrete model on a uniform grid, the statement of the certificate property, and the
  buyer-wise decomposition of the discrete Lagrangian.
* `Auctions.Analysis.PlanarDuality` — Lagrangian duality in the plane with a Slater point.
* `Auctions.HalfEfficiency.Duality.InterimMonotone`, `Auctions.HalfEfficiency.Duality.Convex`,
  `Auctions.HalfEfficiency.Duality.Slater`, `Auctions.HalfEfficiency.Duality.Separation` —
  interim-monotone trade rules, their mixtures, a posted-price Slater point, and strong duality
  for the second best with no regularity.
* `Auctions.Probability.CellIntegral` — integrals of the virtual types over a cell.
* `Auctions.HalfEfficiency.Discretization.Grid`, `Auctions.HalfEfficiency.Discretization.Index`,
  `Auctions.HalfEfficiency.Discretization.Cells`, `Auctions.HalfEfficiency.Discretization.Masses`
  — a grid adapted to the seller, its index maps, cells and cell masses.
* `Auctions.HalfEfficiency.Discretization.StepRule`,
  `Auctions.HalfEfficiency.Discretization.CellFormula` — the step rule of a discrete rule and
  the cell formula for its integrals.
* `Auctions.HalfEfficiency.Discretization.Gains`, `Auctions.HalfEfficiency.Discretization.Surplus`,
  `Auctions.HalfEfficiency.Discretization.FirstBest`,
  `Auctions.HalfEfficiency.Discretization.Regular` — the discretization inequalities for gains,
  virtual surplus and first best; monotone virtual cost gives weakly regular masses.
* `Auctions.HalfEfficiency.LowerBound` — the reduction of the lower bound to the certificate
  property.
* `Auctions.HalfEfficiency.Certificate.ThresholdRow`,
  `Auctions.HalfEfficiency.Certificate.VirtualSeq`, `Auctions.HalfEfficiency.Certificate.Masses` —
  threshold rows and the row identity; the virtual sequence; mass solutions and the rule they
  define.
* `Auctions.HalfEfficiency.Certificate.Merge`, `Auctions.HalfEfficiency.Certificate.Splice` —
  merging the two lowest seller types and splicing a solution of the merged seller.
* `Auctions.HalfEfficiency.Certificate.DecayProd`,
  `Auctions.HalfEfficiency.Certificate.Comparison`, `Auctions.HalfEfficiency.Certificate.Crossing`,
  `Auctions.HalfEfficiency.Certificate.CoreInequality` — closed forms, the comparison sequence
  with constant virtual cost, two single-crossing lemmas, and the core inequality.
* `Auctions.HalfEfficiency.Certificate.Certificate` — existence of a mass solution and the
  certificate property.
* `Auctions.HalfEfficiency.LowerBoundRegular` — the lower bound for sellers with nondecreasing
  virtual cost.
* `Auctions.HalfEfficiency.LowerBoundMirror` — the lower bound for buyers with nondecreasing
  virtual value, and for pairs in which one of the two traders is regular in this sense.
* `Auctions.HalfEfficiency.Discrete.General`, `Auctions.HalfEfficiency.Certificate.General`,
  `Auctions.HalfEfficiency.LowerBoundGeneral` — rules that may trade above the diagonal, cutting
  them to the triangle, and the reduction of the lower bound for all pairs to the general
  certificate property.
* `Auctions.HalfEfficiency.Certificate.CumCost`, `Auctions.HalfEfficiency.Certificate.Hull`,
  `Auctions.HalfEfficiency.Certificate.ChainCost`, `Auctions.HalfEfficiency.Certificate.Envelope`
  — the seller's cumulative virtual cost, its lower hull by gift wrapping, and the convex polygon
  through the hull vertices.
* `Auctions.HalfEfficiency.Certificate.Blocks`, `Auctions.HalfEfficiency.Certificate.IronedRow`
  — blocks of sellers between hull vertices and ironed rows.
* `Auctions.HalfEfficiency.Certificate.FineScheme`, `Auctions.HalfEfficiency.Certificate.FineMass`,
  `Auctions.HalfEfficiency.Certificate.FineComparison`,
  `Auctions.HalfEfficiency.Certificate.ConvexMinorant` — a weakly regular seller on a finer grid,
  the comparison of the two grids, and mass sequences for a convex minorant of the cost.
* `Auctions.HalfEfficiency.Certificate.CertificateAll` — the certificate without regularity.
* `Auctions.HalfEfficiency.LowerBoundAll` — the lower bound for all pairs.

Public goods (Mailath and Postlewaite):

* `Auctions.PublicGood.Basic` — the environment: provision probabilities, the provision
  probability and the virtual surplus of a provision rule, covering the cost ex ante.
* `Auctions.PublicGood.Constant` — constant mechanisms: the hypotheses are satisfiable, and the
  cost must exceed the sum of the lowest values.
* `Auctions.PublicGood.Revenue` — the revenue identity: expected payments are at most the
  expected virtual surplus.
* `Auctions.PublicGood.Centred` — the centred sum of virtual values and its second moment.
* `Auctions.PublicGood.Bound` — the bound on the provision probability, of order `1 / n`, also
  for different distributions.
* `Auctions.PublicGood.Limit` — the limit theorem: provision vanishes in large economies.
* `Auctions.PublicGood.Efficient` — the efficient benchmark: the threshold rule and the weak law
  of large numbers.

Public goods, the printed statements of Mailath and Postlewaite, and Rob's settlement model:

* `Auctions.MeasureTheory.Chebyshev` — Chebyshev's inequality for closed events below and above
  the mean, and the two tails of a sum of independent variables with bounded variances.
* `Auctions.MeasureTheory.CondReal` — conditional probabilities as ratios of real numbers.
* `Auctions.Probability.DensityBound` — densities bounded below: the length of the interval,
  the variance of the virtual value and of the value.
* `Auctions.Probability.ReflectLaw` — the law of a reflected distribution; the variance of its
  virtual value.
* `Auctions.Probability.VirtualCostMoments` — the virtual cost is bounded, with mean the
  highest valuation; the mean lies in the interval.
* `Auctions.PublicGood.MailathPostlewaite` — the maximum provision probability over feasible
  mechanisms; Theorem 2, first part, as printed.
* `Auctions.PublicGood.Subsidy` — per-capita subsidies: the Corollary, first part.
* `Auctions.PublicGood.EfficientHeterogeneous` — efficient provision for different
  distributions: Theorem 2, second part, as printed.
* `Auctions.PublicGood.Settlement.Basic` — Rob's settlement model as an environment, and its
  translation to a public-good problem by a change of sign.
* `Auctions.PublicGood.Settlement.Bound` — the bound of order `1 / n` on the probability of
  operating; Rob's profit-maximizing rule.
* `Auctions.PublicGood.Settlement.Efficiency` — Rob's Theorem 2 when the profit per resident
  exceeds the mean damage.
* `Auctions.PublicGood.Settlement.Welfare`, `Auctions.PublicGood.Settlement.WelfareLimit` —
  realized and potential gains from trade, the welfare identity, and Rob's Theorem 3 when the
  profit per resident exceeds the mean damage.

Public goods for values that need not have a continuous density:

* `Auctions.PublicGood.General.HazardLaw` — value laws with a square integrable hazard term;
  value distributions with continuous positive densities are among them.
* `Auctions.PublicGood.General.LowerBoundedDensity` — measurable densities bounded below by a
  positive constant, not necessarily continuous; their hazard laws.
* `Auctions.PublicGood.General.LowerBoundedLaw` — laws that dominate a multiple of Lebesgue
  measure on their interval, atoms allowed; their hazard laws.
* `Auctions.PublicGood.General.Revenue` — the environment and the revenue identity for
  hazard-law values.
* `Auctions.PublicGood.General.Bound` — the free-rider bound for hazard-law values.
* `Auctions.PublicGood.General.Continuous` — for continuous densities the hazard-law setting is
  that of `Auctions.PublicGood.Basic`.
* `Auctions.PublicGood.General.Limit` — the free-rider theorem for hazard-law values; Theorem 2,
  first part, for densities bounded below and for laws with atoms.

Examples:

* `Auctions.Examples.BilateralTrade` — the bilateral trade environment.
* `Auctions.Examples.UniformPartnership` — two partners with uniform valuations.
* `Auctions.Examples.UniformBilateralTrade` — uniform cost and value: virtual types, regularity.
* `Auctions.Examples.UniformLinearStrategies`, `Auctions.Examples.UniformBuyerBestResponse`,
  `Auctions.Examples.UniformSellerBestResponse` — the linear strategies of Chatterjee and
  Samuelson and the best responses to them.
* `Auctions.Examples.UniformDoubleAuction` — the linear equilibrium attains the second best:
  trade iff the value exceeds the cost by `1 / 4`, expected gains `9 / 64`.
* `Auctions.Examples.UniformPublicGood` — a public good with uniform values: the bound
  `1 / (3 * n * c ^ 2)`.
* `Auctions.Examples.AffiliatedExample` — the density `1 + x * y` on the unit square: strictly
  affiliated signals, both equilibria, the strict revenue ranking; independent uniform signals
  for two and three bidders, where the payments are equal.
* `Auctions.Examples.AffiliatedClosedForm` — closed forms in that example: the first-price
  strategy, the bid `2 √6 / 9` at the top signal against `5 / 9`, the expected second-price
  payment of a bidder `14 / 75`.
* `Auctions.Examples.TiedAuction`, `Auctions.Examples.TiedAuctionPayments` — two bidders whose
  values tie with probability one: the agent-by-agent payment bound of Proposition 5.5 fails
  without its hypothesis on ties; the same for two alternatives and uniform types.
* `Auctions.Examples.UniformFirstBest` — uniform cost and value: first-best gains `1 / 6`, so
  the second best realizes `27 / 32` of them.
* `Auctions.Examples.UniformPublicGoodBound` — uniform values: efficient provision has
  probability at least `1 - 1 / (12 * n * (1 / 2 - c) ^ 2)`, which is `74 / 75` for `n = 100`,
  `c = 1 / 4`.

Two-person partnerships with different value distributions (shares `r` and `1 - r`):

* `Auctions.Partnership.TwoPartner` — the environment, the first best and the second best.
* `Auctions.Partnership.TwoLot`, `Auctions.Partnership.Relabel` — the two-lot mechanism and
  exchanging the partners.
* `Auctions.Partnership.Mixing` — mixtures of dissolution mechanisms; the second best is concave
  in the share.
* `Auctions.Probability.CdfLine` — the distribution function on the whole line.
* `Auctions.Partnership.NetGain` — the first-best gain at a pair of values: supporting lines and
  subadditivity.
* `Auctions.Partnership.EfficientRule` — the efficient rule, maximal welfare and the VCG surplus
  of the dissolution environment.
* `Auctions.Partnership.EfficientShare` — the first best is attained at a common quantile; such
  a share exists for every pair of distributions.
* `Auctions.BilateralTrade.PostedPrice` — posted prices in bilateral trade and their gains.
* `Auctions.Partnership.UniformBound` — the lower bound
  `2 * √(1 - R) / (1 + √(1 - R)) * firstBest ≤ secondBest` with `R = max r (1 - r)`.
* `Auctions.Partnership.HalfEfficiency` — the reduction of a one-half bound to the two bilateral
  problems; with the bilateral bound for all pairs, `firstBest / 2 ≤ secondBest` at every share
  for every pair, and `firstBest / (2 * R) ≤ secondBest` when `R ≥ 3 / 4`.

Two-person partnerships with arbitrary value laws (atoms allowed; shares `r` and `1 - r`):

* `Auctions.Probability.CdfLeft` — the left limit of the distribution function of a value law.
* `Auctions.Partnership.Law.Basic` — the environment, the first best and the second best.
* `Auctions.Partnership.Law.Prior` — integrals against the prior of two independent laws.
* `Auctions.Partnership.Law.Density` — for laws with densities the definitions are those of
  `Auctions.Partnership.TwoPartner`.
* `Auctions.Partnership.Law.Mixing`, `Auctions.Partnership.Law.Relabel` — mixtures of mechanisms,
  concavity of the second best in the share, exchanging the partners.
* `Auctions.Partnership.Law.Quantile` — common quantiles of two laws and the interval of shares
  that have one.
* `Auctions.Partnership.Law.NetGain` — the expected first-best gain is smallest at a quantile.
* `Auctions.Partnership.Law.EfficientRule`, `Auctions.Partnership.Law.EfficientShare` — the
  first best is attained at every common-quantile share.
* `Auctions.Partnership.Law.PostedGains`, `Auctions.Partnership.Law.PostedPrice` — posted prices
  and their gains.
* `Auctions.Partnership.Law.UniformBound` — the lower bound
  `2 * √(1 - R) / (1 + √(1 - R)) * firstBest ≤ secondBest` for all pairs of laws.
* `Auctions.Partnership.Law.Ratio` — the worst-case ratio `rho r` of second-best to first-best
  gains: bounds, symmetry and quasi-concavity.
* `Auctions.Mechanism.ExAnteBudget` — two agents: a nonnegative expected sum of payments can be
  turned into ex post budget balance with the same allocation rule.
* `Auctions.Partnership.Law.Anchored` — envelope payments with an arbitrary anchor, expected
  rents, and the resulting feasibility criterion.
* `Auctions.Partnership.Law.Median`, `Auctions.Partnership.Law.LayerCake` — medians and the
  lower-half selector of a law; a weighted layer-cake formula for two independent laws.
* `Auctions.Partnership.Law.MedianSplit`, `Auctions.Partnership.Law.MedianSplitGains`,
  `Auctions.Partnership.Law.MedianSplitBudget` — the median-split rule at equal shares: interim
  slopes, gains and feasibility.
* `Auctions.Analysis.IntervalRestrict` — interval integrals of bounded measurable functions and
  of functions carried by a subinterval.
* `Auctions.Analysis.PrimitiveSubst`, `Auctions.Analysis.MonotonePair`,
  `Auctions.Analysis.MonotonePairRefined`, `Auctions.Analysis.MonotonePairBound`,
  `Auctions.Analysis.SevenEighthsCubic` — the scalar inequality `7 * J - 8 * M ≤ b - a` for a
  nondecreasing and a nonincreasing function on `(a, b)`.
* `Auctions.Partnership.Law.SevenEighths` — with equal shares the second best is at least `7/8`
  of the first best for all pairs of laws.

The budget surplus of a reallocation rule with the cheapest transfers, for arbitrary laws (the
constraints of the mechanisms hold at every value of the two intervals):

* `Auctions.Probability.FiniteSupport` — value laws with finite support as finite sums of point
  masses.
* `Auctions.Partnership.Law.SurplusDefs` — the envelope, the least rent and the surplus of a
  rule; worst-off types.
* `Auctions.Partnership.Law.SurplusMix` — the surplus is concave under pointwise mixtures of
  rules.
* `Auctions.Partnership.Law.Surplus` — a measurable rule with monotone interim slopes and a
  nonnegative surplus has feasible gains, and every feasible gain arises in this way.
* `Auctions.Partnership.Law.GapPrice` — two posted prices with a gap.
* `Auctions.Partnership.Law.SurplusSlater` — a rule with positive surplus, and the bound on the
  gains of rules whose surplus is at least `-δ`.

From laws with finite support to all value laws, by rounding valuations down to a grid:

* `Auctions.Partnership.Sharp.Cells` — the grid map, the coarsened law of a value law (same
  interval, finite support) and the prior of two coarsened laws.
* `Auctions.Partnership.Sharp.MonotoneShift` — lowering the argument of a monotone function by
  at most `δ` changes its primitive by at most `δ` times its total variation.
* `Auctions.Partnership.Sharp.CoarseRule` — a rule for the coarsened laws as a rule for the laws:
  interim slopes, gains and the first best.
* `Auctions.Partnership.Sharp.CoarseRent` — its envelopes, least rents and surplus.
* `Auctions.Partnership.Sharp.Coarsening` — if `c * firstBest ≤ secondBest` for all pairs of laws
  with finite support, then for all pairs of value laws (shares in `(0, 1)`, `c ≥ 0`).

An upper bound on the worst-case ratio from an explicit family of pairs of laws (partner `0`:
`P(v > t) = (x / t) ^ k` on `[x, 1)` and an atom at `1`; partner `1`: the law of `1 - v`):

* `Auctions.Partnership.Law.Rent` — the rent inequality for all pairs of laws.
* `Auctions.Partnership.Extremal.Closed` — the closed forms `UB` and `FB`.
* `Auctions.Partnership.Extremal.Law`, `Auctions.Partnership.Extremal.Cdf`,
  `Auctions.Partnership.Extremal.Moments` — the two laws, their distribution functions, means
  and atoms.
* `Auctions.Partnership.Extremal.Dual` — the second best of the family is at most `UB`.
* `Auctions.Partnership.Extremal.FirstBest` — the first best of the family is `FB`.
* `Auctions.Partnership.Extremal.Main` — `rho q ≤ UB q x k / FB q x k`.
* `Auctions.Partnership.Extremal.Series`, `Auctions.Partnership.Extremal.Numeric` — a rational
  lower bound for the incomplete beta integral and `rho (1 / 2) ≤ 0.968582`.
* `Auctions.Partnership.Scalar.Defs` — definitions for the scalar problem of this family with
  two parameters `x`, `y`: the numerator `psi`, the integral `Hint` and the denominator `Dxy`.

Finite instances of the dissolution problem at equal shares (constraints at the types of the
instance):

* `Auctions.Partnership.Finite.Model` — the instance, feasibility, rents at anchor weights, the
  virtual value, the Lagrangian and the second best.
* `Auctions.Partnership.Finite.Cum`, `Auctions.Partnership.Finite.SideRent` — cumulative sums,
  summation by parts, and the rent as a function of the net shares and of the anchor weights.
* `Auctions.Partnership.Finite.RentUtility`, `Auctions.Partnership.Finite.RentAnchor` — the
  utility vector and the anchor weights that attain the least expected rent.
* `Auctions.Partnership.Finite.Rent` — weak duality, attainment and concavity of the rent; a
  rule with nondecreasing interim net shares is feasible if and only if its gains cover the
  rents at all anchor weights.
* `Auctions.Partnership.Finite.SecondBest`, `Auctions.Partnership.Finite.Rules`,
  `Auctions.Partnership.Finite.RulesTopology` — the second best as a supremum of a nonempty
  bounded set; the rules with nondecreasing interim net shares form a convex compact set.
* `Auctions.Analysis.PlanarSeparation` — a multiplier from strict separation in the plane.
* `Auctions.Partnership.Finite.Saddle`, `Auctions.Partnership.Finite.Duality` — the minimax
  step for the anchor weights, and the passage from Lagrangian values to the second best.
* `Auctions.Partnership.Finite.Virtual` — the virtual value as the coefficient of the interim
  net share, the mean of the virtual values, the Lagrangian identity.
* `Auctions.Partnership.Finite.VirtualMap` — the virtual map is linear and injective (minimum
  principle).
* `Auctions.Partnership.Finite.Kernel` — the inverse kernel of the virtual map: nonnegative
  entries, row sums one, nondecreasing vectors preserved.
* `Auctions.Partnership.Finite.ThresholdPos`, `Auctions.Partnership.Finite.ThresholdNeg`,
  `Auctions.Partnership.Finite.Threshold` — the images of the threshold indicators under the
  inverse kernel (product formulas), and the bounds on the gaps of anchor weights.
* `Auctions.Partnership.Finite.Ironing` — ironing of a finite weighted sequence (weighted
  isotonic regression): monotonicity, block averages, the cumulative sums and the
  characterization by them; `Auctions.Partnership.Finite.Ironing.Projection` (definition,
  existence, uniqueness), `Auctions.Partnership.Finite.Ironing.Abel` (summation by parts on
  `Fin N`), `Auctions.Partnership.Finite.Ironing.Variational` and
  `Auctions.Partnership.Finite.Ironing.Characterization` (consequences of the variational
  inequality).
* `Auctions.Partnership.Finite.Vertex` — the inequality for an arbitrary dual point of a finite
  instance, with the ironed virtual values on the right side; the folder
  `Auctions.Partnership.Finite.Vertex`: merging the types of one side along a nondecreasing
  surjection (`Merge`, `MergeVirtual`, `Runs`), the set of the vectors whose cumulative virtual
  values dominate a sequence (`Polytope`, `RunEnds`), its extreme points (`Extreme`), and the
  inequality for vectors that are tight at their run ends (`Tight`).
* `Auctions.Partnership.Finite.Main` — a constant `c ∈ [0, 1]` that satisfies the scalar
  inequality `c * Dxy x y k ≤ psi (x ^ k) (y ^ k)` has `c * I.fb ≤ I.secondBest` for every
  finite instance `I`: the duality step, with the rule that compares the ironed virtual values
  of the two partners at each dual point.

The scalar problem behind the sharp constant at equal shares:

* `Auctions.Partnership.Scalar.Defs` — the numerator `psi` and the denominator `Dxy`, `DAB` of
  the scalar problem, with the incomplete beta integral `Hint`.
* `Auctions.Partnership.Scalar.BinomBounds`, `Auctions.Partnership.Scalar.PowerIntegral` —
  two-sided bounds for the binomial series of `(1 - u) ^ (-k)` and termwise integration against
  `t ^ (-k)`.
* `Auctions.Partnership.Scalar.JBasic`, `Auctions.Partnership.Scalar.JSeries` — the integral
  `J z k = ∫ t in 0..z, t ^ (-k) * (1 - t) ^ (-k)`: monotonicity, the reflection rules for
  `Hint`, and two-sided bounds by truncated sums.

The scalar problem behind the constant at equal shares (two independent power laws with
parameters `x` and `y`):

* `Auctions.Partnership.Scalar.PowerMeasure`, `Auctions.Partnership.Scalar.Potential` — the
  power laws on `[0, 1]` including the two point masses, and the potential `E|V_x - τ|`.
* `Auctions.Partnership.Scalar.PairInterior`, `Auctions.Partnership.Scalar.Pair` —
  `(1 - k) * E|V_x + V_y - 1| = Dxy x y k` and `(1 - k) * E[(V_x - V_y)⁺] ≤ x ^ k * (1 - y ^ k)`.

The scalar problem behind the constant at equal shares (`A = x ^ k`, `B = y ^ k`; the numerator
`psi A B` and the denominator `Dxy x y k`, the closed form of `(1 - k) * E|V_x + V_y - 1|` for
two laws of the family):

* `Auctions.Partnership.Scalar.Defs` — `psi`, `Hint`, `Dxy`, `DAB`.
* `Auctions.Partnership.Scalar.Diagonal` — symmetry, and on the diagonal
  `psi / Dxy = UB (1 / 2) / FB (1 / 2)`.
* `Auctions.Partnership.Scalar.Overlap`, `Auctions.Partnership.Scalar.Reverse`,
  `Auctions.Partnership.Scalar.Survival`, `Auctions.Partnership.Scalar.Bounds` — the two
  formulas of `Dxy`, the integrals behind them and the bounds for each formula.
* `Auctions.Analysis.ChebyshevIntegral` — Chebyshev's integral inequality on an interval.
* `Auctions.Partnership.Scalar.Slope`, `Auctions.Partnership.Scalar.MassHalf` — the derivative
  argument for an atom mass at most one half.
* `Auctions.Partnership.Scalar.Boundary` — `0 ≤ Dxy ≤ 1 - k`, `(1 - k) * Dxy ≤ psi`, and
  `Dxy ≤ psi` on the ordered region, for a mass at most one half, and for both masses and `k` at
  least one half; for `c ≤ 31 / 32`, `c * Dxy ≤ psi` outside the bounded box `1 / 2 ≤ A`,
  `1 / 2 ≤ B`, `1 / 32 ≤ k ≤ 1 / 2`, `x + y < 1`.

The scalar problem for the family above with two independent parameters (atom masses `A`, `B`
and the exponent `k`):

* `Auctions.Partnership.Scalar.Defs` — the numerator `psi`, the integral `Hint` and the
  denominator `Dxy`, `DAB` in closed form.
* `Auctions.Partnership.Scalar.HintCalculus` — symmetry of `Hint` and its derivative along
  curves.
* `Auctions.Partnership.Scalar.Derivatives` — first and second derivatives of `DAB` in the atom
  masses on the overlap region.
* `Auctions.Partnership.Scalar.Continuity` — continuity of `Dxy` and `DAB`, including across the
  boundary of the overlap region.
* `Auctions.Partnership.Scalar.Antidiagonal` — reduction of `psi - c * DAB` to the diagonal
  along antidiagonals, in closed form.

The derivative of the scalar denominator in the exponent `k`, and series bounds for it:

* `Auctions.Partnership.Scalar.JKBasic` — the integrals `JK` and `HintK` of the derivative in
  `k` of the integrand of `J` and `Hint`, with the reflection rules.
* `Auctions.Partnership.Scalar.JDerivK` — `JK` and `HintK` are the derivatives in `k` of `J` and
  `Hint`, also for endpoints that depend on `k`.
* `Auctions.Partnership.Scalar.DerivK` — the derivative in `k` of `DAB` on the overlap region.
* `Auctions.Partnership.Scalar.HarmBounds` — two-sided bounds for
  `-log (1 - u) * (1 - u) ^ (-k)` by partial sums with an explicit remainder.
* `Auctions.Partnership.Scalar.JSeriesK` — two-sided bounds for `JK` by truncated sums.
* `Auctions.Partnership.Scalar.Eval.Formula`, `Auctions.Partnership.Scalar.Eval.JSum`,
  `Auctions.Partnership.Scalar.Eval.Leaf` — an evaluator of the scalar inequality
  `c * DAB A B k ≤ psi A B` on boxes, in fixed-point interval arithmetic that the kernel
  evaluates.
* `Auctions.Partnership.Scalar.Eval.Real`, `Auctions.Partnership.Scalar.Eval.SoundPre`,
  `Auctions.Partnership.Scalar.Eval.Sound` — soundness of the evaluator.
* `Auctions.Partnership.Scalar.Cover.Basic` — statements on boxes, lists of leaves tested by the
  evaluator, and the lemmas that cut a box in two.
* `Auctions.Partnership.Scalar.Cover.Assemble` — the certified inequalities of the scalar
  problem: the outer cover at `968582 / 10 ^ 6`, the convexity condition on a box, the cover
  of the diagonal at `968579669716 / 10 ^ 12` and the upper bound `968579669717 / 10 ^ 12` at
  one point.  The generated files `Auctions.Partnership.Scalar.Cover.<Region>.Leaves<nn>` and
  `Auctions.Partnership.Scalar.Cover.<Region>.Tree` hold the leaves and the subdivision of each
  region.
* `Auctions.Partnership.Scalar.Ratio` — the ratio of the family at equal shares as the ratio
  `psi / Dxy` on the diagonal; `7 / 8 ≤ B (1 / 2) ≤ 968582 / 10 ^ 6`.
* `Auctions.Partnership.Scalar.Main` — `B (1 / 2) * Dxy x y k ≤ psi (x ^ k) (y ^ k)` for
  `x, y ∈ [0, 1]`, `0 < k < 1`.
* `Auctions.Partnership.Extremal.Enclosure` —
  `968579669716 / 10 ^ 12 ≤ B (1 / 2) ≤ 968579669717 / 10 ^ 12`.
* `Auctions.Partnership.Extremal.Minimum` — the infimum `B (1 / 2)` is attained.
Finite instances and value laws with finite support at equal shares:

* `Auctions.Partnership.Sharp.BridgeWeights`, `Auctions.Partnership.Sharp.BridgeRows` — the
  mixture of rows given to a value outside the support of a finite instance: the weights on the
  types, their values in the four positions of a value.
* `Auctions.Partnership.Sharp.BridgeSlope`, `Auctions.Partnership.Sharp.BridgeEnvelope` — the
  net share of the mixture as a nondecreasing step function, and its integrals in terms of the
  utilities.
* `Auctions.Partnership.Sharp.BridgeRule` — the rule of a finite instance extended to all
  profiles of values: its gains and interim slopes under the laws of the two sides.
* `Auctions.Partnership.Sharp.FiniteBridge` — two value laws with finite support are the laws
  of the two sides of a finite instance; the second best of the instance is at most the second
  best of the laws, and the first bests are equal.

The reduction to finite instances at equal shares:

* `Auctions.Partnership.Sharp.Reduction` — a constant `c ∈ [0, 1]` with
  `c * I.fb ≤ I.secondBest` for every finite instance `I` is at most the worst-case ratio
  `rho (1 / 2)` over all pairs of value laws.

The worst-case ratio at equal shares:

* `Auctions.Partnership.Sharp.Main` — `rho (1 / 2) = B (1 / 2)` and
  `968579669716 / 10 ^ 12 ≤ rho (1 / 2) ≤ 968579669717 / 10 ^ 12`; the second best of every
  pair of value laws, and of every finite instance, is at least `B (1 / 2)` times the first
  best; the infimum `rho (1 / 2)` is attained by a pair of laws of the family of
  `Auctions.Partnership.Extremal`.

Symmetric auctions with affiliated signals (Milgrom and Weber):

* `Auctions.Affiliation.LogSupermodular` — log-supermodular functions and total positivity of
  order two.
* `Auctions.Affiliation.Density` — joint densities of the own signal and the highest rival
  signal; affiliation; the partial integral.
* `Auctions.Affiliation.Conditional` — conditional distribution function and density, the
  reverse hazard rate, the marginal density.
* `Auctions.Affiliation.StochasticOrder` — affiliation implies the reverse hazard rate order
  and first-order stochastic dominance.
* `Auctions.Affiliation.DiagonalHazard` — the reverse hazard rate on the diagonal: its lower
  bound and its comparison with the rate of another type.
* `Auctions.SymmetricAuction.Basic` — values, win sets, payoffs, equilibrium.
* `Auctions.SymmetricAuction.SecondPrice` — the second-price equilibrium.
* `Auctions.SymmetricAuction.FirstPriceBid` — the first-price strategy and its differential
  equation.
* `Auctions.SymmetricAuction.FirstPrice` — optimality among the bids of other types.
* `Auctions.SymmetricAuction.FirstPriceEquilibrium` — the first-price equilibrium against all
  real bids.
* `Auctions.SymmetricAuction.RevenueRanking` — expected payments and the revenue ranking.
* `Auctions.SymmetricAuction.Independent` — independent signals: revenue equivalence.
* `Auctions.SymmetricAuction.StrictRanking` — the strict ranking under strict affiliation.
* `Auctions.SymmetricAuction.Unnormalized` — the first-price strategy, the deviation bound, the
  weak ranking and the equilibrium for values without the normalization `v 0 0 = 0`.
* `Auctions.Analysis.FixedPoint.Basic`, `Auctions.Analysis.FixedPoint.Mul`,
  `Auctions.Analysis.FixedPoint.Exp`, `Auctions.Analysis.FixedPoint.Log`,
  `Auctions.Analysis.FixedPoint.Pow`, `Auctions.Analysis.FixedPoint.Series` (with `Round`,
  `IntOps`, `IntRound`, `ExpSeries`, `LogSeries`, `Bench`) — intervals with integer endpoints at
  a binary scale, with outward rounding: sum, product, quotient, exponential, logarithm, real
  power and truncated power series, each with its soundness theorem, written for evaluation by
  the kernel.

The informal proofs, as a dependency graph of lemmas, are in `blueprint/`.  All definitions
live in the namespace `Auctions`.
-/
