# Results

This file summarizes what the repository proves. Every theorem stated below is given with its
exact Lean name and file, and is restated in [`Results.lean`](Results.lean), where each
statement is proved by the library theorem named here. To check the whole summary at once:

```sh
lake build
lake env lean Results.lean
```

The second command compiles only if every statement of this file is proved, and it prints the
axioms behind each one: `propext`, `Classical.choice` and `Quot.sound`, nothing else.
`scripts/check.sh` runs the same file as its last step. All Lean names below are in the
namespace `Auctions` (so `TwoPartner.secondBest` is `Auctions.TwoPartner.secondBest`), and all
files are under `Auctions/`.

The classes of distributions. In sections (A) and (B) a value distribution
(`ValueDistribution`, in `Probability/ValueDistribution.lean`) is a law on a compact interval
`[lo, hi]`, `lo < hi`, with a continuous density that is positive on the interval. In section
(L) a value law (`ValueLaw`, in `Probability/ValueLaw.lean`) is an arbitrary probability law on a
compact interval: no density is assumed, and atoms and gaps are allowed. The two partners'
values (or the seller's and the buyer's) are independent. The paper in [`paper/`](paper/) works
with more general distributions; see "proved on paper only" below.

## What is new here

New, to the author's knowledge (the searches behind these claims are listed in
[`README.md`](README.md#what-is-new-and-what-is-not-for-the-library-and-the-bounds) and in the paper, footnote 1 and Section 11):

- **The worst-case efficiency of partnership dissolution as a function of the ownership shares.**
  Two partners own shares `r` and `1 - r` of an asset and have private values. The question is
  what fraction of the first-best gains from reallocation the second best (the best incentive
  compatible, individually rational, budget balanced mechanism) is guaranteed to capture, for
  all pairs of value distributions, at a given share `r`. To the author's knowledge this
  worst-case ratio has not been studied before at interior shares. The uniform lower bound
  `2 sqrt(1 - R) / (1 + sqrt(1 - R))` with `R = max(r, 1 - r)` (in particular `2 sqrt 2 - 2`,
  about 0.828, at equal shares), the explicit family of distributions that gives the upper
  bounds (about 0.968580 at equal shares), the value at equal shares below, and the conjecture
  that this family is extremal at the other interior shares are new. The lower bounds of section
  (A) are machine checked for the class above; the upper bound
  of the family and, at equal shares, the value `rho(1/2) = B(1/2)` with twelve digits are
  machine checked for arbitrary laws on bounded intervals (section (L), L5 and L6).
- **A machine check of the one-half theorem for bilateral trade.** To the author's knowledge,
  the first machine check of the one-half theorem: `BilateralTrade.half_firstBest_le_secondBest`
  (B1) proves that second-best bilateral trade captures at least half of the first-best gains for
  every seller and buyer distribution in the class above, and
  `BilateralTrade.le_half_of_forall_mul_firstBest_le_secondBest` shows that no larger constant
  holds for this class. The Myerson–Satterthwaite impossibility theorem itself has been
  formalized in Lean before (see "Not new"). Its discrete core, an induction on the size of the
  seller's support together with an ironing step that refines the grid rather than moving the
  support, differs, as the author reads them, from the proofs of Liu, Qin, Ren and Wang, of Bei,
  Li, Wu and Zhou, and of Bergemann, Cai, Wang, Wu and Xu.

Not new:

- The one-half theorem for bilateral trade is due to Liu, Qin, Ren and Wang (2026), who also
  show that one half cannot be improved; further proofs of the lower bound are given by Bei, Li,
  Wu and Zhou (2026) and by Bergemann, Cai, Wang, Wu and Xu (2026, for finite supports). The
  repository gives a new formal proof of a known theorem, for the class above.
- The two-lot mechanism (A4) is the two-partner case of the reduction of partnership dissolving
  to bilateral trade of Blumrosen and Dobzinski (arXiv:1604.04876, Section 5.1, Theorem 5.1;
  *Games and Economic Behavior* 130, 2021), who also conclude that extreme ownership is the
  hardest case. Their mechanisms are dominant-strategy incentive compatible and their benchmark
  is welfare, the expected highest value; here the mechanisms are Bayesian incentive compatible
  and the benchmark is the gains from trade, which subtract the value of the status quo. For
  nonnegative values a guarantee for the gains implies the same guarantee for welfare but not
  conversely, so their
  bounds (such as 1 - 1/e) do not bound the ratio studied here; their construction carries over.
- The Myerson–Satterthwaite impossibility theorem has been formalized in Lean before: for
  continuous types by A. F. Ramos (github.com/Arthur742Ramos/myerson-satterthwaite-lean, Hexagon
  preprint hexagon:2610.00001v1), for continuous positive densities in facebookresearch/atlas-lean
  (pull request 9802), and for dominant-strategy mechanisms in the same repository (pull requests
  7680 and 10677). This library proves the Myerson–Satterthwaite characterization independently
  (section (C) below).
- Concavity in the ownership structure is known in related settings (Loertscher and Wasser 2019,
  Theorem 2(i)), and the existence of a share at which the first best is attainable, with its
  characterization by a common quantile (equal worst-off types), is known in closely related
  forms (Che 2006; Schweizer 2006; Segal and Whinston 2011; Figueroa and Skreta 2012; Loertscher
  and Wasser 2019, Corollary 2). They are formalized here because the new bounds are built on
  them.
- The results of section (C) are classical theorems of mechanism design, formalized.

## (A) Partnership dissolution with ownership shares `r` and `1 - r`

**The question.** Partner `0` owns the share `r` and partner `1` the share `1 - r`, with values
of laws `D₀` and `D₁`. The first best `FB_r = TwoPartner.firstBest r D₀ D₁` is the expected
gain `E[max(v₀, v₁) - (r v₀ + (1 - r) v₁)]` of giving the whole asset to the partner who values
it most. The second best `SB_r = TwoPartner.secondBest r D₀ D₁` is the supremum of the expected
gains over Bayesian incentive compatible, interim individually rational, ex post budget balanced
mechanisms (both in `Partnership/TwoPartner.lean`). The worst-case ratio is

    rho(r) = inf over pairs (D₀, D₁) with FB_r > 0 of SB_r / FB_r.

At `r = 0` and `r = 1` the partnership is bilateral trade, where `rho = 1/2` (section (B)). The
library proves, for every pair in the class and every share, inequalities `c * FB_r <= SB_r`;
taking the infimum over the class, they are lower bounds on the worst-case ratio over the class.
For this class the function `rho` is not defined in Lean; for arbitrary laws it is (section (L)).

| | Statement (for all pairs `D₀`, `D₁` in the class, `r` in `[0, 1]`, `R = max(r, 1 - r)`) | Lean name | File | `Results.lean` |
|---|---|---|---|---|
| A1 | `FB_r = r * FB(D₀ sells to D₁) + (1 - r) * FB(D₁ sells to D₀)` | `TwoPartner.firstBest_eq` | `Partnership/TwoPartner.lean` | `A1_firstBest_eq` |
| A1 | `SB_r <= FB_r` | `TwoPartner.secondBest_le_firstBest` | `Partnership/TwoPartner.lean` | `A1_secondBest_le_firstBest` |
| A1 | at `r = 1` and `r = 0` the second best is that of bilateral trade | `TwoPartner.secondBest_one`, `TwoPartner.secondBest_zero` | `Partnership/TwoLot.lean`, `Partnership/Relabel.lean` | `A1_secondBest_one`, `A1_secondBest_zero` |
| A2 | **uniform lower bound:** `2 sqrt(1 - R) / (1 + sqrt(1 - R)) * FB_r <= SB_r`, using no result on bilateral trade | `TwoPartner.lowerRatio_mul_firstBest_le_secondBest` | `Partnership/UniformBound.lean` | `A2_uniform_lower_bound` |
| A3 | **equal shares:** `(2 sqrt 2 - 2) * FB_{1/2} <= SB_{1/2}` (about 0.828) | `TwoPartner.sqrt_two_mul_firstBest_le_secondBest` | `Partnership/UniformBound.lean` | `A3_equal_shares` |
| A4 | **one half at every share:** `FB_r / 2 <= SB_r`, no regularity assumption | `TwoPartner.half_firstBest_le_secondBest` | `Partnership/HalfEfficiency.lean` | `A4_half_every_share` |
| A5 | **for `R >= 3/4`:** `FB_r / (2R) <= SB_r` | `TwoPartner.firstBest_div_two_mul_max_le_secondBest` | `Partnership/HalfEfficiency.lean` | `A5_one_div_two_R` |
| A6 | **concavity:** `r ↦ SB_r` is concave on `[0, 1]` | `TwoPartner.concaveOn_secondBest` | `Partnership/Mixing.lean` | `A6_concave` |
| A6 | symmetry: exchanging the partners maps the share `r` to `1 - r` | `TwoPartner.secondBest_relabel` | `Partnership/Relabel.lean` | `A6_relabel` |
| A7 | **efficient share:** there are `m` and `r` with `F₁(m) = r`, `F₀(m) = 1 - r`, and `SB_r = FB_r` at that share | `TwoPartner.exists_efficientShare` | `Partnership/EfficientShare.lean` | `A7_efficient_share` |
| A8 | at every interior share some constant `c > 1/2` gives `c * FB_r <= SB_r` for all pairs: bilateral trade is the unique worst ownership structure within the class | derived in `Results.lean` from A2 and A5 | `Results.lean` | `A8_interior_gt_half` |
| A9 | at `r = 1` (and, by symmetry, `r = 0`) one half is the largest such constant | derived in `Results.lean` from A1, A4 and B2 | `Results.lean` | `A9_isGreatest_share_one` |

Together: over the class, the worst-case ratio is at least
`L(r) = max(2 sqrt(1 - R) / (1 + sqrt(1 - R)), 1/2)`, and at least `1/(2R)` when `R >= 3/4`; it
is strictly above one half at every interior share and equal to one half at the endpoints. The
uniform bound A2 exceeds one half exactly for `1/9 < r < 8/9`.

How the bounds are proved. A4 runs one bilateral trade on each partner's holding (the two-lot
mechanism, `TwoPartner.secondBest_ge`, `Partnership/TwoLot.lean`; the two-partner case of the
reduction of Blumrosen and Dobzinski, there for welfare) and uses B1. A2 combines
concavity (A6) between the efficient share (A7) and the endpoints, where a posted price secures a
definite fraction of the gains, and optimizes over the unknown efficient share. A5 uses B1 at
the endpoints in the same interpolation.

**Proved on paper only** (in [`paper/equal-partnership-sharp-constant.pdf`](paper/equal-partnership-sharp-constant.pdf),
not machine checked). These statements are about `rho` over all independent distributions with
bounded supports, atoms allowed, and they use an explicit family of distributions with atoms.
The upper bound that the family gives (Theorem 4.2) is machine checked for the worst-case ratio
over arbitrary laws of section (L) (L5), and the value at equal shares is machine checked in the
model of section (L) (L6). On paper only:

- **The value at equal shares in the generality of the paper** (Theorem 4.12):
  `rho(1/2) = B(1/2)`, with `968579669716/10^12 <= rho(1/2) < 968579669717/10^12`, for all pairs
  of independent laws with finite means that are not the same point mass, and mechanisms with
  integrable payments (Definition 2.1 of the paper); the minimum is attained at one instance of
  the family.
  Status: machine checked in the model of section (L), that is, for value laws on bounded
  intervals with the incentive and participation constraints at every value of the two
  intervals (L6: `rho(1/2) = B(1/2)`, `968579669716/10^12 <= rho(1/2) <= 968579669717/10^12`,
  and the infimum is attained by a pair of laws of the family,
  `LawTwoPartner.exists_family_ratio_eq_rho_half`). In the library `B(1/2)` (`Extremal.B`) is
  the infimum over the whole rectangle of parameters `0 < x < 1/2`, `0 < k < 1`, while the
  paper's `B(1/2)` is the infimum over the admissible parameters only, so the library's value is
  at most the paper's. The two agree because the parameters at which the minimum is attained are
  admissible (paper, proof of Theorem 4.12); this step is not machine checked. The twelve-digit
  enclosure of `rho(1/2)` does not depend on it. Proved on paper only: the
  extension to laws with finite means and unbounded supports, the statement for the model with
  the constraints on the supports only beyond the lower bound (which follows from L6 by the
  remark before the table of section (L)), the strict upper inequality, and that the minimum is
  attained at one instance only. The paper's proof is computer-assisted (interval computations
  in integer arithmetic, two independent programs, in [`certificates/`](certificates/)); these
  programs are not used by the Lean proof, whose interval computations are evaluated by Lean's
  kernel, and they remain an independent route that is not formal. To the
  author's knowledge the value is new; the method of its reduction to three parameters is that
  of Liu, Qin and Wang (arXiv:2609.37366), as described in the paper (Section 4.8, "Relation to
  earlier work") and in [`README.md`](README.md#relation-to-earlier-work).
- The lower bound `463/500 <= rho(1/2)` (0.926) at equal shares, whose last step is a finite
  computation in exact integer arithmetic, and the bound `L_2(r) <= rho(r)` at interior shares
  (Section 3 and Appendix C of the paper); the library proves `7/8` at equal shares with an
  explicit mechanism (L1) and the value `B(1/2)` (L6). As a
  bound at equal shares, `463/500` is superseded by the value above; it remains the guarantee
  of an explicit mechanism.
- The minimum of the family's bound at numerically optimized parameters (Corollary 4.5:
  `rho(1/2) <= 0.968580`); the library proves `0.968582` at one rational parameter point (L1),
  and the bound `rho(1/2) <= 968579669717/10^12` of L6 is below `0.968580`. The library proves
  that the second best of the family is at most the closed form `UB`,
  not that it equals it.
- The same family gives `limsup rho(r) <= 1/2` as `r` tends to 0 or 1; with the bilateral
  theorem, `rho(r)` tends to `1/2` at the endpoints and `rho` is continuous there
  (Corollary 4.6).
- Conjecture 5.1: `rho(r) = B(min(r, 1 - r))` for every share; the family is extremal. At
  `r = 1/2` it is Theorem 4.12 above (machine checked for value laws on bounded intervals, L6);
  at the
  other interior shares it is open, and the evidence is numerical (a search by linear
  programming over discretized distributions found no pair below the bound).
- The lower bounds of Section 3 of the paper (Theorems 3.1, 3.2 and 3.9, with Proposition 3.3 and
  Lemma 3.5 for the efficient share) are stated there for all distributions; for the class above
  they are the machine-checked statements A2 to A7. For arbitrary laws the uniform bound (L2),
  concavity, the efficient share and posted prices are machine checked as well (see
  [`STATUS.md`](STATUS.md)); the bounds that use the bilateral one-half theorem (A4, A5) are not.

## (L) Partnership dissolution with arbitrary laws: the worst-case ratio

**The class and the ratio.** The two partners' values are independent, with arbitrary value laws
`L₀` and `L₁` on compact intervals (atoms and gaps allowed). The first best
`FB_r = LawTwoPartner.firstBest r L₀ L₁` and the second best
`SB_r = LawTwoPartner.secondBest r L₀ L₁` are defined as in section (A)
(`Partnership/Law/Basic.lean`); the incentive and participation constraints are imposed at every
valuation of the interval of each law, also outside its support. Here the worst-case ratio is
defined in Lean (`Partnership/Law/Ratio.lean`):

    LawTwoPartner.rho r = inf over pairs (L₀, L₁) of value laws with FB_r > 0 of SB_r / FB_r.

A mechanism that satisfies the constraints on the intervals satisfies them on the supports, so
every lower bound on `rho` is also a lower bound on the worst case with the constraints imposed
on the supports only.

| | Statement (`r` in `[0, 1]`, `R = max(r, 1 - r)`, `rho = LawTwoPartner.rho`) | Lean name | File | `Results.lean` |
|---|---|---|---|---|
| L1 | **the worst case at equal shares, enclosed:** `7/8 <= rho(1/2) <= 0.968582` | `LawTwoPartner.seven_eighths_le_rho_half`, `Extremal.rho_half_le` | `Partnership/Law/SevenEighths.lean`, `Partnership/Extremal/Numeric.lean` | `L1_rho_half_enclosure` |
| L1 | pair by pair: `(7/8) * FB_{1/2} <= SB_{1/2}` for every pair of laws | `LawTwoPartner.seven_eighths_mul_firstBest_le_secondBest` | `Partnership/Law/SevenEighths.lean` | `L1_seven_eighths` |
| L2 | **uniform lower bound:** `2 sqrt(1 - R) / (1 + sqrt(1 - R)) <= rho(r)`; at equal shares `2 sqrt 2 - 2`, about 0.828 | `LawTwoPartner.lowerRatio_le_rho` | `Partnership/Law/Ratio.lean` | `L2_lowerRatio_le_rho` |
| L3 | symmetry: `rho(1 - r) = rho(r)` for every real `r`; and `rho(r) <= 1` | `LawTwoPartner.rho_one_sub`, `LawTwoPartner.rho_le_one` | `Partnership/Law/Ratio.lean` | `L3_rho_one_sub`, `L3_rho_le_one` |
| L4 | **quasi-concavity:** `min(rho(r'), rho(r'')) <= rho(a r' + (1 - a) r'')` for `a`, `r'`, `r''` in `[0, 1]` | `LawTwoPartner.min_rho_le_rho_mix` | `Partnership/Law/Ratio.lean` | `L4_quasiconcave` |
| L5 | **upper bound from the explicit family:** `rho(q) <= B(q)`, the infimum over `0 < x < 1/2`, `0 < k < 1` of the bound `UB(q, x, k) / FB(q, x, k)` that the family gives (`Extremal.B`) | `Extremal.rho_le_B` | `Partnership/Extremal/Main.lean` | `L5_rho_le_B` |
| L6 | **the worst-case ratio at equal shares:** `rho(1/2) = B(1/2)`, and `968579669716/10^12 <= rho(1/2) <= 968579669717/10^12` | `LawTwoPartner.rho_half_eq`, `LawTwoPartner.rho_half_enclosure` | `Partnership/Sharp/Main.lean` | `L6_rho_half_eq`, `L6_rho_half_enclosure` |
| L6 | pair by pair: `B(1/2) * FB_{1/2} <= SB_{1/2}` for every pair of laws; the infimum `rho(1/2)` is attained by a pair of laws, the pair of the family at some parameters `0 < x < 1/2`, `0 < k < 1` | `LawTwoPartner.B_half_mul_firstBest_le_secondBest`, `LawTwoPartner.exists_ratio_eq_rho_half`, `LawTwoPartner.exists_family_ratio_eq_rho_half` | `Partnership/Sharp/Main.lean` | `L6_B_half`, `L6_attained`, `L6_attained_family` |

How the bounds are proved. The lower half of L1: take medians `a` of `L₀` and `b` of `L₁`. If
`a = b` the efficient rule is feasible; otherwise the median-split rule, efficient outside two
squares of the value plane determined by `a`, `b` and a cut point, with envelope payments
anchored at the cut, is feasible, and an inequality for a nondecreasing and a nonincreasing
function on an interval bounds its loss by `FB_{1/2} / 8` (`Partnership/Law/MedianSplit*.lean`,
`Analysis/MonotonePairBound.lean`, `Partnership/Law/SevenEighths.lean`). The upper half of L1
and L5: in the family, partner `0`'s value has `P(v > t) = (x/t)^k` on `[x, 1)` and an atom of
mass `x^k` at `1`, and partner `1`'s value has the law of `1 - v`; a rent inequality and weak
duality bound the second best of the family by `UB(q, x, k)`, its first best `FB(q, x, k)` is
computed in closed form, and at `x = (11/13)^13`, `k = 1/13` comparisons of rational numbers give
`0.968582` with no floating-point evaluation (`Partnership/Extremal/`). L2 is the uniform bound
of section (A), proved for every pair of laws without any result on bilateral trade; L4 follows
from concavity of the second best and affinity of the first best in the share. The bounds of
section (A) that use the bilateral one-half theorem (A4, A5, and through them A8 and A9) are not
machine checked for arbitrary laws.

How L6 is proved. The upper half is L5. For the lower half, the bound `B(1/2) * FB <= SB` is
first proved for finite instances (finitely many types on each side, constraints at the types
only): a duality step reduces it to an inequality for every dual point (a budget multiplier and
anchor weights on each side), which is proved for nondecreasing virtual values by a comparison
with mixtures of power laws and in general through the ironed virtual values and the extreme
points of a convex set of value vectors; the constant enters through a scalar inequality in
three parameters, which is reduced to the diagonal and checked on covers by boxes with an
interval evaluator that Lean's kernel runs (`decide +kernel`; no `native_decide`). The bound
then passes to pairs of laws with finite support, whose mechanisms are extended to every value
of the two intervals, and to all pairs of laws by coarsening on a grid
(`Partnership/Finite/`, `Partnership/Scalar/`, `Partnership/Sharp/`). The twelve digits come
from a cover of the diagonal and one rational parameter point (`Partnership/Extremal/Enclosure.lean`).
Model: value laws live on bounded intervals; the statement says nothing about laws with
unbounded support.

## (B) Bilateral trade: one half

A seller with cost distribution `S` and a buyer with value distribution `B`. The first best
`BilateralTrade.firstBest S B` is `E[max(b - s, 0)]`; the second best
`BilateralTrade.secondBest S B` is the supremum of the gains from trade over Bayesian incentive
compatible, interim individually rational, ex post budget balanced mechanisms (both in
`HalfEfficiency/Benchmarks.lean`).

| | Statement | Lean name | File | `Results.lean` |
|---|---|---|---|---|
| B1 | **for every pair** `S`, `B` in the class, with no regularity assumption: `FB / 2 <= SB` | `BilateralTrade.half_firstBest_le_secondBest` | `HalfEfficiency/LowerBoundAll.lean` | `B1_half` |
| B2 | **one half is tight:** for every `ε > 0` there is a pair with densities on `[0, 1]`, `FB > 0` and `SB <= (1/2 + ε) FB` | `BilateralTrade.exists_secondBest_le_mul_firstBest` | `HalfEfficiency/Tightness.lean` | `B2_tight` |
| B2 | no constant above one half works for all pairs | `BilateralTrade.le_half_of_forall_mul_firstBest_le_secondBest` | `HalfEfficiency/Tightness.lean` | `B2_le_half` |
| B3 | one half is the largest constant `c` with `c * FB <= SB` for all pairs | derived in `Results.lean` from B1 and B2 | `Results.lean` | `B3_isGreatest` |

The route of the proof of B1: the reduction of the lower bound to a discrete certificate
(`BilateralTrade.half_firstBest_le_secondBest_of_hasGeneralCertificate`,
`HalfEfficiency/LowerBoundGeneral.lean`); the certificate for sellers with nondecreasing virtual
cost, proved by induction on the size of the seller's support
(`BilateralTrade.Discrete.hasCertificate`, `HalfEfficiency/Certificate/Certificate.lean`); and
the certificate for all sellers, through an ironing step on a refined grid
(`BilateralTrade.Discrete.hasGeneralCertificate`,
`HalfEfficiency/Certificate/CertificateAll.lean`). The tight pair is a smoothed version, with
continuous positive densities, of the extremal family of Liu, Qin, Ren and Wang. Sections 6 to 11
of the paper give the proofs in prose and describe the formalization.

## (C) Other results in the library

The repository contains the whole Lean library it was taken from. Its other headline theorems,
all listed in `AxiomAudit.lean` and described in [`STATUS.md`](STATUS.md) and
[`docs/how-the-proofs-work.md`](docs/how-the-proofs-work.md), include (the names are checked to
exist in `Results.lean`, section C):

- Myerson and Satterthwaite, Theorem 1 (implementable trade rules):
  `BilateralTrade.implementable_iff`, `BilateralTrade/Implementable.lean`.
- Myerson and Satterthwaite, Theorem 2 (the second-best mechanism exists under regularity):
  `BilateralTrade.exists_secondBest`, `BilateralTrade/Existence.lean`.
- Chatterjee and Samuelson with uniform types: the linear equilibrium attains the second best,
  gains 9/64: `BilateralTrade.Uniform.linearMechanism_isSecondBest`,
  `BilateralTrade.Uniform.gains_le`, `Examples/UniformDoubleAuction.lean`.
- Mirror symmetry of bilateral trade: `BilateralTrade.secondBest_mirror`,
  `BilateralTrade/Mirror.lean`; the one-half bound for sellers with nondecreasing virtual cost
  by a shorter proof: `BilateralTrade.half_firstBest_le_secondBest_of_monotoneOn`,
  `HalfEfficiency/LowerBoundRegular.lean`.
- Cramton, Gibbons and Klemperer, Theorem 1 and Propositions 1 and 2 (efficient dissolution of
  a partnership with identically distributed values): `Partnership.isDissolvable_iff`,
  `Partnership.isDissolvable_of_share_eq`, `Partnership.not_isDissolvable_of_share_eq_one`,
  `Partnership/Main.lean`; the set of dissolvable shares:
  `ValueDistribution.dissolvableShares_subset_convex_symmetric`,
  `Partnership/DissolvableSet.lean`; for an arbitrary law of the valuations:
  `LawPartnership.exists_mechanism_iff`, `Partnership/General.lean`.
- Krishna, Propositions 5.5 and 5.6 (Krishna and Perry; Williams):
  `Environment.generalizedVCG_maximizes_expectedPayment`,
  `Environment.exists_isEfficient_isBIC_isIR_isBudgetBalanced_iff`,
  `Mechanism/KrishnaPerry.lean`.
- Mailath and Postlewaite (public goods): the free-rider bound and its limit,
  `PublicGood.provisionProb_le`, `PublicGood/Bound.lean`, and
  `PublicGood.tendsto_provisionProb_zero`, `PublicGood/Limit.lean`.
- Rob (settlement of pollution claims): `Settlement.tendsto_buildProb_zero`,
  `PublicGood/Settlement/Bound.lean`, and `Settlement.tendsto_gains_div_potentialGains_zero`,
  `PublicGood/Settlement/WelfareLimit.lean`.
- Milgrom and Weber (affiliated signals): the first-price equilibrium,
  `SymmetricAuction.isEquilibrium_firstPrice`, `SymmetricAuction/FirstPriceEquilibrium.lean`;
  the revenue ranking, `SymmetricAuction.firstPriceRevenue_le_secondPriceRevenue`,
  `SymmetricAuction/RevenueRanking.lean`, strict under strict affiliation,
  `SymmetricAuction.firstPriceRevenue_lt_secondPriceRevenue`,
  `SymmetricAuction/StrictRanking.lean`.
