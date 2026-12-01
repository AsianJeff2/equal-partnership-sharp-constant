# Partnership dissolution in Lean

Two partners own shares `r` and `1 - r` of an asset and have private values; this repository
studies how much of the first-best gains from reallocating the asset the second best (the best
incentive compatible, individually rational, budget balanced mechanism) is guaranteed to capture,
whatever the two value distributions, as a function of the ownership shares. It contains a paper
on this question and a Lean 4 library, built on mathlib. For arbitrary probability laws of the
two values on compact intervals, atoms allowed, with the incentive and participation constraints
imposed on the whole interval of each law, the library machine checks that at equal shares this
worst-case fraction lies between `7/8` and `0.968582`. For value distributions with
continuous positive densities on compact intervals, it machine checks the lower bounds of the
paper and the theorem that second-best bilateral trade captures at least half of the first-best
gains. The Lean statements are named below and in [`RESULTS.md`](RESULTS.md). A single command
checks the summary of results in [`RESULTS.md`](RESULTS.md) against the library.

## Main results

With `R = max(r, 1 - r)` the larger share, `FB_r` the first-best and `SB_r` the second-best
gains at the share `r`.

**Arbitrary laws.** For two independent values with arbitrary probability laws on compact
intervals, atoms and gaps allowed, the incentive and participation constraints imposed at every
valuation of the interval of each law, and `rho r` the worst-case ratio, the infimum of
`SB_r / FB_r` over all pairs of laws with `FB_r > 0` (names in the namespace
`Auctions.LawTwoPartner` unless marked, files under `Auctions/Partnership/`):

| Result | Lean name | File |
|---|---|---|
| Equal shares, the worst case enclosed: `7/8 <= rho(1/2) <= 0.968582` | `seven_eighths_le_rho_half`, `Auctions.Extremal.rho_half_le` | `Law/SevenEighths.lean`, `Extremal/Numeric.lean` |
| Equal shares, for every pair of laws: `SB_{1/2} >= (7/8) * FB_{1/2}` | `seven_eighths_mul_firstBest_le_secondBest` | `Law/SevenEighths.lean` |
| Uniform lower bound: `rho r >= 2 sqrt(1 - R) / (1 + sqrt(1 - R))` for `r` in `[0, 1]`, using no result on bilateral trade | `lowerRatio_le_rho` | `Law/Ratio.lean` |
| Shape: `rho(1 - r) = rho r`; `rho r <= 1` and quasi-concavity, `min (rho r') (rho r'') <= rho (a r' + (1 - a) r'')`, on `[0, 1]` | `rho_one_sub`, `rho_le_one`, `min_rho_le_rho_mix` | `Law/Ratio.lean` |
| Upper bound from an explicit family of laws with atoms: `rho q <= UB q x k / FB q x k` for `q` in `[0, 1]`, `0 < x < 1/2`, `0 < k < 1`, hence `rho q <= B q`, the infimum of these bounds | `Auctions.Extremal.rho_le_UB_div_FB`, `Auctions.Extremal.rho_le_B` | `Extremal/Main.lean` |

The lower bound `7/8` comes from a mechanism that is efficient outside two squares of the value
plane determined by the two medians and a cut point. The upper bound comes from the family of
the paper: partner `0`'s value has `P(v > t) = (x/t)^k` on `[x, 1)` and an atom of mass `x^k`
at `1`, and partner `1`'s value has the law of `1 - v`. The library proves by weak duality that
the second best of the family is at most a closed form `UB q x k`
(`Auctions.Extremal.secondBest_le_UB`) and computes its first best `FB q x k`
(`Auctions.Extremal.firstBest_family`); at `x = (11/13)^13`, `k = 1/13` this gives
`rho(1/2) <= 0.968582` in exact rational arithmetic (the paper's value at numerically optimized
parameters is 0.968580). Concavity of `SB_r` in the share, the efficient shares and posted
prices also hold for arbitrary laws (files under `Auctions/Partnership/Law/`). On paper only
(not machine checked): the sharper value 0.968580, the limit at the endpoints and the conjecture
that this family is extremal.

**Distributions with continuous positive densities.** For every pair of value distributions with
continuous densities that are positive on compact intervals and every `r` in `[0, 1]` (all names
in the namespace `Auctions.TwoPartner`, all files under `Auctions/Partnership/`):

| Result | Lean name | File |
|---|---|---|
| Uniform lower bound: `SB_r >= 2 sqrt(1 - R) / (1 + sqrt(1 - R)) * FB_r`, using no result on bilateral trade | `lowerRatio_mul_firstBest_le_secondBest` | `UniformBound.lean` |
| Equal shares: `SB_{1/2} >= (2 sqrt 2 - 2) * FB_{1/2}`, about 0.828 | `sqrt_two_mul_firstBest_le_secondBest` | `UniformBound.lean` |
| One half at every share: `SB_r >= FB_r / 2` | `half_firstBest_le_secondBest` | `HalfEfficiency.lean` |
| For `R >= 3/4`: `SB_r >= FB_r / (2R)` | `firstBest_div_two_mul_max_le_secondBest` | `HalfEfficiency.lean` |
| Concavity: `r ↦ SB_r` is concave on `[0, 1]` | `concaveOn_secondBest` | `Mixing.lean` |
| Efficient share: some share, given by a common quantile of the two distributions, has `SB_r = FB_r` | `exists_efficientShare` | `EfficientShare.lean` |

Consequently, within this class, the worst case is strictly above one half at every interior
share, and bilateral trade (`r = 0` or `r = 1`), where one half is tight, is the unique worst
ownership structure (`Results.lean`, A8 and A9). For bilateral trade the library proves
`FB / 2 <= SB` for every pair in the class (`Auctions.BilateralTrade.half_firstBest_le_secondBest`,
`Auctions/HalfEfficiency/LowerBoundAll.lean`) and that one half cannot be improved
(`Auctions/HalfEfficiency/Tightness.lean`). [`RESULTS.md`](RESULTS.md) gives the full list, the
exact statements and the paper's numbering.

**Finite instances at equal shares.** For a finite instance of the dissolution problem at equal
shares (each partner has finitely many types, with constraints imposed at those types), the
library proves the duality step behind the sharp constant, without strong duality of linear
programming (namespace `Auctions.FinPartnership`, files under `Auctions/Partnership/Finite/`):
a rule with values in `[0, 1]` and nondecreasing interim net shares admits feasible utilities if
and only if its gains cover the two expected rents at every pair of anchor weights
(`Instance.exists_isFeasible_iff`, `Rent.lean`), and if for every budget multiplier `κ ≥ 0` and
every pair of anchor weights some such rule has Lagrangian value at least `c`, then `c` is at
most the second best (`Instance.le_secondBest_of_forall_lagrangian`, `Duality.lean`). The proof
uses one multiplier from strict separation in the plane and Sion's minimax theorem for the
anchor weights.

## What is new here

New, to the author's knowledge (the searches behind each claim are listed below):

- The worst-case ratio of second-best to first-best gains as a function of the ownership shares
  has not been studied before at interior shares. The uniform lower bound
  `2 sqrt(1 - R) / (1 + sqrt(1 - R))`, the explicit family of distributions that gives the upper
  bounds, and the conjecture that it is extremal are new.
- The first machine check of the one-half theorem for bilateral trade:
  `Auctions.BilateralTrade.half_firstBest_le_secondBest` proves `FB / 2 <= SB` for every seller
  and buyer distribution with a continuous density that is positive on a compact interval, and
  `Auctions.BilateralTrade.le_half_of_forall_mul_firstBest_le_secondBest` shows that no larger
  constant holds for this class. Its discrete core, an induction on the size of the seller's
  support together with an ironing step that refines the grid, differs from the proofs in the
  literature (Liu, Qin, Ren and Wang; Bei, Li, Wu and Zhou; Bergemann, Cai, Wang, Wu and Xu, as
  the author reads them).

Not new:

- The one-half theorem for bilateral trade, and the fact that one half cannot be improved, are
  due to Liu, Qin, Ren and Wang (2026); further proofs of the lower bound are given by Bei, Li,
  Wu and Zhou (2026) and by Bergemann, Cai, Wang, Wu and Xu (2026, for finite supports).
- The two-lot mechanism behind `SB_r >= FB_r / 2` at every share (`TwoPartner.secondBest_ge`)
  is the two-partner case of the reduction of partnership dissolving to bilateral trade of
  Blumrosen and Dobzinski ((Almost) efficient mechanisms for bilateral trading, arXiv:1604.04876,
  Section 5.1; *Games and Economic Behavior* 130, 2021). Their Theorem 5.1: if a dominant-strategy
  incentive compatible, individually rational and budget balanced bilateral mechanism achieves
  an α-approximation to the welfare, there is a partnership mechanism with the same properties
  that achieves an α-approximation to the optimal efficiency, for `n` partners with linear
  values, all distributions and all shares (with their posted price, α = 1 - 1/e). From it they
  conclude that "the extreme-ownership scenario of the partnership dissolving problem is actually
  the hardest to solve" (their Section 1.2). Their benchmark is welfare, the expected highest
  value; ours is the gains from trade, which subtract the value of the status quo
  `E[r v1 + (1 - r) v2]`. For nonnegative values a guarantee for the gains implies the same
  guarantee for welfare, not conversely, so their bounds say nothing about the ratio studied here, and by their Appendix B.1
  no dominant-strategy, ex post budget balanced and individually rational mechanism guarantees
  any constant fraction of the gains in bilateral trade. Their construction and their conclusion
  carry over to gains and the second best (Theorem 3.1 of the paper and the discussion after it).
- The Myerson–Satterthwaite impossibility theorem has been formalized in Lean before (all
  accessed 30 November 2026): for continuous types with atomless laws on compact intervals by
  Arthur F. Ramos
  ([Arthur742Ramos/myerson-satterthwaite-lean](https://github.com/Arthur742Ramos/myerson-satterthwaite-lean),
  described in the Hexagon preprint
  [hexagon:2610.00001v1](https://hexagonmath.org/2610.00001v1), "A Lean Formalization of
  Myerson-Satterthwaite Impossibility for Continuous Bilateral Trade"); for continuous positive
  densities in facebookresearch/atlas-lean
  ([pull request 9802](https://github.com/facebookresearch/atlas-lean/pull/9802)); and for
  dominant-strategy mechanisms in the same repository
  ([pull request 7680](https://github.com/facebookresearch/atlas-lean/pull/7680), deterministic
  mechanisms; [pull request 10677](https://github.com/facebookresearch/atlas-lean/pull/10677),
  trade probabilities and net transfers). This library proves the Myerson–Satterthwaite
  characterization of implementable trade rules (`Auctions.BilateralTrade.implementable_iff`)
  independently, for its class of distributions.
- Concavity in the ownership structure is known in related settings (Loertscher and Wasser 2019),
  and the existence of an ownership structure at which the first best is attainable is known in
  closely related forms (Che 2006; Schweizer 2006; Segal and Whinston 2011; Figueroa and Skreta
  2012; Loertscher and Wasser 2019). The paper includes short proofs in its notation, and the
  library formalizes them, because the new bounds are built on them.

Searches behind the novelty claims (all on 30 November 2026; details in the paper, footnote 1
and Section 11):

- Interior shares: the arXiv API (metadata search for "partnership dissolution", and for
  "partnership" with "dissolution", "dissolving" or "dissolve"); two web searches combining
  partnership dissolution with second best, first best, gains from trade, worst-case ratio,
  approximation and ownership shares; a survey of the literature on second-best and first-best
  gains in bilateral trade (arXiv queries, web searches, the papers on the constant 1/2); the
  reading of Section 5 of Blumrosen and Dobzinski. The only guarantees found at interior shares
  are Blumrosen and Dobzinski's, for welfare.
- Machine check: GitHub repository search ("Myerson-Satterthwaite lean", "myerson
  satterthwaite", "bilateral trade lean", "bilateral-trade lean", "gains from trade lean",
  "second-best bilateral trade"); GitHub code search for Lean files with `secondBest` and
  `firstBest`; the issues and pull requests of facebookresearch/atlas-lean ("Myerson",
  "Satterthwaite", "bilateral trade", "gains from trade", "second best"); Hexagon's site search
  ("Myerson-Satterthwaite"); a file-name scan of gametheoryinlean/EconCSLib; four web searches.
  None found a formalization of the one-half theorem or of any second-best bound. Private
  repositories, other proof assistants under other names, and later work are not covered.

## Building and checking

1. Install Lean through [elan](https://github.com/leanprover/elan). The repository pins its Lean
   version in `lean-toolchain` (`leanprover/lean4:v4.36.0`) and mathlib at tag `v4.36.0`
   (`lakefile.toml`, `lake-manifest.json`); elan picks them up automatically.
2. Clone and build:

   ```sh
   git clone https://github.com/AsianJeff2/partnership-dissolution-lean.git
   cd partnership-dissolution-lean
   lake exe cache get   # download prebuilt mathlib
   lake build
   ```

3. Check the results summary:

   ```sh
   lake env lean Results.lean
   ```

   [`Results.lean`](Results.lean) restates every theorem of [`RESULTS.md`](RESULTS.md), each
   proved by the library theorem named there, and prints the axioms behind each one.
4. Run the full check:

   ```sh
   scripts/check.sh
   ```

   It builds the library and fails on any `sorry` (in the build output or in the sources),
   `admit`, `native_decide` or `axiom` declaration. It then runs `AxiomAudit.lean`, which prints
   the axioms behind each of the 155 headline theorems; `AxiomAuditAll.lean`, which checks all
   4447 declarations of the library; and `Results.lean`. Only the three standard axioms of Lean
   and mathlib, `propext`, `Classical.choice` and `Quot.sound`, appear: no `sorry` and no added
   axiom. The last line of a successful run is `check.sh: all checks passed`. Continuous
   integration on GitHub runs the same check on every push.

## Layout

- `RESULTS.md`, `Results.lean` — the summary of results and its formal check
- `paper/` — the paper, *Ownership and the Worst-Case Efficiency of Partnership Dissolution*
  (working draft, November 2026): LaTeX sources and the compiled
  [`paper/partnership-dissolution.pdf`](paper/partnership-dissolution.pdf). Part I is about
  partnerships, Part II about bilateral trade and the formalization.
- `Auctions/` — the Lean library (`Auctions.lean` imports every module):
  - `Auctions/Partnership/` — two partners with different distributions: the first and second
    best at a share (`TwoPartner.lean`), the two-lot bound (`TwoLot.lean`), exchanging the
    partners (`Relabel.lean`), concavity (`Mixing.lean`), the efficient share
    (`EfficientShare.lean`, `EfficientRule.lean`, `NetGain.lean`), the uniform bound
    (`UniformBound.lean`), one half and `1/(2R)` (`HalfEfficiency.lean`); arbitrary laws, the
    worst-case ratio and the bound `7/8` at equal shares (`Law/`); the extremal family and the
    upper bounds on the worst-case ratio (`Extremal/`); finite instances at equal shares and
    the duality step behind the sharp constant (`Finite/`); and the
    Cramton–Gibbons–Klemperer theorems, also for arbitrary laws of the valuations
  - `Auctions/HalfEfficiency/` — first-best and second-best gains from trade: the benchmarks,
    the tightness of one half, the reduction of the lower bound to a discrete certificate, the
    certificate (`Certificate/`) and the lower bound for all pairs (`LowerBoundAll.lean`)
  - `Auctions/BilateralTrade/` — the Myerson–Satterthwaite theorems, the double auction, posted
    prices, the mirror symmetry that exchanges the two traders
  - `Auctions/Mechanism/`, `Auctions/Probability/`, `Auctions/MeasureTheory/`,
    `Auctions/Analysis/` — environments and mechanisms, the Krishna–Perry theorems, value
    distributions, and general lemmas
  - `Auctions/PublicGood/`, `Auctions/Affiliation/`, `Auctions/SymmetricAuction/`,
    `Auctions/Examples/` — public goods (Mailath and Postlewaite; Rob), auctions with affiliated
    signals (Milgrom and Weber), and worked examples
- `AxiomAudit.lean`, `AxiomAuditAll.lean`, `scripts/check.sh` — the axiom audits and the full
  check
- `STATUS.md` — what the library proves, area by area, and what it does not
- `docs/theorems.md` — every headline theorem of the library with its Lean name and file
- `docs/how-the-proofs-work.md` — the proofs in plain language
- `docs/proofs/`, `docs/new-results/` — LaTeX documents that follow the Lean proofs lemma by
  lemma (built as PDFs by continuous integration); `docs/notes/ties.tex`, a short note on ties
- `blueprint/` — informal proofs as dependency graphs of lemmas, each with its Lean name
- `FINDINGS.md` — textbook assumptions that the formal proofs did not need

## Scope and limits

- The classes of distributions. The worst-case ratio `rho` and its bounds (`7/8 <= rho(1/2)`,
  `rho(1/2) <= 0.968582`, the uniform lower bound), its symmetry and quasi-concavity, the
  concavity of the second best, the efficient shares and posted prices are stated for arbitrary
  probability laws on compact intervals, atoms and gaps allowed (`Auctions.ValueLaw`). The
  formal statements about bilateral trade, and the two-partner bounds that use them (one half,
  and `FB_r / (2R)` for `R >= 3/4`), are for independent values whose laws have continuous
  densities that are positive on a compact interval (`Auctions.ValueDistribution`); atoms, gaps
  in the support and vanishing densities are not covered there, and these two bounds are not
  formalized for arbitrary laws. The one-half theorem of Liu, Qin, Ren and Wang covers every
  distribution on `[0, 1]`.
- For arbitrary laws the incentive and participation constraints are imposed at every valuation
  of each law's interval, also outside its support, so `rho` is the worst case for that
  formulation; its lower bounds also bound the worst case with the constraints imposed on the
  supports only.
- The upper bound on `rho` from the extremal family is formalized, with the bound
  `rho(1/2) <= 0.968582` at one rational parameter point. Not formalized: the sharper value
  0.968580 of the family's bound at numerically optimized parameters, the limit at the
  endpoints, the conjecture and the numerical evidence (all in the paper); the statements of the
  paper for distributions outside the two classes above.
- [`STATUS.md`](STATUS.md) lists what is not formalized for the other results of the library.

## Origin and attribution

This repository is a snapshot of the author's Lean library
[auctions-lean-proof](https://github.com/AsianJeff2/auctions-lean-proof), where the general
theory of mechanisms, the bilateral-trade development and the new results were developed. All
the Lean code here comes from that library; please cite it as the source of the formal proofs.
This repository adds the paper, the results summary (`RESULTS.md`, `Results.lean`) and this
presentation. The Lean library keeps its name `Auctions`.

## How to cite

```bibtex
@misc{park2026partnership,
  author       = {Park, Michael},
  title        = {Ownership and the Worst-Case Efficiency of Partnership Dissolution},
  year         = {2026},
  note         = {Working draft, with a Lean formalization},
  howpublished = {\url{https://github.com/AsianJeff2/partnership-dissolution-lean}}
}

@misc{park2026auctionslean,
  author       = {Park, Michael},
  title        = {auctions-lean-proof: mechanism design in {Lean}},
  year         = {2026},
  howpublished = {\url{https://github.com/AsianJeff2/auctions-lean-proof}}
}
```

## References

The results build on the following papers (the full bibliography is in the paper).

- Myerson, R. B. and M. A. Satterthwaite (1983). Efficient mechanisms for bilateral trading.
  *Journal of Economic Theory* 29(2), 265–281.
- Cramton, P., R. Gibbons and P. Klemperer (1987). Dissolving a partnership efficiently.
  *Econometrica* 55(3), 615–632.
- Blumrosen, L. and S. Dobzinski (2021). (Almost) efficient mechanisms for bilateral trading.
  *Games and Economic Behavior* 130, 369–383. Preprint arXiv:1604.04876 (version 3, 2018), whose
  section and theorem numbers are cited here.
- Liu, Z., Y. Qin, Z. Ren and Z. Wang (2026). Second-best bilateral trade is 1/2 efficient.
  arXiv:2606.03849.
- Bei, X., B. Li, W. Wu and S. Zhou (2026). Second-best gains from trade in matching markets.
  arXiv:2609.18724.
- Bergemann, D., Y. Cai, K. Wang, J. Wu and R. Xu (2026). Second-best trade is half efficient in
  multidimensional markets. arXiv:2611.14489.
- Liu, Z., Y. Qin and Z. Wang (2026). From bilateral trade to matching markets: sharp gains from
  trade. arXiv:2609.30702.
- Segal, I. and M. D. Whinston (2011). A simple status quo that ensures participation (with
  application to efficient bargaining). *Theoretical Economics* 6(1), 109–125.
- Figueroa, N. and V. Skreta (2012). Asymmetric partnerships. *Economics Letters* 115(2),
  268–271.
- Loertscher, S. and C. Wasser (2019). Optimal structure and dissolution of partnerships.
  *Theoretical Economics* 14(3), 1063–1114.
- Che, Y.-K. (2006). Beyond the Coasian irrelevance: asymmetric information. Unpublished lecture
  notes, Columbia University.
- Schweizer, U. (2006). Universal possibility and impossibility results. *Games and Economic
  Behavior* 57(1), 73–85.
- Chatterjee, K. and W. Samuelson (1983). Bargaining under incomplete information. *Operations
  Research* 31(5), 835–851.
- de Moura, L. and S. Ullrich (2021). The Lean 4 theorem prover and programming language. In
  *Automated Deduction – CADE 28*, LNCS 12699, 625–635.
- The mathlib Community (2020). The Lean mathematical library. In *Proceedings of the 9th ACM
  SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020)*, 367–381.

## Author

Michael Park

## License

Apache License 2.0. See `LICENSE`.
