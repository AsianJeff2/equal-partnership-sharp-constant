# Partnership dissolution in Lean

Two partners own shares `r` and `1 - r` of an asset and have private values; this repository
studies how much of the first-best gains from reallocating the asset the second best (the best
incentive compatible, individually rational, budget balanced mechanism) is guaranteed to capture,
whatever the two value distributions, as a function of the ownership shares. It contains a paper
on this question and a Lean 4 library, built on mathlib, that machine checks the lower bounds of
the paper and the theorem that second-best bilateral trade captures at least half of the
first-best gains, for value distributions with continuous positive densities on compact
intervals. A single command checks the summary of results in [`RESULTS.md`](RESULTS.md) against
the library.

## Main results

With `R = max(r, 1 - r)` the larger share, `FB_r` the first-best and `SB_r` the second-best
gains at the share `r`, for every pair of value distributions in the class and every
`r` in `[0, 1]` (all names in the namespace `Auctions.TwoPartner`, all files under
`Auctions/Partnership/`):

| Result | Lean name | File |
|---|---|---|
| Uniform lower bound: `SB_r >= 2 sqrt(1 - R) / (1 + sqrt(1 - R)) * FB_r`, using no result on bilateral trade | `lowerRatio_mul_firstBest_le_secondBest` | `UniformBound.lean` |
| Equal shares: `SB_{1/2} >= (2 sqrt 2 - 2) * FB_{1/2}`, about 0.828 | `sqrt_two_mul_firstBest_le_secondBest` | `UniformBound.lean` |
| One half at every share: `SB_r >= FB_r / 2` | `half_firstBest_le_secondBest` | `HalfEfficiency.lean` |
| For `R >= 3/4`: `SB_r >= FB_r / (2R)` | `firstBest_div_two_mul_max_le_secondBest` | `HalfEfficiency.lean` |
| Concavity: `r ↦ SB_r` is concave on `[0, 1]` | `concaveOn_secondBest` | `Mixing.lean` |
| Efficient share: some share, given by a common quantile of the two distributions, has `SB_r = FB_r` | `exists_efficientShare` | `EfficientShare.lean` |

Concavity, the efficient shares, posted prices and the uniform bound also hold for two arbitrary
laws of the values on compact intervals, atoms and gaps allowed (namespace
`Auctions.LawTwoPartner`, files under `Auctions/Partnership/Law/`). There the library defines
the worst-case ratio `rho r`, the infimum of `SB_r / FB_r` over all pairs of laws with
`FB_r > 0`, and proves `2 sqrt(1 - R) / (1 + sqrt(1 - R)) <= rho r <= 1` for `r` in `[0, 1]`
(`lowerRatio_le_rho`, `rho_le_one`), `rho(1/2) >= 2 sqrt 2 - 2` (`sqrt_two_le_rho_half`),
`rho(1 - r) = rho r` (`rho_one_sub`) and `min (rho r') (rho r'') <= rho (a r' + (1 - a) r'')`
(`min_rho_le_rho_mix`), all in `Ratio.lean`.

Consequently the worst case is strictly above one half at every interior share, and bilateral
trade (`r = 0` or `r = 1`), where one half is tight, is the unique worst ownership structure in
the class. On paper only (not machine checked): an explicit family of distributions shows that
the worst-case ratio at equal shares is at most 0.968580 and tends to one half at the endpoints,
and the paper conjectures that this family is extremal. For bilateral trade the library proves
`FB / 2 <= SB` for every pair in the class (`Auctions.BilateralTrade.half_firstBest_le_secondBest`,
`Auctions/HalfEfficiency/LowerBoundAll.lean`) and that one half cannot be improved
(`Auctions/HalfEfficiency/Tightness.lean`). [`RESULTS.md`](RESULTS.md) gives the full list, the
exact statements and the paper's numbering.

## What is new here

New, to the author's knowledge:

- The worst-case ratio of second-best to first-best gains as a function of the ownership shares
  has not been studied before at interior shares. The uniform lower bound
  `2 sqrt(1 - R) / (1 + sqrt(1 - R))`, the explicit family of distributions that gives the upper
  bounds, and the conjecture that it is extremal are new.
- This is the first machine-checked proof of the one-half theorem for bilateral trade, and of any
  result of this kind. Its discrete core, an induction on the size of the seller's support
  together with an ironing step that refines the grid, differs from the proofs in the
  literature.

Not new:

- The one-half theorem for bilateral trade, and the fact that one half cannot be improved, are
  due to Liu, Qin, Ren and Wang (2026); further proofs of the lower bound are given by Bei, Li,
  Wu and Zhou (2026) and by Bergemann, Cai, Wang, Wu and Xu (2026, for finite supports).
- Concavity in the ownership structure is known in related settings (Loertscher and Wasser 2019),
  and the existence of an ownership structure at which the first best is attainable is known in
  closely related forms (Che 2006; Schweizer 2006; Segal and Whinston 2011; Figueroa and Skreta
  2012; Loertscher and Wasser 2019). The paper includes short proofs in its notation, and the
  library formalizes them, because the new bounds are built on them.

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
   the axioms behind each of the 141 headline theorems; `AxiomAuditAll.lean`, which checks all
   3807 declarations of the library; and `Results.lean`. Only the three standard axioms of Lean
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
    (`UniformBound.lean`), one half and `1/(2R)` (`HalfEfficiency.lean`); and the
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

- The class of distributions. The formal statements about bilateral trade, and the two-partner
  bounds that use them (one half, and `FB_r / (2R)` for `R >= 3/4`), are for independent values
  whose laws have continuous densities that are positive on a compact interval
  (`Auctions.ValueDistribution`); atoms, gaps in the support and vanishing densities are not
  covered there. The one-half theorem of Liu, Qin, Ren and Wang covers every distribution on
  `[0, 1]`. Concavity, the efficient shares, posted prices, the uniform bound and the worst-case
  ratio are stated for arbitrary laws on compact intervals (`Auctions.ValueLaw`).
- The incentive and participation constraints are imposed at every valuation of each law's
  interval, also outside its support, so `rho` is the worst case for that formulation; its lower
  bounds also bound the worst case with the constraints imposed on the supports only.
- Not formalized: the upper-bound family and the bound 0.968580 at equal shares, the limit at the
  endpoints, the conjecture and the numerical evidence (all in the paper, and all about
  distributions with atoms); the statements of the paper for distributions outside the class.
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
