# Beyond the textbook statements: extensions, ties, and the efficiency of second-best bilateral trade

`main.tex` is a LaTeX document that explains the logic of the Lean proofs of the results of
this repository that go beyond the five textbook results: extensions of those results, the
remark on ties among efficient alternatives, the results on how far the second best is
from the first best in bilateral trade (after Liu, Qin, Ren and Wang, *Second-Best Bilateral
Trade is 1/2 Efficient*, arXiv:2606.03849), and lower bounds on the second best of dissolving a
partnership of two partners with different value distributions. It is written for a reader trained in economics
and measure theory who does not read Lean. Every definition, statement and step of each
argument is typeset as mathematics. Each theorem is stated with exactly the hypotheses of its
Lean statement, and each proof follows the lemmas of the Lean proof in the same order, with
the Lean name of each lemma next to it.

The companion document [`docs/proofs/`](../proofs/) covers the five textbook results; this
document uses its definitions and theorems.

Scope of the bilateral trade results: everything is proved within the library's class of
distributions (continuous positive densities on compact intervals). Within this class the lower
bound `FB / 2 ≤ SB` is proved for every pair of distributions, with no regularity assumption on
either trader, and the constant 1/2 is tight. Distributions without densities, in particular
distributions with atoms, are not covered. The results on dissolving a partnership are lower
bounds on the second best for the same class.

Layout:

- `main.tex` — title, introduction (relation to the companion document, what is proved, what
  is not proved, what "checked by Lean" means, how to read the Lean names, a remark on
  notation), and the bibliography
- `sections/extensions.tex` — Proposition 5.6 for any number of agents, the partnership
  theorem for an arbitrary law of the valuations, the first-price auction without the
  normalization `v(0, 0) = 0`, and numbers of the examples proved as theorems
- `sections/ties.tex` — ties and the agent-by-agent payment bound
- `sections/tightness.tex` — first best, second best, and the tightness of one half
- `sections/reduction.tex` — the lower bound, reduced to the discrete certificate property
- `sections/certificate.tex` — the proof of the certificate property and the lower bound for
  sellers with nondecreasing virtual cost
- `sections/general-sellers.tex` — the certificate without regularity (lower hull polygon,
  ironed rows, the fine scheme, the first-best comparison, coarse buyers, and the row function
  for rules that trade at or above the diagonal) and the lower bound for all pairs
- `sections/mirror.tex` — mirror symmetry of bilateral trade and the lower bound for buyers
  with nondecreasing virtual value
- `sections/partnership.tex` — two partners with different distributions: first-best
  decomposition, two lots, concavity of the second best in the share, an efficient share,
  posted prices, the uniform bound `2 √(1 − R) / (1 + √(1 − R))`, one half at every share,
  and the constant `1 / (2R)` for `R ≥ 3/4`

## Compiling

The document uses plain `article` class LaTeX with the packages `amsmath`, `amssymb`,
`amsthm`, `mathtools`, `hyperref` and `geometry` only, so any standard TeX installation
compiles it. From this directory run

```sh
latexmk -pdf main.tex
```

or, without `latexmk`, run `pdflatex main.tex` twice (the second run resolves the
cross-references and the table of contents).

Continuous integration on GitHub builds the PDF on every push (job
"Build the proofs PDF") and attaches it to the run, together with the companion document, as
the artifact `proofs-pdf`.
