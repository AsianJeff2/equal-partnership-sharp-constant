# How the proofs work: the mathematics behind the Lean development

`main.tex` is a LaTeX document that explains the logic of each Lean proof in this
repository in mathematical language, for a reader trained in economics and measure theory
who does not read Lean. Every definition, statement and step of each argument is typeset as
mathematics. Each theorem is stated with exactly the hypotheses of its Lean statement, and
each proof follows the lemmas of the Lean proof in the same order, with the Lean name of
each lemma next to it.

Layout:

- `main.tex` — title, introduction (what the library proves, what "checked by Lean" means,
  how to read the Lean names, the two ideas shared by the proofs, a table of notation),
  and the bibliography
- `sections/krishna-perry.tex` — the Krishna–Perry / Williams theorems
- `sections/partnership.tex` — the Cramton–Gibbons–Klemperer theorems
- `sections/bilateral-trade.tex` — the Myerson–Satterthwaite theorems and the double auction
- `sections/public-good.tex` — the Mailath–Postlewaite free-rider theorem
- `sections/affiliation.tex` — the Milgrom–Weber theorems on affiliated signals

## Compiling

The document uses plain `article` class LaTeX with the packages `amsmath`, `amssymb`,
`amsthm`, `mathtools` and `hyperref` only, so any standard TeX installation compiles it.
From this directory run

```sh
latexmk -pdf main.tex
```

or, without `latexmk`, run `pdflatex main.tex` twice (the second run resolves the
cross-references and the table of contents).

Continuous integration on GitHub builds the PDF on every push (job "Build the proofs
PDF") and attaches `main.pdf` to the run as the artifact `proofs-pdf`.
