# Ownership and the Worst-Case Efficiency of Partnership Dissolution

Working draft, November 2026. Michael Park.

[`equal-partnership-sharp-constant.pdf`](equal-partnership-sharp-constant.pdf) is the compiled
paper, a working draft; `main.tex` and `sections/`
are its LaTeX sources. Part I (Sections 2 to 5) studies the worst-case ratio of second-best to
first-best gains in dissolving a two-person partnership as a function of the ownership shares;
Theorem 4.12 (Section 4, proof in Appendix D) gives the value at equal shares,
rho(1/2) = B(1/2) with 968579669716/10^12 <= rho(1/2) < 968579669717/10^12. Status: proved on
paper; computer-assisted (interval computations in integer arithmetic, two independent
programs). For value laws on bounded intervals the value is machine checked in Lean in this
repository, with `<=` for the upper bound (see [`../README.md`](../README.md) and Section 11 of
the paper); the general statement (laws with finite means) and the strict upper inequality are
not machine checked. The computations are described in Appendix D.4, and the
programs are in [`../certificates/`](../certificates/). Part II (Sections 6 to 11) gives the proof of the one-half theorem for bilateral trade
that the Lean library formalizes, and describes the formalization.
[`../RESULTS.md`](../RESULTS.md) lists which statements are machine checked.

To compile, run `latexmk -pdf main.tex` (or `tectonic main.tex`) in this directory. Besides the
standard packages the paper uses `natbib`, `pgfplots`, `enumitem`, `tabularx`, `booktabs`,
`microtype` and `placeins`. The output is `main.pdf`, which is not tracked.
