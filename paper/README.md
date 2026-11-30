# Ownership and the Worst-Case Efficiency of Partnership Dissolution

Working draft, November 2026. Michael Park.

[`partnership-dissolution.pdf`](partnership-dissolution.pdf) is the compiled paper; `main.tex`
and `sections/` are its LaTeX sources. Part I (Sections 2 to 5) studies the worst-case ratio of
second-best to first-best gains in dissolving a two-person partnership as a function of the
ownership shares; Part II (Sections 6 to 11) gives the proof of the one-half theorem for
bilateral trade that the Lean library formalizes, and describes the formalization.
[`../RESULTS.md`](../RESULTS.md) lists which statements are machine checked.

To compile, run `latexmk -pdf main.tex` (or `tectonic main.tex`) in this directory. Besides the
standard packages the paper uses `natbib`, `pgfplots`, `enumitem`, `tabularx`, `booktabs`,
`microtype` and `placeins`. The output is `main.pdf`, which is not tracked.
