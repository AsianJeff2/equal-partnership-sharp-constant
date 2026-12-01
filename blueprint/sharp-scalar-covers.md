# Covers of the scalar problem

Target (`Auctions/Partnership/Scalar/Cover/`): four statements with explicit rational regions
and constants, proved by covers of boxes that the evaluator of
[sharp-scalar-evaluator.md](sharp-scalar-evaluator.md) accepts. Every leaf of a cover is
evaluated by the kernel (`decide +kernel`); no statement uses `native_decide`.

Notation. `K = [1/2, 1]² × [1/32, 1/2]` is the box of `(A, B, k)` left by the boundary
statements of [sharp-scalar-boundary.md](sharp-scalar-boundary.md);
`C = [163/200, 7/8]² × [3/50, 1/10]` (that is `[0.815, 0.875]² × [0.06, 0.10]`) is the box of
the convexity condition of [sharp-scalar-antidiag.md](sharp-scalar-antidiag.md).

## 1. Statements (`Assemble.lean`, namespace `Auctions.Scalar`)

| name | statement |
|---|---|
| `outer_cover` | for `A, B ∈ [1/2, 1]`, `k ∈ [1/32, 1/2]` and `(A, B, k)` not in the open box `(163/200, 7/8)² × (3/50, 1/10)`: `968582 / 10^6 * DAB A B k ≤ psi A B` |
| `anti_cover` | on `C`: `4 ≤ 7/8 * (1 - k) * antiS A B k` and `A^(1/k) + B^(1/k) < 1` |
| `diag_cover` | for `A ∈ [1/2, 1]`, `k ∈ [1/32, 1/2]`: `968579669716 / 10^12 * DAB A A k ≤ psi A A` |
| `upper_point` | at `a = 1903315921165105 / 2^51`, `k = 5588413287807867 / 2^56`: `psi a a ≤ 968579669717 / 10^12 * DAB a a k` |

`upper_point_mem` records that the point of `upper_point` lies in `C`, so `anti_cover` gives the
overlap condition `2 a^(1/k) < 1` there. `outer_cover` removes the interior of `C` only; it
contains the statement on `K \ C`.

How they are meant to be used. Outside `K` the boundary statements give the scalar inequality
for every constant at most `31/32` (`one_sub_mul_Dxy_le_psi` for `k ≤ 1/32`, and the
statements for a mass at most `1/2` and for `k ≥ 1/2`). On `K` outside `C`, `outer_cover`
gives it for every constant at most `968582 / 10^6`. On `C`, for a constant `c ≥ 7/8`,
`anti_cover` gives the hypotheses of `psi_sub_mul_DAB_antidiag` on every segment between
`(A, B)` and `(B, A)` (the box is convex and symmetric), which reduces the inequality to the
diagonal. `diag_cover` and `upper_point` bound the infimum of `psi / DAB` on the diagonal
between `968579669716 / 10^12` and `968579669717 / 10^12`.

## 2. Format of a cover (`Basic.lean`)

* `OnBox p a₀ a₁ b₀ b₁ k₀ k₁`: the predicate `p A B k` holds on the box with these rational
  ends. Three predicates are used: `Gap c` (`c * DAB A B k ≤ psi A B`), `GapLe c` (the same
  under `A ≤ B`) and `Anti c` (the convexity condition with the overlap condition).
  `OnDiag c a₀ a₁ k₀ k₁` is the statement on the diagonal.
* `checkLeaves P c [(kind₁, b₁), …] = true` and `checkAntis P c [b₁, …] = true`: the tests of
  the evaluator on every member of a list. A generated theorem of this form holds at most 8
  leaves and is proved by `decide +kernel`. `leaf`, `leafLe`, `leafDiag`, `leafAnti` turn the
  head of an accepted list into the statement on its box (`checkLeaf_sound`,
  `checkAnti_sound`); `checkLeaves_tail`, `checkAntis_tail` give the rest of the list. A leaf
  of the diagonal is a box whose intervals of `A` and `B` coincide.
* `splitA m`, `splitB m`, `splitK m` (and `splitD m`, `splitDK m` on the diagonal): the
  statement on a box follows from the statements on its two parts cut at the point `m` of one
  coordinate. *Proof.* `le_total` on the coordinate and `m`. No relation between `m` and the
  ends of the box is needed, and nothing is computed.
* `skipLe`: a box with `b₁ < a₀` contains no point with `A ≤ B`, so `GapLe` holds on it. The
  comparison of the two rationals is a `decide +kernel`.

A generated file `Tree.lean` proves the statement on a region as a tree of these lemmas: a
term per subtree of at most 40 leaves, and named theorems for larger subtrees. The covering
property of the subdivision is therefore proved by the splitting lemmas, not by a checker.

## 3. The regions

The outer cover treats the points with `A ≤ B` (`GapLe`) and is extended by `DAB_comm` and
`psi_comm`. It consists of seven boxes whose union contains `K` minus the interior of `C`
within `A ≤ B` (`outer_cover_of_le`: cases on `k`, then on `A`, then on `B`; in the last case
`163/200 < A ≤ B < 7/8` contradicts the hypothesis).

| region (directory) | box of `(A, B, k)` | test | precision | leaves (ordered / zero / first) |
|---|---|---|---|---|
| `OuterLow` | `[1/2, 1]² × [1/32, 3/50]` | `GapLe`, `c = 968582/10^6` | 56 | 2,125 (22 / 568 / 1,535) |
| `OuterMidLeft` | `[1/2, 163/200] × [1/2, 1] × [3/50, 1/10]` | same | 56 | 2,799 (1 / 615 / 2,183) |
| `OuterMidRight` | `[7/8, 1] × [1/2, 1] × [3/50, 1/10]` | same | 56 | 467 (35 / 142 / 290) |
| `OuterMidTop` | `[163/200, 7/8] × [7/8, 1] × [3/50, 1/10]` | same | 56 | 970 (6 / 74 / 890) |
| `OuterHighA` | `[1/2, 1]² × [1/10, 1/8]` | same | 56 | 1,580 (39 / 439 / 1,102) |
| `OuterHighB` | `[1/2, 1]² × [1/8, 1/4]` | same | 56 | 2,561 (192 / 1,183 / 1,186) |
| `OuterHighC` | `[1/2, 1]² × [1/4, 1/2]` | same | 56 | 650 (98 / 375 / 177) |
| `Diag` | `A ∈ [1/2, 1]`, `k ∈ [1/32, 1/2]` | `OnDiag`, `c = 968579669716/10^12` | 64 | 3,300 (26 / 53 / 3,221) |
| `Conv` | `C` | `Anti`, `c = 7/8` | 48 | 64 |

Total: 11,152 leaves of the outer cover, 3,300 of the diagonal, 64 of the convexity
condition; 14,516 evaluations in all, and one more for `upper_point` (precision 64). In the
outer regions the boxes with `B < A` throughout are left out (`skipLe`); a box that touches
the diagonal `A = B` is covered.

## 4. How the covers are produced

Nothing in this section is trusted: Lean checks the generated files like any other file.

1. `scripts/gen_cover.lean` (run by the Lean interpreter) takes a box, a constant and a
   precision. It calls the library's own `checkLeaf` (kinds ordered, zero, first, in this
   order) or `checkAnti`; if no test succeeds it bisects the box and continues with the two
   halves. Inside the overlap region the coordinate that is cut is the one with the largest
   term of the first-order loss (`|∂_i gap| h_i` from `gradBox`); elsewhere it is the
   coordinate for which more halves pass a test of order zero, then the widest. It prints the
   tree in preorder (`L kind`, `X` for a box left out, `S coordinate num den`).
2. `scripts/gen_cover.py generate` reads the trees, recomputes the boxes with exact rationals
   and writes `Cover/<Region>/Leaves??.lean` (lists of leaves, at most 960 leaves per file)
   and `Cover/<Region>/Tree.lean`.

To regenerate, from the root of the repository (`TREES` is any directory outside it):

    python3 scripts/gen_cover.py search TREES 6      # about 10 minutes
    python3 scripts/gen_cover.py generate TREES
    lake build

The regions, constants and precisions are the table `REGIONS` of `scripts/gen_cover.py`.
The search is deterministic, so it reproduces the committed files.

## 5. Adaptations of the plan

1. The covers are computed from the root boxes by bisection with the library's evaluator, not
   taken from the boxes of the earlier Python certificate.
2. The outer cover is run at the constant `968582/10^6` itself (the earlier cover used
   `9687/10^4`) and removes exactly the interior of `C`.
3. A list of leaves holds up to 8 boxes (the plan: at most 3). The evaluator of
   [sharp-scalar-evaluator.md](sharp-scalar-evaluator.md) needs about 0.1 s and little memory
   per leaf, so larger lists and larger files cost less than the import of the library in
   each additional file.
4. The symmetric half of the outer cover is the set `A ≤ B` including the diagonal; boxes of
   the other half are left out only when they do not meet the diagonal.
5. No region or constant of the plan is weakened: the 12-digit bounds of the diagonal and the
   full outer cover are proved.

## 6. Measurements

Machine: 10-core Apple M5, 16 GB, Lean v4.36.0; other jobs were running on the machine.

| What | Measurement |
|---|---|
| generated sources | 29 files (20 of leaves, 9 trees), 2.9 MB; compiled `.olean` files 22 MB |
| one file of leaves alone (`OuterMidRight/Leaves00`, 467 leaves, precision 56) | 38.8 s user, 0.083 s per leaf |
| 240 leaves of the diagonal alone (precision 64) | 28.0 s user, 0.11 s per leaf |
| a file that only imports `Cover/Basic.lean` | 1.7 s user, 4.7 s elapsed |
| all 30 files of `Cover/` after `Basic.lean`, 5 Lean processes at a time, machine shared | 1,427 s elapsed, 2,298 s user, 486 s system |
| single files in that build | a file of 960 leaves: 100 to 970 s elapsed, depending on the load of the machine; a tree: 3 to 31 s |
| peak memory footprint of a Lean process in that build | 0.45 GB (the resident size reported is 5.95 GB, of which 5.8 GB are the mapped imports, the same for a file that only imports `Cover/Basic.lean`) |

At 0.08 to 0.11 s per leaf, the 14,516 leaves amount to 19 to 27 minutes of processor time
when files are compiled one at a time (an estimate from the two single-file measurements); the
build of all files together on the shared machine used 38 minutes of user time and 24 minutes
of elapsed time. Kernel checking of the theorems of one file runs on several threads.
