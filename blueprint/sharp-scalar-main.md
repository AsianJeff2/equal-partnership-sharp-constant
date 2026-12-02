# The scalar problem at the constant `B(1/2)`: the inequality, the minimum and twelve digits

Target (namespace `Auctions.Extremal`): three statements about the infimum `B (1 / 2)` of the
bounds `UB (1 / 2) x k / FB (1 / 2) x k` of the family of
[extremal-family.md](extremal-family.md) over the parameters `0 < x < 1/2`, `0 < k < 1`.

| name | statement | file |
|---|---|---|
| `B_half_mul_Dxy_le_psi` | for `x, y ∈ [0, 1]`, `0 < k < 1`: `B (1 / 2) * Dxy x y k ≤ psi (x ^ k) (y ^ k)` | `Scalar/Main.lean` |
| `B_half_enclosure` | `968579669716 / 10^12 ≤ B (1 / 2) ≤ 968579669717 / 10^12` | `Extremal/Enclosure.lean` |
| `B_half_isLeast` | `B (1 / 2)` is the least element of the set of bounds: the infimum is attained | `Extremal/Minimum.lean` |

Also `bddBelow_ratio_half`, `B_half_le` (`B (1 / 2) ≤ 968582 / 10^6`) and
`seven_eighths_le_B_half` in `Scalar/Ratio.lean`.

Notation. `A = x^k`, `B = y^k` are the atom masses, `DAB A B k = Dxy (A^(1/k)) (B^(1/k)) k`.
`K = [1/2, 1]² × [1/32, 1/2]` is the box of `(A, B, k)` left by the boundary statements of
[sharp-scalar-boundary.md](sharp-scalar-boundary.md). The *core* is the box
`C = [163/200, 7/8]² × [3/50, 1/10]` of [sharp-scalar-covers.md](sharp-scalar-covers.md);
`coreDiag = [163/200, 7/8] × [3/50, 1/10]` is its diagonal in the coordinates `(a, k)`.
`β₂ = 968582 / 10^6`, `L = 968579669716 / 10^12`, `U = 968579669717 / 10^12`; note
`7/8 ≤ L < U < β₂ ≤ 31/32`.

What is used: the four statements `outer_cover`, `anti_cover`, `diag_cover`, `upper_point`
(with `upper_point_mem`) of the covers; `mul_Dxy_le_psi_of_not_box`, `Dxy_nonneg`,
`UB_div_FB_half_eq`, `Dxy_diag` of the boundary package; `psi_sub_mul_DAB_antidiag` and
`continuousOn_DAB` of [sharp-scalar-antidiag.md](sharp-scalar-antidiag.md);
`rho_le_UB_div_FB`, `rho_le_B`, `FB_pos`, the point `(x₀, k₀)` of `Extremal/Numeric.lean`; and
`seven_eighths_le_rho_half`.

## 1. The ratio on the diagonal (`Scalar/Ratio.lean`)

1. `rpow_rpow_one_div`, `DAB_rpow`. For `x, y ≥ 0`, `k ≠ 0`: `(x^k)^(1/k) = x`, hence
   `DAB (x^k) (y^k) k = Dxy x y k`. *Proof.* `Real.rpow_rpow_inv` and the definition of `DAB`.
2. `Dxy_diag_pos`. For `0 < x < 1/2`, `0 < k < 1`: `0 < Dxy x x k`. *Proof.*
   `Dxy x x k = 2 (1 - k) FB (1/2) x k` (`Dxy_diag`) and `FB_pos`.
3. `le_UB_div_FB_half_iff`, `UB_div_FB_half_le_iff`. For such `(x, k)` and every `c`:
   `c ≤ UB/FB ⟺ c * Dxy x x k ≤ psi (x^k) (x^k)`, and `UB/FB ≤ c ⟺ psi ≤ c * Dxy`.
   *Proof.* `UB/FB = psi (x^k) (x^k) / Dxy x x k` (`UB_div_FB_half_eq`) and item 2.
4. `bddBelow_ratio_half`. The set of bounds is bounded below. *Proof.* By `rho (1/2)`
   (`rho_le_UB_div_FB`).
5. `B_half_le_UB_div_FB`, `B_half_mul_Dxy_diag_le_psi`. `B (1/2)` is at most each bound, and
   `B (1/2) * Dxy x x k ≤ psi (x^k) (x^k)` at each parameter point. *Proof.* `csInf_le` with
   item 4; item 3.
6. `B_half_le`: `B (1/2) ≤ β₂`. *Proof.* Item 5 at `(x₀, k₀)`, with `UB_half` and `FB_half_ge`
   as in `rho_half_le`.
7. `seven_eighths_le_B_half`: `7/8 ≤ B (1/2)`. *Proof.* `7/8 ≤ rho (1/2) ≤ B (1/2)`.

## 2. The scalar inequality (`Scalar/Main.lean`)

8. `rpow_one_div_mem_params_of_core`. For `(a, k) ∈ coreDiag`, the pair `(a^(1/k), k)` is a
   parameter point: `0 < a^(1/k) < 1/2`, `0 < k < 1`. *Proof.* The overlap part of `anti_cover`
   at `(a, a, k)` is `2 a^(1/k) < 1`.
9. `DAB_diag_pos_of_core`, `UB_div_FB_half_eq_of_core`. For `(a, k) ∈ coreDiag`:
   `0 < DAB a a k`, and the bound of the family at `(a^(1/k), k)` is `psi a a / DAB a a k`.
   *Proof.* Items 8, 2 and `UB_div_FB_half_eq`, with `(a^(1/k))^k = a`.
10. `mul_Dxy_le_psi_of_not_core`. For `c ≤ β₂`, `x, y ∈ [0, 1]`, `0 < k < 1`: if
    `(x^k, y^k, k)` is not in the open box `(163/200, 7/8)² × (3/50, 1/10)`, then
    `c * Dxy x y k ≤ psi (x^k) (y^k)`. *Proof.* `Dxy ≥ 0`, so take `c = β₂`. If the point is
    not in `K` with `x + y < 1`: `mul_Dxy_le_psi_of_not_box` (`β₂ ≤ 31/32`). Otherwise
    `(x^k, y^k, k) ∈ K` (the masses are at most `1`) and `outer_cover` applies; item 1.
11. `psi_sub_mul_DAB_diag_le_of_core`. For `c ≥ 7/8` and `(A, B, k) ∈ C`, with
    `m = (A + B)/2`: `psi m m - c * DAB m m k ≤ psi A B - c * DAB A B k`. *Proof.*
    `psi_sub_mul_DAB_antidiag`. The segment between `(A, B)` and `(B, A)` stays in `C` (`C` is
    convex and symmetric; `segment_mem_Icc`), so `anti_cover` gives on it the overlap condition
    and `4 ≤ (7/8)(1 - k) antiS`; this forces `(1 - k) antiS ≥ 0`, hence
    `4 ≤ c (1 - k) antiS` for `c ≥ 7/8`.
12. `B_half_mul_DAB_diag_le_psi_of_core`. For `(a, k) ∈ coreDiag`:
    `B (1/2) * DAB a a k ≤ psi a a`. *Proof.* Items 5, 8 and 9.
13. **`B_half_mul_Dxy_le_psi`.** *Proof.* Outside the open core: item 10 with `c = B (1/2)`
    (item 6). In the open core, which is contained in `C`: item 11 with `c = B (1/2)` (item 7)
    and item 12 at `m`, which lies in `[163/200, 7/8]`; item 1 converts `DAB` to `Dxy`.
    The statement is in multiplied form and assumes no positivity of `Dxy x y k`: at
    `(x, y) = (1, 0)` and `(0, 1)` both `Dxy x y k` and `psi (x^k) (y^k)` are `0`, so the ratio
    is not defined there. Corollary `B_half_le_psi_div_Dxy`: for `x, y ∈ [0, 1]`, `0 < k < 1`
    with `0 < Dxy x y k`, `B (1/2) ≤ psi (x^k) (y^k) / Dxy x y k` (`le_div_iff₀`). No statement
    about an infimum of the ratio over the three parameters is made.

Regions. The hypothesis of `mul_Dxy_le_psi_of_not_box` is the negation of
`A ≥ 1/2, B ≥ 1/2, 1/32 ≤ k ≤ 1/2, x + y < 1`; its complement lies in the closed box `K`, on
which `outer_cover` is stated, and `outer_cover` excludes exactly the open core, on whose
closure `anti_cover` is stated. So the three regions cover `[0, 1]² × (0, 1)` with no gap.
`diag_cover` and `upper_point` are not used for item 13.

## 3. Twelve digits (`Extremal/Enclosure.lean`)

14. `mul_Dxy_diag_le_psi_of_le`. For `c ≤ L`, `x ∈ [0, 1]`, `0 < k < 1`:
    `c * Dxy x x k ≤ psi (x^k) (x^k)`. *Proof.* As item 10 on the diagonal, with `diag_cover`
    at the points with `(x^k, k)` on the diagonal of `K` and `x < 1/2`, and
    `mul_Dxy_le_psi_of_not_box` at all other points, in particular those with `x ≥ 1/2`
    (`L ≤ 31/32`).
15. `B_half_lower`: `L ≤ B (1/2)`. *Proof.* `le_csInf`, items 3 and 14.
16. `a₁`, `k₁` are the numbers of `upper_point`, `x₁ = a₁^(1/k₁)`. `x₁_k₁_mem_params`:
    `(x₁, k₁)` is a parameter point (item 8 and `upper_point_mem`).
    `UB_div_FB_half_x₁_k₁_le`: its bound is at most `U`. *Proof.* Item 9 and `upper_point`.
17. `B_half_upper`: `B (1/2) ≤ U`. *Proof.* Items 5 and 16.
18. **`B_half_enclosure`.** Items 15 and 17.

## 4. The minimum (`Extremal/Minimum.lean`)

`diagRatio (a, k) = psi a a / DAB a a k`.

19. `continuousOn_diagRatio`. `diagRatio` is continuous on `coreDiag`. *Proof.*
    `continuousOn_DAB` composed with `(a, k) ↦ (a, a, k)`; `psi` is a polynomial; the
    denominator is positive (item 9).
20. `exists_isMinOn_diagRatio`. `diagRatio` has a minimum on `coreDiag`. *Proof.* `coreDiag`
    is compact and not empty; item 19.
21. `UB_div_FB_half_eq_diagRatio`, `diagRatio_eq_UB_div_FB_half`. The bound at a parameter
    point `(x, k)` is `diagRatio (x^k, k)`; `diagRatio` at a point `(a, k)` of `coreDiag` is
    the bound at `(a^(1/k), k)`. *Proof.* `UB_div_FB_half_eq` with item 1; item 9.
22. `le_UB_div_FB_half_of_not_core`. At a parameter point with `(x^k, k) ∉ coreDiag` the bound
    is at least `β₂`. *Proof.* Items 3 and 10 at `y = x`.
23. `diagRatio_a₁_k₁_lt`: `diagRatio (a₁, k₁) < β₂`. *Proof.* Item 16 and `U < β₂`.
24. `exists_min_UB_div_FB_half`. Some parameter point has the least bound. *Proof.* Let `p`
    be a minimizer of item 20 and take `(p.1^(1/p.2), p.2)` (item 8). A parameter point with
    `(x^k, k) ∈ coreDiag` has bound `diagRatio (x^k, k) ≥ diagRatio p`; any other has bound
    `≥ β₂ > diagRatio (a₁, k₁) ≥ diagRatio p` (items 22, 23).
25. **`B_half_isLeast`.** The least bound of item 24 is the infimum (`IsLeast.csInf_eq`).

Nothing is stated about uniqueness of the minimizer.

## 5. Adaptations of the plan

1. Two files were added to the two planned ones: `Scalar/Ratio.lean` (items 1 to 7, no
   computation) and `Extremal/Enclosure.lean` (items 14 to 18).
2. `B_half_isLeast` does not use continuity of `UB / FB` in `(x, k)` through `betaInt`; it uses
   the continuity of `DAB` in `(A, k)` (`continuousOn_DAB`) on the compact rectangle
   `coreDiag`, and the outer cover in place of a minimizing sequence: outside `coreDiag` the
   bound is at least `β₂`, above the value at `(a₁, k₁)`. `diag_cover` is used only for the
   lower bound of `B_half_enclosure`.
3. The planned names and statements `bddBelow_ratio_half`, `B_half_le`,
   `B_half_mul_Dxy_le_psi`, `B_half_isLeast`, `B_half_enclosure` are unchanged.
4. One statement was added to the planned ones: `B_half_le_psi_div_Dxy`, the inequality of
   item 13 as a bound on the ratio at the points with `0 < Dxy x y k`.
