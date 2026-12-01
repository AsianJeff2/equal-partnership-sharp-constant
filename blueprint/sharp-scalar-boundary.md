# The scalar problem of the constant at equal shares: diagonal link and boundary regimes

Target files: `Auctions/Partnership/Scalar/Diagonal.lean` and
`Auctions/Partnership/Scalar/Boundary.lean`, with the supporting files listed in Section 0.
Definitions are in `Auctions/Partnership/Scalar/Defs.lean` (shared, not edited here).

Notation. `0 < k < 1`, `x, y ∈ [0, 1]`, `A = x^k`, `B = y^k`.

    psi(A, B) = 1 - A - B + 2AB = AB + (1 - A)(1 - B)
    H(x, y)   = ∫_x^{1-y} t^{-k} (1 - t)^{-k} dt                                  (Hint)
    D(x, y)   = 1 - k + k(x + y) + A + B - 2A(1-y)^{1-k} - 2B(1-x)^{1-k} + 2(1-k) A B H    if x + y < 1
              = A + B - k(x + y) - 1 + k                                          if x + y ≥ 1   (Dxy)

The first line of `D` is the *overlap formula* (`DxyOverlap`, defined for all real arguments), the
second the *ordered formula*. For independent `V_x`, `V_y` with `P(V_x > t) = min(1, (x/t)^k)` on
`[0, 1)`, `D = (1 - k) E|V_x + V_y - 1|`. This interpretation motivates the steps, but no step
below uses it: every proof works with the two formulas. (The identification with the laws belongs
to another package.)

Results.

| name | statement |
|---|---|
| `Dxy_comm` | `D(x, y) = D(y, x)` for all real `x, y, k` |
| `Dxy_diag`, `psi_diag` | `D(x, x) = 2(1-k) FB(1/2, x, k)` for `0 < x < 1/2`; `psi(A, A) = 2(1-k) UB(1/2, x, k)` for `k ≠ 1` |
| `UB_div_FB_half_eq` | `UB(1/2)/FB(1/2) = psi(A, A)/D(x, x)` on the parameter set of the family |
| `Dxy_nonneg`, `Dxy_le_one_sub` | `0 ≤ D ≤ 1 - k` |
| `Dxy_le_psi_of_ordered` | `D ≤ psi` if `x + y ≥ 1` |
| `Dxy_le_psi_of_mass_le_half` | `D ≤ psi` if `A ≤ 1/2` or `B ≤ 1/2` |
| `one_sub_mul_Dxy_le_psi` | `(1 - k) D ≤ psi` |
| `Dxy_le_psi_of_half_le` | `D ≤ psi` if `A, B ≥ 1/2` and `k ≥ 1/2` |
| `mul_Dxy_le_psi_of_not_box` | `c D ≤ psi` for `c ≤ 31/32` outside the box `A, B ≥ 1/2`, `1/32 ≤ k ≤ 1/2`, `x + y < 1` |

## 0. Files

| file | content | depends on |
|---|---|---|
| `Analysis/ChebyshevIntegral.lean` | Chebyshev's integral inequality on an interval (C1, C2) | mathlib |
| `Scalar/Diagonal.lean` | symmetry, the diagonal identities (S1 to S6) | `Defs`, `Extremal/Main` |
| `Scalar/Overlap.lean` | overlap formula, seam, edges, power facts, integrand of `H` (O1 to O8) | `Defs` |
| `Scalar/Reverse.lean` | the reverse-gain integral `R⁻` (R1 to R6) | `Overlap` |
| `Scalar/Survival.lean` | the tail function and its integrals (T1 to T8) | `Overlap` |
| `Scalar/Bounds.lean` | bounds for each formula and for the edge (B1 to B7) | `ChebyshevIntegral`, `Reverse`, `Survival` |
| `Scalar/Slope.lean` | derivatives in `y` on the overlap region (D1 to D8) | `Overlap` |
| `Scalar/MassHalf.lean` | a mass at most one half, overlap region (M1 to M8) | `Slope` |
| `Scalar/Boundary.lean` | the assembled statements (F1 to F9) | `Bounds`, `Diagonal`, `MassHalf` |

`Diagonal`, `Overlap`, `ChebyshevIntegral` have no dependence on each other; `Reverse`, `Survival`
and `Slope` depend only on `Overlap`; so the files can be proved in parallel.

## 1. Chebyshev's integral inequality (`Analysis/ChebyshevIntegral.lean`)

**C1** (`intervalIntegral_sub_mul_sub_nonpos`). Let `f` be nonincreasing and `g` nondecreasing on
`[a, b]`, with `f`, `g`, `fg` integrable, and `t ∈ [a, b]`. Then
`∫ fg - f(t) ∫ g - g(t) ∫ f + (b - a) f(t) g(t) ≤ 0`.
*Proof.* The left side is `∫_a^b (f(s) - f(t)) (g(s) - g(t)) ds` by linearity. For `s ≤ t` the first
factor is nonnegative and the second nonpositive; for `s ≥ t` the signs are exchanged. So the
integrand is nonpositive on `[a, b]`.

**C2** (`intervalIntegral_mul_le_of_antitoneOn_of_monotoneOn`). Under the same hypotheses,
`(b - a) ∫ fg ≤ ∫ f ∫ g`.
*Proof.* Integrate C1 over `t ∈ [a, b]`. By linearity the integral of the left side of C1 is
`2 ((b - a) ∫ fg - ∫ f ∫ g)`, and it is nonpositive.

## 2. Symmetry and the diagonal (`Scalar/Diagonal.lean`)

**S1** (`Hint_comm`). `H(x, y) = H(y, x)` for all real `x, y, k`.
*Proof.* The substitution `t ↦ 1 - t` maps `[y, 1 - x]` onto `[x, 1 - y]` and leaves
`t^{-k} (1 - t)^{-k}` unchanged. The change of variables for interval integrals needs no
integrability hypothesis.

**S2** (`Dxy_comm`). `D(x, y) = D(y, x)` for all real `x, y, k`.
*Proof.* The condition `x + y < 1` and both formulas are symmetric; use S1 for `H`.

**S3** (`Dxy_diag`). For `0 < x < 1/2`: `D(x, x) = 2(1 - k) FB(1/2, x, k)`.
*Proof.* `2x < 1`, so `D(x, x)` is the overlap formula with `H(x, x) = betaInt x k`. Expanding
`FB(1/2) = meanGap/2 + revGains` with `meanGap = 2(A - kx)/(1 - k) - 1` and
`revGains = 1 - 2x - 2A((1-x)^{1-k} - x^{1-k})/(1-k) + A² betaInt` and using `A x^{1-k} = x`
gives `2(1-k) FB(1/2) = 1 - k + 2kx + 2A - 4A(1-x)^{1-k} + 2(1-k) A² betaInt`.

**S4** (`psi_diag`). For `k ≠ 1`: `psi(A, A) = 2(1 - k) UB(1/2, x, k)`.
*Proof.* `UB(1/2) = (A² - A + 1/2)/(1 - k)` and `psi(A, A) = 1 - 2A + 2A²`.

**S5** (`UB_div_FB_half_eq`, `UB_div_FB_half_eq_of_mem_params`). For `0 < x < 1/2`:
`UB(1/2)/FB(1/2) = psi(A, A)/D(x, x)`.
*Proof.* S3 and S4; cancel the common factor `2(1 - k) ≠ 0`. (If the denominators vanish both
quotients are `0` in Lean, so no positivity is needed.)

**S6** (`B_half_eq_sInf`). `B(1/2) = inf { psi(A, A)/D(x, x) : 0 < x < 1/2, 0 < k < 1 }`.
*Proof.* `B(1/2)` is the infimum of `UB(1/2)/FB(1/2)` over the same set; apply S5 pointwise.

## 3. The overlap formula (`Scalar/Overlap.lean`)

**O1** (`Dxy_of_lt`, `Dxy_of_le`). The two branches of `D`. *Proof.* Definition.

**O2** (`rpow_mul_rpow_one_sub_self`). `x^k x^{1-k} = x` for `x ≥ 0` and all real `k`.
*Proof.* Addition of exponents; valid at `x = 0` because the sum of the exponents is `1 ≠ 0`.

**O3** (`rpow_le_mul_add_one_sub`). `x^k ≤ kx + 1 - k` for `x ≥ 0`, `0 ≤ k ≤ 1`.
*Proof.* Bernoulli's inequality `(1 + s)^k ≤ 1 + ks` with `s = x - 1 ≥ -1`.

**O4** (`DxyOverlap_of_add_eq_one`). If `x, y ≥ 0` and `x + y = 1`, the overlap formula equals the
ordered formula; both are `A + B - 1`.
*Proof.* `H` is an integral over a degenerate interval, `A(1-y)^{1-k} = A x^{1-k} = x` and
`B(1-x)^{1-k} = y` by O2; so the overlap formula is `1 + A + B - 2(x + y) = A + B - 1`.

**O5** (`DxyOverlap_zero_left`, `DxyOverlap_zero_right`, `Dxy_zero_left`). For `k > 0`:
overlap formula at `x = 0` is `1 - k + ky - B`, at `y = 0` it is `1 - k + kx - A`; and
`D(0, y) = 1 - k + ky - B` for `y ≤ 1`.
*Proof.* `0^k = 0` kills three terms and `1^{1-k} = 1`. For `D(0, 1)` the ordered formula gives
`0`, which is the value of `1 - k + ky - B` at `y = 1`.

**O6** (`Hint_nonneg`). `H(x, y) ≥ 0` for `x, y ≥ 0`, `x + y ≤ 1`.
*Proof.* The integrand is nonnegative on `[x, 1 - y] ⊆ [0, 1]` and `x ≤ 1 - y`.

**O7** (`continuousOn_hintIntegrand`). `t ↦ t^{-k} (1 - t)^{-k}` is continuous on `(0, 1)`.
*Proof.* Powers of functions that do not vanish.

**O8** (`intervalIntegrable_hintIntegrand`). For `x, y > 0`, `x + y ≤ 1` the integrand of `H` is
integrable on `[x, 1 - y]`. *Proof.* `[x, 1 - y] ⊆ (0, 1)` and O7.

## 4. The reverse-gain integral (`Scalar/Reverse.lean`)

Throughout `x, y > 0`, `x + y ≤ 1`. Put

    R⁻(x, y) = ∫_x^{1-y} (1 - A t^{-k}) (1 - B (1 - t)^{-k}) dt          (revPair)

(the integrand is `P(V_x ≤ t) P(V_y < 1 - t)`, so `R⁻ = E(1 - V_x - V_y)⁺`).

**R1** (`rpow_mul_rpow_neg_mem`). For `0 < x ≤ t ≤ 1` and `k ≥ 0`: `A ≤ A t^{-k} ≤ 1`.
*Proof.* `t^{-k} ≥ 1` because `t ≤ 1`; and `A t^{-k} = (x/t)^k ≤ 1` because `x ≤ t`.

**R2** (`intervalIntegrable_revPairIntegrand`). The integrand of `R⁻` is integrable on
`[x, 1 - y]`. *Proof.* It is continuous on `[x, 1 - y] ⊆ (0, 1)`.

**R3** (`revPair_eq`). For `k < 1`:
`(1 - k) R⁻ = 1 - k + k(x + y) - A(1-y)^{1-k} - B(1-x)^{1-k} + (1 - k) A B H`.
*Proof.* Expand the product into `1 - A t^{-k} - B(1-t)^{-k} + AB t^{-k}(1-t)^{-k}` and integrate:
`∫_x^{1-y} t^{-k} = ((1-y)^{1-k} - x^{1-k})/(1-k)`,
`∫_x^{1-y} (1-t)^{-k} = ((1-x)^{1-k} - y^{1-k})/(1-k)` (substitution `t ↦ 1 - t`). Multiply by
`1 - k`, use `A x^{1-k} = x`, `B y^{1-k} = y` (O2), and
`(1-k)(1 - x - y) + x + y = 1 - k + k(x + y)`.

**R4** (`DxyOverlap_eq_revPair`). For `k < 1`:
overlap formula `= A + B - k(x + y) - 1 + k + 2(1 - k) R⁻`.
*Proof.* Substitute R3; the identity is linear.

**R5** (`revPair_nonneg`, `revPair_le`). For `k ≥ 0`: `0 ≤ R⁻ ≤ (1 - A)(1 - B)(1 - x - y)`.
*Proof.* By R1 (applied to `(x, t)` and to `(y, 1 - t)`) the two factors of the integrand lie in
`[0, 1 - A]` and `[0, 1 - B]` on `[x, 1 - y]`; the interval has length `1 - x - y`.

**R6** (`revPair_add_le`). For `k ≥ 0`: `R⁻ + A B H ≤ 1 - x - y`.
*Proof.* With `u = A t^{-k}`, `w = B (1-t)^{-k}` in `[0, 1]` (R1), the left side is the integral of
`(1 - u)(1 - w) + uw = 1 - u - w + 2uw ≤ 1`, since `uw ≤ u` and `uw ≤ w`.

## 5. The tail function (`Scalar/Survival.lean`)

    S_x(t) = A max(x, t)^{-k}          (powerTail x k t)

**T1** (`powerTail_of_le`, `powerTail_of_ge`). For `x > 0`: `S_x(t) = 1` if `t ≤ x`; and
`S_x(t) = A t^{-k}` if `t ≥ x`. *Proof.* Definition and `A x^{-k} = 1`.

**T2** (`continuous_powerTail`, `antitone_powerTail`, `powerTail_nonneg`). For `x > 0`, `S_x` is
continuous; for `k ≥ 0` it is nonincreasing; it is nonnegative.
*Proof.* `max(x, t) ≥ x > 0` is continuous and nondecreasing in `t`, and `s ↦ s^{-k}` is
continuous and nonincreasing on `(0, ∞)`.

**T3** (`integral_powerTail`). For `0 < x ≤ 1`, `k < 1`: `∫_0^1 S_x = (A - kx)/(1 - k)`.
*Proof.* `∫_0^x 1 + ∫_x^1 A t^{-k} dt = x + A(1 - x^{1-k})/(1-k) = x + (A - x)/(1 - k)`.

**T4** (`integral_powerTail_mul_left`). For `x, y > 0`, `x + y ≤ 1`, `k < 1`:
`∫_0^x S_x(t) S_y(1 - t) dt = B(1 - (1-x)^{1-k})/(1 - k)`.
*Proof.* On `[0, x]`: `S_x = 1`, and `1 - t ≥ 1 - x ≥ y`, so `S_y(1 - t) = B(1-t)^{-k}`.

**T5** (`integral_powerTail_mul_mid`). For `x + y ≤ 1`:
`∫_x^{1-y} S_x(t) S_y(1 - t) dt = A B H`.
*Proof.* On `[x, 1 - y]`: `t ≥ x` and `1 - t ≥ y`, so the integrand is `AB t^{-k}(1-t)^{-k}`.

**T6** (`integral_powerTail_mul_right`). For `x, y > 0`, `x + y ≤ 1`, `k < 1`:
`∫_{1-y}^1 S_x(t) S_y(1 - t) dt = A(1 - (1-y)^{1-k})/(1 - k)`.
*Proof.* On `[1 - y, 1]`: `t ≥ 1 - y ≥ x`, so `S_x = A t^{-k}`, and `1 - t ≤ y`, so `S_y(1-t) = 1`.

**T7** (`integral_powerTail_mul`). For `x, y > 0`, `x + y ≤ 1`, `k < 1`:
`R⁺ := ∫_0^1 S_x(t) S_y(1 - t) dt = [B(1 - (1-x)^{1-k}) + A(1 - (1-y)^{1-k})]/(1 - k) + A B H`.
*Proof.* Add T4, T5, T6; the integrand is continuous, so the three intervals can be joined.
(`R⁺ = E(V_x + V_y - 1)⁺`.)

## 6. Bounds for each formula (`Scalar/Bounds.lean`)

**B1** (`ordered_formula_nonneg`). If `x + y ≥ 1`: `A + B - k(x + y) - 1 + k ≥ 0`.
*Proof.* `A ≥ x` and `B ≥ y` (exponent at most `1`, base in `[0, 1]`), so the expression is at
least `(1 - k)(x + y - 1)`.

**B2** (`ordered_formula_le_one_sub`). `A + B - k(x + y) - 1 + k ≤ 1 - k`.
*Proof.* O3 for `x` and `y`: `A - kx ≤ 1 - k`, `B - ky ≤ 1 - k`.

From R3, on `x, y > 0`, `x + y ≤ 1`:

    overlap formula = (1-k) R⁻ + A(1 - (1-y)^{1-k}) + B(1 - (1-x)^{1-k}) + (1-k) A B H     (*)

and by T7 the last three terms are `(1 - k) R⁺`.

**B3** (`DxyOverlap_nonneg`). The overlap formula is nonnegative.
*Proof.* Each term of (*) is nonnegative: R5, O6, and `(1-y)^{1-k} ≤ 1`, `(1-x)^{1-k} ≤ 1`.

**B4** (`DxyOverlap_le_one_sub`). The overlap formula is at most `1 - k`.
*Proof.* Group (*) as `(1-k)(R⁻ + ABH) + A(1 - (1-y)^{1-k}) + B(1 - (1-x)^{1-k})`. The first term
is at most `(1-k)(1 - x - y)` by R6. Since `x ≤ 1 - y`, `A ≤ (1-y)^k`, hence
`A(1 - (1-y)^{1-k}) ≤ (1-y)^k - (1-y) ≤ (1 - ky) - (1 - y) = (1-k) y` by O2 and O3 (for `1 - y`).
Likewise the third term is at most `(1-k) x`. The sum is `1 - k`.

**B5** (`upperGain_le`). `(1-k)² R⁺ ≤ (A - kx)(B - ky)`, with `R⁺` written out as in T7.
*Proof.* C2 on `[0, 1]` with `f = S_x` (nonincreasing) and `g(t) = S_y(1 - t)` (nondecreasing):
`R⁺ ≤ ∫ S_x ∫ S_y(1 - ·) = (A - kx)(B - ky)/(1-k)²` by T3 (and `t ↦ 1 - t` for the second
integral). This is `E(V_x + V_y - 1)⁺ ≤ E V_x E V_y`.

**B6** (`one_sub_mul_DxyOverlap_le_psi`). `(1 - k) · overlap formula ≤ psi(A, B)`.
*Proof.* By (*), the left side is `(1-k)² R⁻ + (1-k)² R⁺`. By R5,
`(1-k)² R⁻ ≤ (1 - A)(1 - B)`. By B5, `(1-k)² R⁺ ≤ (A - kx)(B - ky) ≤ AB`, because
`0 ≤ A - kx ≤ A` (`kx ≤ x ≤ A`). And `psi = AB + (1 - A)(1 - B)`.

**B7** (`Dxy_zero_left_bounds`). For `y ∈ [0, 1]`: `0 ≤ D(0, y) ≤ 1 - k` and
`D(0, y) ≤ psi(0, B) = 1 - B`.
*Proof.* `D(0, y) = 1 - k + ky - B` (O5). Nonnegative by O3; at most `1 - k` because
`ky ≤ y ≤ B`; and `1 - B - D(0, y) = k(1 - y) ≥ 0`.

## 7. Derivatives in `y` on the overlap region (`Scalar/Slope.lean`)

Fix `0 < x < 1`. Let `F(y) = psi(A, y^k) - overlap formula(x, y)` and

    σ(y) = 2A - 2 - y^{1-k} + 2(1-x)^{1-k} - 2(1-k) A H(x, y)          (overlapSlope x k y)

**D1** (`psi_sub_DxyOverlap_eq`). `F(y) = k - kx - 2A - ky + 2A(1-y)^{1-k} + y^k (σ(y) + y^{1-k})`.
*Proof.* Algebra.

**D2** (`hasDerivAt_Hint`). For `0 < y < 1`: `∂H/∂y = -(1-y)^{-k} y^{-k}`.
*Proof.* Fundamental theorem of calculus at the upper limit `1 - y ∈ (0, 1)`, where the integrand
is continuous (O7), composed with `y ↦ 1 - y`.

**D3** (`hasDerivAt_overlapSlope_add`, `hasDerivAt_overlapSlope`). For `0 < y < 1`:
`(σ + y^{1-k})' = 2(1-k) A (1-y)^{-k} y^{-k}` and `σ'(y) = (1-k) y^{-k} (2A(1-y)^{-k} - 1)`.
*Proof.* D2, and `(y^{1-k})' = (1-k) y^{-k}`.

**D4** (`hasDerivAt_psi_sub_DxyOverlap`). For `0 < y < 1`: `F'(y) = k y^{k-1} σ(y)`.
*Proof.* Differentiate D1: `-k - 2A(1-k)(1-y)^{-k} + k y^{k-1}(σ + y^{1-k}) + y^k (σ + y^{1-k})'`.
By D3 the last term is `2(1-k) A (1-y)^{-k}` (as `y^k y^{-k} = 1`) and cancels the second;
`k y^{k-1} y^{1-k} = k` cancels the first.

**D5** (`continuousOn_Hint`). For `k < 1`, `y ↦ H(x, y)` is continuous on `[0, 1 - x]`.
*Proof.* `t^{-k}(1-t)^{-k}` is integrable on `[x, 1]`: `(1-t)^{-k}` is integrable because `k < 1`
and `t^{-k}` is continuous on `[x, 1]`. The primitive of an integrable function is continuous.

**D6** (`continuousOn_psi_sub_DxyOverlap`). `F` is continuous on `[0, 1 - x]`.
*Proof.* `y^k` and `(1-y)^{1-k}` are continuous (nonnegative exponents), and D5.

**D7** (`psi_sub_DxyOverlap_zero`). `F(0) = k(1 - x)`. *Proof.* O5: `1 - A - (1 - k + kx - A)`.

**D8** (`psi_sub_DxyOverlap_seam`). `F(1 - x) = 2(1 - A)(1 - (1-x)^k)`.
*Proof.* O4: on the seam the overlap formula is `A + B - 1`, and
`psi - (A + B - 1) = 2(1 - A)(1 - B)`.

## 8. A mass at most one half, overlap region (`Scalar/MassHalf.lean`)

Fix `0 < x < 1` with `A ≤ 1/2`.

**M1** (`overlapSlope_seam_nonpos`). `σ(1 - x) ≤ 0`.
*Proof.* `H(x, 1 - x) = 0`, so `σ(1 - x) = 2A - 2 + (1-x)^{1-k} ≤ 2A - 1 ≤ 0`.

**M2** (`overlapSlope_antitoneOn`). If `0 < s`, `t < 1` and `2A ≤ (1-t)^k`, then `σ` is
nonincreasing on `[s, t]`.
*Proof.* For `u ∈ (s, t)`: `(1-u)^k ≥ (1-t)^k ≥ 2A`, so `2A(1-u)^{-k} ≤ 1` and `σ'(u) ≤ 0` by D3.

**M3** (`overlapSlope_monotoneOn`). If `0 < s`, `t < 1` and `(1-s)^k ≤ 2A`, then `σ` is
nondecreasing on `[s, t]`.
*Proof.* For `u ∈ (s, t)`: `(1-u)^k ≤ (1-s)^k ≤ 2A`, so `σ'(u) ≥ 0`.

**M4** (`overlapSlope_le_max`). For `0 < s ≤ t ≤ 1 - x`: `σ(t) ≤ max(σ(s), σ(1 - x))`.
*Proof.* If `2A ≤ (1-t)^k`, M2 on `[s, t]` gives `σ(t) ≤ σ(s)`. Otherwise M3 on `[t, 1 - x]`
gives `σ(t) ≤ σ(1 - x)`.

**M5** (`overlapSlope_nonneg_or_nonpos`). For `0 < y ≤ 1 - x`: either `σ ≥ 0` on `(0, y]` or
`σ ≤ 0` on `[y, 1 - x]`.
*Proof.* If `σ(y) ≤ 0`: for `t ∈ [y, 1 - x]`, M4 with `s = y` and M1 give `σ(t) ≤ 0`. If
`σ(y) > 0`: for `t ∈ (0, y]`, M4 with `s = t` gives `σ(y) ≤ max(σ(t), σ(1 - x))` and
`σ(1 - x) ≤ 0 < σ(y)`, so `σ(t) ≥ σ(y) > 0`.

**M6** (`psi_sub_DxyOverlap_nonneg_of_slope_nonneg`). If `σ ≥ 0` on `(0, y]`, then `F(y) ≥ 0`.
*Proof.* `F` is continuous on `[0, y]` (D6) and `F' = k u^{k-1} σ(u) ≥ 0` on `(0, y)` (D4), so
`F(y) ≥ F(0) = k(1 - x) ≥ 0` (D7).

**M7** (`psi_sub_DxyOverlap_nonneg_of_slope_nonpos`). If `σ ≤ 0` on `[y, 1 - x]`, then `F(y) ≥ 0`.
*Proof.* `F` is continuous on `[y, 1 - x]` and `F' ≤ 0` on `(y, 1 - x)`, so
`F(y) ≥ F(1 - x) = 2(1 - A)(1 - (1-x)^k) ≥ 0` (D8).

**M8** (`psi_sub_DxyOverlap_nonneg`). For `0 ≤ y ≤ 1 - x`: `F(y) ≥ 0`.
*Proof.* `y = 0` is D7. For `y > 0` combine M5 with M6 and M7.

Remark. The derivative of `F` with respect to the mass `B = y^k` is `σ`, and
`dσ/dB = (1-k) y / (k B²) · (2A(1-y)^{-k} - 1)`; this is the second derivative of the written
proof. The argument above stays on the closed overlap region: at its right end the value of `F` is
given by the ordered formula and is nonnegative, and `σ(1 - x) ≤ 2A - 1`. So neither the
derivative on the ordered region nor the matching of the derivatives across the seam is needed.

## 9. The assembled statements (`Scalar/Boundary.lean`)

Case distinction used throughout: (i) `x + y ≥ 1`; (ii) `x = 0`; (iii) `y = 0`, reduced to (ii)
by S2 and the symmetry of `psi`; (iv) `x, y > 0`, `x + y < 1`.

**F1** (`psi_nonneg`). `psi ≥ 0` on `[0, 1]²`. *Proof.* `psi = AB + (1 - A)(1 - B)`.

**F2** (`Dxy_nonneg`). `D ≥ 0`. *Proof.* (i) B1; (ii) B7; (iv) B3.

**F3** (`Dxy_le_one_sub`). `D ≤ 1 - k`. *Proof.* (i) B2; (ii) B7; (iv) B4.

**F4** (`Dxy_le_psi_of_ordered`). If `x + y ≥ 1`: `D ≤ psi`.
*Proof.* `psi - D = 2(1 - A)(1 - B) + k(x + y - 1)`.

**F5** (`Dxy_le_psi_of_left_mass_le_half`). If `A ≤ 1/2`: `D ≤ psi`.
*Proof.* (i) F4; (ii) B7; if `x > 0` and `x + y < 1` then `x < 1` and M8 applies with
`0 ≤ y ≤ 1 - x`.

**F6** (`Dxy_le_psi_of_mass_le_half`). If `A ≤ 1/2` or `B ≤ 1/2`: `D ≤ psi`.
*Proof.* F5, and F5 with `x` and `y` exchanged (S2).

**F7** (`one_sub_mul_Dxy_le_psi`). `(1 - k) D ≤ psi`.
*Proof.* (i), (ii): `D ≤ psi` by F4, B7, and `0 ≤ D` (F2), so `(1 - k) D ≤ D ≤ psi`. (iv) B6.

**F8** (`Dxy_le_psi_of_half_le`). If `A, B ≥ 1/2` and `k ≥ 1/2`: `D ≤ psi`.
*Proof.* `D ≤ 1 - k ≤ 1/2` (F3) and `psi = 1/2 + 2(A - 1/2)(B - 1/2) ≥ 1/2`.

**F9** (`mul_Dxy_le_psi_of_not_box`). If `c ≤ 31/32` and the point is not in the box
`A, B ≥ 1/2`, `1/32 ≤ k ≤ 1/2`, `x + y < 1`, then `c D ≤ psi`.
*Proof.* `c D ≤ (31/32) D` since `D ≥ 0` (F2). Outside the box: `A < 1/2` or `B < 1/2` (F6); or
`k < 1/32`, then `(31/32) D ≤ (1 - k) D ≤ psi` (F7); or `A, B ≥ 1/2` and `k > 1/2` (F8); or
`x + y ≥ 1` (F4). In the cases with `D ≤ psi`, `(31/32) D ≤ D`.

## 10. Checks made before formalization

All statements of Sections 2 to 9 were evaluated in floating point at random points (including
the edges `x = 0`, `y = 0`, `x = 1`, `y = 1`, the seam `x + y = 1`, and `k` close to `0` and `1`),
with `H` computed by tanh-sinh quadrature: the nine results of the table (4,000 points), the
identities R3, R4, (*), T3, T7, D2, D3, D4, D7, D8 (differences below `2·10⁻⁸`, the derivatives by
central differences), and the inequalities R5, R6, B5 and M5 (no violation).
