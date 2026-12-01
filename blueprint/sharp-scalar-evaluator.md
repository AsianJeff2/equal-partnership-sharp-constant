# An evaluator of the scalar inequality on boxes

Target (`Auctions/Partnership/Scalar/Eval/`): a Boolean function `checkLeaf P c kind b` on boxes
`b` of `(A, B, k)`, computed with the fixed-point intervals of `Auctions/Analysis/FixedPoint`
at the scale `2 ^ P` and evaluated by the kernel (`decide +kernel`), with the theorem

    checkLeaf P c kind b = true  →  ∀ (A, B, k) ∈ b,  c * DAB A B k ≤ psi A B

(`Scalar.checkLeaf_sound`), and two companions: `checkUpper_sound` (`psi a b ≤ c * DAB a b k` at
a rational point) and `checkAnti_sound` (`4 ≤ c (1 - k) antiS A B k` and `x + y < 1` on a box).

Notation. `x = A^(1/k)`, `y = B^(1/k)`; overlap region `x + y < 1`, ordered region `x + y ≥ 1`;
`H = Hint x y k`, `H_k = HintK x y k`; `gap c A B k = psi A B - c * DAB A B k`. An interval
`a = [lo, hi]` (integers) contains the real `r` when `lo ≤ r * 2^P ≤ hi`. Every enclosure
statement is pointwise: if the argument intervals contain the real arguments, the result
interval contains the real value. No statement depends on the precision or on the number of
terms of a series; these only decide whether a test succeeds.

## 0. Files

| file | content | open statements |
|---|---|---|
| `Formula.lean` | `natI`, `halfI`, `dbl`, `hull`, `capHi`, `posB`, `magN`, `midI`, `radN`, `psiI`, `rootI`, `expMul` (F1 to F11) | 11 |
| `JSum.lean` | the loop for `J` and `JK`, `jI`, `jAny`, `hintI` (J1 to J8) | 8 |
| `Leaf.lean` | `Box`, `LeafKind`, `pre`, `dabI`, `dAI`, `dKI`, `zeroI`, `checkFirst`, `checkZero`, `checkOrdered`, `checkLeaf`, `checkUpper`, `checkAnti` | 0 (definitions) |
| `Real.lean` | real inequalities: the bound of order zero, the ordered region, the mean value inequalities, the centred form (R1 to R9) | 9 |
| `SoundPre.lean` | enclosures of the formulas on a box (S1 to S12) | 12 |
| `Sound.lean` | soundness of the tests (T1 to T8; the three headlines are derived) | 8 |

Dependencies: `Formula → JSum → Leaf → SoundPre → Sound` and `Real → SoundPre`. `Formula`,
`JSum` and `Real` use only earlier packages and can be proved independently; `SoundPre` uses
the statements of `Formula`, `JSum`, `Real`; `Sound` uses those of `SoundPre`.

## 1. The three kinds of test, and why

* **ordered**: `x.lo + y.lo ≥ 1` on the box and `c ≤ 1`. Then `c D ≤ D ≤ psi` by
  `Dxy_le_psi_of_ordered` and `Dxy_nonneg`. Two logarithms and two exponentials.
* **zero**: an enclosure `zeroI` of the denominator that is valid on both regions, hence on
  boxes that meet the surface `x + y = 1`, where the derivative formulas are not available.
  With `Dord = A + B - k (x + y) - 1 + k` (the ordered formula),

      Dord ≤ D ≤ Dord + 2 (1 - k) g f₁ f₂,   g = (1 - x - y)⁺,
      f₁ = (1 - A (1 - y)^(-k))⁺,  f₂ = (1 - B (1 - x)^(-k))⁺.

  The excess is of third order in the distance `g` to the surface (`f₁ ≈ k g / x`), so boxes
  across the surface need not be thin. The test is `c * zeroI ≤ psiI`.
* **first**: on a box inside the overlap region, with midpoint `m` and radii `h`,
  `gap(z) ≥ gap(m) - Σ_i sup_box |∂_i gap| h_i`; the derivatives are the closed forms of
  `hasDerivAt_DAB_left`, `hasDerivAt_DAB_right`, `hasDerivAt_DAB_k`, enclosed on the box.

The second kind differs from the plan, which lists the monotone corner bound (`D / (1 - k)`
nondecreasing in `A`, `B`, `k` for `A, B ≥ 1/2`): that monotonicity is not in the library, and
its proof (a coupling argument) is a package of its own. The bound above needs one integral
estimate (R2). Section 6 lists this and the other adaptations.

## 2. Elementary interval formulas (`Formula.lean`)

**F1 `natI_sound`.** `[n 2^P, n 2^P]` contains `n`. *Proof.* `n <<< P = n 2^P`.

**F2 `halfI_sound`.** `ofDiv P 1 2` contains `1/2`. *Proof.* `ofDiv_sound`.

**F3 `dbl_sound`**, **F4 `hull_sound`**, **F5 `capHi_sound`**, **F6 `posB_iff`.** `a + a`
contains `2 r`; the hull contains what either interval contains; lowering the upper end to `m`
keeps `r` when `r 2^P ≤ m`; `posB a ↔ 0 < a.lo`. *Proof.* `add_sound`; cases on the integer
comparisons (`intLe_iff`).

**F7 `abs_mul_le_magN`.** `|r| 2^P ≤ max(|lo|, |hi|)`. *Proof.* `abs_le` from the containment.

**F8 `midZ_mem`.** For `lo ≤ hi`: `lo ≤ m ≤ hi` with `m = ⌊(lo + hi) / 2⌋`, and `m - lo`,
`hi - m` are at most `radN a`. *Proof.* Integer arithmetic on the shift by one.

**F9 `psiI_sound`.** `1/2 + 2 (A - 1/2)(B - 1/2)` encloses `psi`. *Proof.* The identity
`psi A B = 1/2 + 2 (A - 1/2)(B - 1/2)` (`ring`) and the operations. Each variable occurs once,
so the enclosure is the exact range up to rounding.

**F10 `rootI_sound`**, **F11 `expMul_sound`.** `exp(l / K)` encloses `r^(1/k)` when `l`
encloses `log r`, `0 < r`, `0 < K.lo`; `exp(e * l)` encloses `r^s`. *Proof.*
`r^s = exp(log r * s)` for `r > 0`, `divPos_sound` / `mul_sound`, `expWith_sound`.

## 3. The incomplete beta integral and its derivative in `k` (`JSum.lean`)

One loop carries the state `(c_n, h_n, z^n, S_n, T_n)` with `c_n = binomCoeff k n`,
`h_n = harm k n`, `S_n = Σ_{i<n} c_i z^i / (i+1-k)` and
`T_n = Σ_{i<n} c_i z^i / (i+1-k) * (h_i + 1/(i+1-k) - log z)`. The two sums are separate
accumulators: an evaluation that uses only `J` never forces `h_n` and `T_n` (the kernel
reduces lazily).

**J1 `jInit_inv`.** The initial state satisfies the invariant at `n = 0`. *Proof.* `c_0 = 1`,
`h_0 = 0`, empty sums.

**J2 `jStep_inv`.** One step maps the invariant at `n` to the invariant at `n + 1`, when
`0 < K.lo` and `K.hi < 2^P`. *Proof.* `n + 1 - k > 0` and `k + n > 0` have enclosures with
positive lower ends, so the quotients are sound; `c_{n+1} = c_n (k + n)/(n + 1)`
(`binomCoeff_succ'`), `h_{n+1} = h_n + 1/(k + n)` (`harm_succ`), and the two sums gain their
`n`-th term.

**J3 `jLoop_inv`.** `N` steps from the invariant at `n` give the invariant at `n + N`.
*Proof.* Induction on `N` with J2.

**J4 `jWith_sound_j`.** For `z ∈ Z`, `0 < Z.lo`, `z ≤ 1/2`, `k ∈ K ⊂ (0, 1)` and every `N`,
the first component of `jWith P N Z K` contains `J z k`. *Proof.* By J3 the loop encloses
`σ = S_N` and `z^N`; with `τ = 2 z^N / (N + 1 - k) ≥ 0`, `J_lower` and `J_upper` give
`σ ≤ J z k / z^(1-k) ≤ σ + τ`; the interval `[S.lo, S.hi + τ.hi]` contains the quotient, and
the product with the enclosure of `z^(1-k)` (F11) contains `J z k`.

**J5 `jWith_sound_jk`.** The same for `JK z k`, with `T_N`, `JK_lower`, `JK_upper` and the
remainder `τ (1/k + N + 1 + 1/(N + 1 - k) - log z) ≥ 0`.

**J6 `jI_sound`.** `jI` lowers the upper end of `Z` to `1/2` (sound for `z ≤ 1/2`, F5) and
chooses `N = (P + 8)/m + 1` when `z ≤ 2^(-m)`; J4 and J5 apply.

**J7 `jAny_sound`.** For `z ∈ Z ⊂ (0, 1)`, with `u ∋ 1 - z` and `Jh` enclosing the pair at
`1/2`: if `Z.hi ≤ 1/2` the series; otherwise the hull of the series on `z ≤ 1/2` and of
`2 Jh - (pair at 1 - z)`. *Proof.* Case `z ≤ 1/2`: J6. Case `z ≥ 1/2`:
`J z = 2 J(1/2) - J(1 - z)` (`J_one_sub`, `J_one`), the same for `JK`, and J6 at `1 - z`.

**J8 `hintI_sound`.** For `x + y ≤ 1` and positive lower ends of the four intervals,
`hintI` encloses `Hint x y k` and `HintK x y k`. *Proof.* If `X.lo ≥ 1/2`: `Hint_eq_of_half_le`
(`J(1 - x) - J(y)`, both arguments at most `1/2`). If `Y.lo ≥ 1/2`: the mirror rule. Otherwise
`2 J(1/2) - J(x) - J(y)` (`Hint_eq_two_mul_J_half_sub`, valid on `[0, 1]²`) with J7 for the two
arguments, which may exceed `1/2` in part of the box.

## 4. Real inequalities (`Real.lean`)

**R1 `one_sub_rpow_mul_rpow_neg_mem`.** For `0 < x`, `0 < y`, `x + y < 1`, `k > 0`:
`1 - x^k (1 - y)^(-k) ∈ [0, 1]`. *Proof.* `x ≤ 1 - y ≤ 1` and `rpow_mul_rpow_neg_mem`.

**R2 `Dxy_sub_ordered_mem`.** On the overlap region,
`Dord ≤ Dxy ≤ Dord + 2 (1 - k)(1 - x - y)(1 - x^k (1-y)^(-k))(1 - y^k (1-x)^(-k))`.
*Proof.* `Dxy = Dord + 2 (1 - k) R` with `R = ∫_x^{1-y} (1 - x^k t^(-k))(1 - y^k (1-t)^(-k)) dt`
(`Dxy_eq_means_of_lt`, `integral_revPair`). On `[x, 1 - y]` both factors are nonnegative and
nonincreasing resp. nondecreasing in `t`, so each is at most its value at the far end; the
integral is between `0` and the product of the two maxima times the length.

**R3 `DAB_eq_ordered_add`.** In the atom masses, on both regions:
`DAB = Dord + 2 (1 - k) ρ` with `ρ = 0` if `x + y ≥ 1`, and `ρ = g f₁ f₂`, `0 ≤ g ≤ 1 - x - y`,
`0 ≤ f₁ ≤ 1 - A (1-y)^(-k)`, `0 ≤ f₂ ≤ 1 - B (1-x)^(-k)` if `x + y < 1`. *Proof.* `Dxy_of_le`,
R2 and `(A^(1/k))^k = A`.

**R4 `mul_DAB_le_psi_of_ordered`.** For `c ≤ 1`, `A, B ∈ [0, 1]`, `1 ≤ x + y`:
`c * DAB ≤ psi`. *Proof.* `0 ≤ DAB ≤ psi` (`Dxy_nonneg`, `Dxy_le_psi_of_ordered`).

**R5 `lt_one_of_overlap`.** On the overlap region `A < 1` and `B < 1`. *Proof.* `A ≥ 1` gives
`x ≥ 1`, and `y > 0`.

**R6, R7, R8 `abs_gap_sub_le_left`, `_right`, `_k`.** Along a segment parallel to an axis
inside the overlap region, `|gap(z') - gap(z)| ≤ G |z' - z|` when `G` bounds the absolute value
of the partial derivative on the segment. *Proof.* The mean value theorem
(`exists_hasDerivAt_eq_slope`) with `hasDerivAt_DAB_left`, `hasDerivAt_DAB_right`,
`hasDerivAt_DAB_k` (R5 supplies `A, B < 1`); `psi` contributes `2B - 1`, `2A - 1`, `0`.

**R9 `gap_centred_bound`.** On a box in the overlap region,
`gap(m) - (G_A |A - a_m| + G_B |B - b_m| + G_k |k - k_m|) ≤ gap(A, B, k)`. *Proof.* Three
segments from `m` to the point, each inside the box; R6, R7, R8.

## 5. Enclosures on a box and soundness (`SoundPre.lean`, `Sound.lean`)

**S1 `ratI_sound`**, **S2 `posPart_sound`**, **S3 `midI_sound`**, **S4 `boxOk_real`.** The
outward interval of a rational interval contains its points; `[0, max(hi, 0)]` contains
`0 ≤ r ≤ hi / 2^P`; the midpoint `m / 2^P` lies in the interval and within `radN / 2^P` of each
of its points; `boxOk` gives `0 < a ≤ 1`, `0 < b ≤ 1`, `0 < k < 1`. *Proof.* Integer
comparisons and division by `2^P`.

**S5 `root_sound`**, **S6 `pre_spec`.** The shared quantities `log A`, `log B`, `x`, `y`,
`1 - x`, `1 - y`, their logarithms, `1 - k`, `(1 - x)^(1-k)`, `(1 - y)^(1-k)` are enclosed, and
`preOk` gives positive lower ends and `x + y < 1`. *Proof.* `log_sound`, F10, F11, and
`lt_of_ltB`.

**S7 `hint_pre_sound`.** J8 with S6. **S8 `dabI_sound`.** `DAB = DABov` on the overlap region
(`DAB_eq_of_overlap`) and the operations. **S9 `dAI_sound`**, **S10 `dKI_sound`.** The formulas
of `∂DAB/∂A` and `DABk`. **S11 `antiI_sound`.** The formula of `antiS`, with `(1 - x)^(-k)`
from F11 and `k A²` with a positive lower end. **S12 `zeroI_sound`.** R3: the first summand
encloses `Dord`; the second contains `0` and, on the overlap part of the box, `2 (1 - k) g f₁ f₂`,
because there `1 - y ∈ [x.lo, (1 - y).hi]` and `1 - x ∈ [y.lo, (1 - x).hi]`.

**T1 `checkOrdered_sound`.** R4. **T2 `checkZero_sound`.** S12 and F9.
**T3 `gradI_sound`.** S9 (twice, with `Hint_comm`), S10. **T4 `centreI_sound`.** S6, S7, S8 at
the point intervals of the midpoint. **T5 `loss_le`.** The integer inequality
`⌈Σ mag_i rad_i / 2^P⌉ ≤ F.lo` gives `Σ G_i d_i ≤ f` after division by `2^P`.
**T6 `checkFirst_sound`.** R9 on the integer box `[A.lo, A.hi] / 2^P × …`, which contains the
rational box and the midpoint: T3 and F7 bound the derivatives, S3 the distances, T4 and T5
give `gap ≥ 0`. **T7 `checkUpper_sound`.** S8 and F9 at a point. **T8 `checkAntiIvl_sound`.**
S11 and S6. `checkIvl_sound`, `checkLeaf_sound` and `checkAnti_sound` follow by cases and S1.

## 6. Adaptations of the plan

1. Kind of order zero: the bound `Dord + 2 (1 - k) g f₁ f₂` in place of the monotone corner
   bound (Section 1).
2. Diagonal leaves are boxes with `b.B = b.A`; there is no separate two-parameter test. The
   conclusion of `checkLeaf_sound` then contains the diagonal statement.
3. The enclosure of `HintK` on a box is the natural interval extension of the series, which is
   not tight in `z` (the factor `-log z` decreases while the other factors increase). An
   evaluation at the two corners would be tighter and needs the monotonicity of `JK` in `z`
   and `k` (`JK_sub_JK` with `logBetaIntegrand_nonneg`, `logBetaIntegrand_mono_k`); not done.
4. `checkLeaf` takes the three kinds as an argument and does not try them in order; the cover
   generator chooses the kind.
5. `Box` holds rational ends; the evaluator converts them once to integer intervals rounded
   outward and proves the inequality on the larger integer box. The midpoint and the radii are
   integers at the scale `2^P`, so no rational arithmetic occurs after the conversion.

## 7. Measurements

Machine: 10-core Apple M5, Lean v4.36.0. Kernel time is the user time of `lake env lean` on a
file of `example : checkLeaf … = true := by decide +kernel`, minus the user time of the same
file without examples (1.56 s), divided by the number of examples. The leaves are the 20 real
leaves of the earlier probe (10 first-order outer leaves at `c = 9687/10^4`, 10 diagonal leaves
at `c = 968579669716/10^12`, the latter tested as boxes with `B = A`).

| Run | Evaluations | User time | Per leaf |
|---|---|---|---|
| outer, first order, P = 56 | 27 (9 leaves, 3 times) | 2.93 s | 0.051 s |
| outer, first order, P = 64 | 27 | 3.09 s | 0.057 s |
| diagonal as boxes, first order, P = 56 | 24 (8 leaves, 3 times) | 2.81 s | 0.052 s |
| diagonal as boxes, first order, P = 64 | 24 | 2.90 s | 0.056 s |

The earlier probe needed 2.3 to 3.7 s per leaf at `P = 64`. The difference comes from the
number of terms chosen from the size of `z` (8 terms for `z ≤ 2^-10`, 73 at `z = 1/2`), from
the single loop for `J` and `JK`, from the lazy second accumulator at the midpoint, and from the
kernel primitives of the interval library.

Which leaves pass (interpreter, same function):

| P | outer (10) | diagonal as boxes (10) |
|---|---|---|
| 40 | 9 | 2 |
| 48 | 9 | 7 |
| 56 | 9 | 8 |
| 64 | 9 | 8 |

The failing outer leaf (`A ∈ [55/64, 111/128]`, `B ∈ [99/128, 401/512]`,
`k ∈ [169/2048, 353/4096]`) and the two failing diagonal leaves fail at every precision: the
bound of this evaluator is slightly weaker than the bound that produced those leaves (items 2
and 3 of Section 6), so a cover for this evaluator has to be generated with it and will split
such boxes once more. Not measured: the survey of all 2,957 diagonal leaves of the earlier
cover (it is superseded by a cover generated for this evaluator), and the peak memory per
declaration.

Other evaluations by the kernel (in `Sound.lean`): the test at the point
`A = B = 1903315921165105 / 2^51`, `k = 5588413287807867 / 2^56` succeeds for
`c = 968579669717/10^12` and fails for `c = 968579669716/10^12` at `P = 64`; the convexity test
at `c = 7/8` succeeds on `[107/128, 215/256]² × [5/64, 21/256]` and fails near
`(0.7, 0.7, 0.3)`; a box of order zero across the surface `x + y = 1`
(`[125/128, 63/64]² × [1/32, 33/1024]`) and an ordered box succeed at `P = 48`.
