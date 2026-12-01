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
| `Formula.lean` | `natI`, `halfI`, `dbl`, `hull`, `capHi`, `ptLo`, `ptHi`, `posB`, `magN`, `midI`, `radN`, `psiI`, `rootI`, `expMul` (F1 to F13) | 13 |
| `JSum.lean` | the loop for `J` and `JK`, `jI`, `jAny`, `hintI`, `hintC` (J1 to J17) | 16 |
| `Leaf.lean` | `Box`, `LeafKind`, `pre`, `dabI`, `dAI`, `dKI`, `gradBox`, `ordI`, `facI`, `zeroI`, `checkFirst`, `checkZero`, `checkOrdered`, `checkLeaf`, `checkUpper`, `checkAnti` | 0 (definitions) |
| `Real.lean` | real inequalities: the bound of order zero, the ordered region, the monotonicity of `Hint` and `HintK`, the mean value inequalities, the centred form (R1 to R12) | 11 |
| `SoundPre.lean` | enclosures of the formulas on a box (S1 to S19) | 16 |
| `Sound.lean` | soundness of the tests (T1 to T10; all but T5 are derived, among them the three headlines) | 1 |

Dependencies: `Formula → JSum → Leaf → SoundPre → Sound` and `Real → SoundPre`. `Formula`,
`JSum` and `Real` use only earlier packages and can be proved independently; `SoundPre` uses
the statements of `Formula`, `JSum`, `Real`; `Sound` uses those of `SoundPre`. No open
statement is expected to need more than about 40 lines; the statements that combine others
(`hintI_sound`, `Dxy_sub_ordered_mem`, `hint_pre_sound`, `hintC_pre_sound`, `ordI_sound`, and
all of `Sound.lean` except `loss_le`) are proved from the open ones.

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
  `hasDerivAt_DAB_left`, `hasDerivAt_DAB_right`, `hasDerivAt_DAB_k`, enclosed on the box. In
  these enclosures `H` and `H_k` come from two point evaluations (`hintC`): both decrease in
  `x` and `y` and increase in `k`, so the lower ends are taken at `(x.hi, y.hi, k.lo)` and the
  upper ends at `(x.lo, y.lo, k.hi)`. The value at the midpoint uses the natural enclosure
  `hintI` on point intervals.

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

**F12 `halfI_lo_pos`**, **F13 `one_le_prec`.** For `1 ≤ P` the lower end of `halfI P` is
positive; an interval with `0 < lo ≤ hi < 2^P` forces `1 ≤ P`. *Proof.* Integer arithmetic.
Derived from F2: `half_le_of_intLe` and `le_half_of_intLe` (the two comparisons with `halfI`
give `1/2 ≤ r` and `r ≤ 1/2`).

## 3. The incomplete beta integral and its derivative in `k` (`JSum.lean`)

One loop carries the state `(c_n, h_n, z^n, S_n, T_n)` with `c_n = binomCoeff k n`,
`h_n = harm k n`, `S_n = Σ_{i<n} c_i z^i / (i+1-k)` and
`T_n = Σ_{i<n} c_i z^i / (i+1-k) * (h_i + 1/(i+1-k) - log z)`. The two sums are separate
accumulators: an evaluation that uses only `J` never forces `h_n` and `T_n` (the kernel
reduces lazily).

**J1 `jInit_inv`.** The initial state satisfies the invariant at `n = 0`. *Proof.* `c_0 = 1`,
`h_0 = 0`, empty sums.

**J2 `inv_succ_sub_sound`**, **J3 `inv_add_nat_sound`.** `1 / ((n + 1) - K)` encloses
`1 / (n + 1 - k)` when `K.hi < 2^P`; `1 / (K + n)` encloses `1 / (k + n)` when `0 < K.lo`.
*Proof.* The divisors have positive lower ends; `divPos_sound`.

**J4 `jStep_inv`.** One step maps the invariant at `n` to the invariant at `n + 1`, when
`0 < K.lo` and `K.hi < 2^P`. *Proof.* J2, J3; `c_{n+1} = c_n (k + n)/(n + 1)`
(`binomCoeff_succ'`), `h_{n+1} = h_n + 1/(k + n)` (`harm_succ`), and the two sums gain their
`n`-th term.

**J5 `jLoop_inv`.** `N` steps from the invariant at `n` give the invariant at `n + N`.
*Proof.* Induction on `N` with J4.

**J6 `widen_sound`.** If `S ∋ σ`, `T ∋ τ` and `σ ≤ q ≤ σ + τ`, then `[S.lo, S.hi + T.hi] ∋ q`.

**J7 `tj_sound`**, **J8 `tk_sound`.** The intervals `tj`, `tk` of `jWith` enclose the
remainders `τ = 2 z^N / (N + 1 - k)` and `τ (1/k + N + 1 + 1/(N + 1 - k) - log z)`.
*Proof.* J2 and the operations.

**J9 `jWith_sound_j`.** For `z ∈ Z`, `0 < Z.lo`, `z ≤ 1/2`, `k ∈ K ⊂ (0, 1)` and every `N`,
the first component of `jWith P N Z K` contains `J z k`. *Proof.* By J5 the loop encloses
`σ = S_N` and `z^N`; `J_lower` and `J_upper` give `σ ≤ J z k / z^(1-k) ≤ σ + τ`; J6 with J7,
and the product with the enclosure of `z^(1-k)` (F11).

**J10 `jWith_sound_jk`.** The same for `JK z k`, with `T_N`, `JK_lower`, `JK_upper`, J8.

**J11 `jI_sound`.** `jI` lowers the upper end of `Z` to `1/2` (sound for `z ≤ 1/2`, F5) and
chooses `N = (P + 8)/m + 1` when `z ≤ 2^(-m)`; J9 and J10 apply.

**J12 `jAny_sound`.** For `z ∈ Z ⊂ (0, 1)`, with `u ∋ 1 - z` and `Jh` enclosing the pair at
`1/2`: if `Z.hi ≤ 1/2` the series; otherwise the hull of the series on `z ≤ 1/2` and of
`2 Jh - (pair at 1 - z)`. *Proof.* Case `z ≤ 1/2`: J11. Case `z ≥ 1/2`:
`J z = 2 J(1/2) - J(1 - z)` (`J_one_sub`, `J_one`), the same for `JK`, and J11 at `1 - z`.

**J13 `jHalf_sound`.** `jI P (halfI P) K` encloses the pair at `1/2`. *Proof.* F2, F12, F13,
J11.

**J14 `hintI_left_sound`**, **J15 `hintI_right_sound`**, **J16 `hintI_mid_sound`.** The three
rules of `hintI`: for `x ≥ 1/2`, `J(1 - x) - J(y)` (`Hint_eq_of_half_le`, both arguments at
most `1/2`); for `y ≥ 1/2` the mirror rule; for `x, y ∈ (0, 1)`,
`2 J(1/2) - J(x) - J(y)` (`Hint_eq_two_mul_J_half_sub`) with J12 for the two arguments, which
may exceed `1/2` in part of the box, and J13. The same rules for `HintK` and `JK`.

**J17 `hintI_sound`** (derived). For `x + y ≤ 1` and positive lower ends of the four intervals,
`hintI` encloses `Hint x y k` and `HintK x y k`: cases on the two tests, J14 to J16.

## 4. Real inequalities (`Real.lean`)

**R1 `one_sub_rpow_mul_rpow_neg_mem`.** For `0 < x`, `0 < y`, `x + y < 1`, `k > 0`:
`1 - x^k (1 - y)^(-k) ∈ [0, 1]`. *Proof.* `x ≤ 1 - y ≤ 1` and `rpow_mul_rpow_neg_mem`.

**R2 `revPair_le_ends`.** For `0 < x`, `0 < y`, `x + y ≤ 1`, `k ≥ 0`:
`R ≤ (1 - x - y)(1 - x^k (1-y)^(-k))(1 - y^k (1-x)^(-k))`, where
`R = revPair x y k = ∫_x^{1-y} (1 - x^k t^(-k))(1 - y^k (1-t)^(-k)) dt`. *Proof.* On
`[x, 1 - y]` both factors are nonnegative, the first nondecreasing and the second
nonincreasing in `t`, so each is at most its value at the far end (as `revPair_le`).

**R3 `Dxy_sub_ordered_mem`** (derived). On the overlap region,
`Dord ≤ Dxy ≤ Dord + 2 (1 - k)(1 - x - y)(1 - x^k (1-y)^(-k))(1 - y^k (1-x)^(-k))`:
`Dxy = Dord + 2 (1 - k) R` (`Dxy_of_lt`, `DxyOverlap_eq_revPair`), `R ≥ 0` (`revPair_nonneg`)
and R2.

**R4 `DAB_eq_ordered_add`.** In the atom masses, on both regions:
`DAB = Dord + 2 (1 - k) ρ` with `ρ = 0` if `x + y ≥ 1`, and `ρ = g f₁ f₂`, `0 ≤ g ≤ 1 - x - y`,
`0 ≤ f₁ ≤ 1 - A (1-y)^(-k)`, `0 ≤ f₂ ≤ 1 - B (1-x)^(-k)` if `x + y < 1`. *Proof.* `Dxy_of_le`;
on the overlap region `g = 1 - x - y`, `f₁ = 1 - A (1-y)^(-k)`, `f₂ = R / (g f₁)` (zero when
`g f₁ = 0`, in which case `R = 0` by R2), and `(A^(1/k))^k = A`.

**R5 `mul_DAB_le_psi_of_ordered`.** For `c ≤ 1`, `A, B ∈ [0, 1]`, `1 ≤ x + y`:
`c * DAB ≤ psi`. *Proof.* `0 ≤ DAB ≤ psi` (`Dxy_nonneg`, `Dxy_le_psi_of_ordered`).

**R6 `lt_one_of_overlap`.** On the overlap region `A < 1` and `B < 1`. *Proof.* `A ≥ 1` gives
`x ≥ 1`, and `y > 0`.

**R7 `Hint_le_Hint`**, **R8 `HintK_le_HintK`.** For `0 < x₁ ≤ x₂`, `0 < y₁ ≤ y₂`,
`x₂ + y₂ ≤ 1`, `k₁ ≤ k₂ < 1`: `Hint x₂ y₂ k₁ ≤ Hint x₁ y₁ k₂` and the same for `HintK`.
*Proof.* The integrands `[t(1-t)]^(-k)` and `-log(t(1-t)) [t(1-t)]^(-k)` are nonnegative on
`(0, 1)` and nondecreasing in `k` (`logBetaIntegrand_mono_k`); first compare the integrals
over `[x₂, 1 - y₂]` at `k₁` and `k₂`, then enlarge the interval (`J_mono_z`, `JK_sub_JK`).

**R9, R10, R11 `abs_gap_sub_le_left`, `_right`, `_k`.** Along a segment parallel to an axis
inside the overlap region, `|gap(z') - gap(z)| ≤ G |z' - z|` when `G` bounds the absolute value
of the partial derivative on the segment. *Proof.* The mean value theorem
(`exists_hasDerivAt_eq_slope`) with `hasDerivAt_DAB_left`, `hasDerivAt_DAB_right`,
`hasDerivAt_DAB_k` (R6 supplies `A, B < 1`); `psi` contributes `2B - 1`, `2A - 1`, `0`.

**R12 `gap_centred_bound`.** On a box in the overlap region,
`gap(m) - (G_A |A - a_m| + G_B |B - b_m| + G_k |k - k_m|) ≤ gap(A, B, k)`. *Proof.* Three
segments from `m` to the point, each inside the box; R9, R10, R11.

## 5. Enclosures on a box and soundness (`SoundPre.lean`, `Sound.lean`)

**S1 `ratI_sound`**, **S2 `posPart_sound`**, **S3 `posPart_zero`**, **S4 `midI_sound`**,
**S5 `boxOk_real`**, **S6 `boxOk_mid`.** The outward interval of a rational interval contains
its points; `[0, max(hi, 0)]` contains `0 ≤ r ≤ hi / 2^P`, and always `0`; the midpoint
`m / 2^P` lies in the interval and within `radN / 2^P` of each of its points; `boxOk` gives
`0 < a ≤ 1`, `0 < b ≤ 1`, `0 < k < 1`, and it holds for the point intervals of the midpoints
when it holds for the box. *Proof.* Integer comparisons and division by `2^P`. Derived:
`pt_sound` (`[m, m] ∋ m / 2^P`), `contains_of_mem_Icc` and `mem_Icc_of_contains`
(`a ∋ r ↔ a.lo / 2^P ≤ r ≤ a.hi / 2^P`).

**S7 `root_sound`**, **S8 `pre_spec`.** The shared quantities `log A`, `log B`, `x`, `y`,
`1 - x`, `1 - y`, their logarithms, `1 - k`, `(1 - x)^(1-k)`, `(1 - y)^(1-k)` are enclosed, and
`preOk` gives positive lower ends, `x.hi + y.hi < 2^P` and `x + y < 1`. *Proof.* `log_sound`,
F10, F11, and `lt_of_ltB`.

**S9 `hintI_pt_sound`.** `hintI` at a point with integer coordinates `(m, n, κ)`, `0 < m`,
`0 < n`, `m + n < 2^P`, `0 < κ < 2^P`, encloses `Hint` and `HintK` at `(m, n, κ) / 2^P`.
*Proof.* J17 with point intervals. **S10 `hintC_sound`.** For `x ∈ X`, `y ∈ Y`, `k ∈ K` with
`0 < X.lo`, `0 < Y.lo`, `X.hi + Y.hi < 2^P`, `0 < K.lo`, `K.hi < 2^P`, `hintC P X Y K`
encloses `Hint x y k` and `HintK x y k`. *Proof.* R7 and R8 between the point and the two
corners, S9 at the corners. Derived: `hint_pre_sound` (J17 with S8, the natural enclosure) and
`hintC_pre_sound` (S10 with S8).

**S11 `dabI_sound`.** `DAB = DABov` on the overlap region (`DAB_eq_of_overlap`) and the
operations. **S12 `dAI_sound`**, **S13 `dKI_sound`.** The formulas of `∂DAB/∂A` and `DABk`.
**S14 `antiI_sound`.** The formula of `antiS`, with `(1 - x)^(-k)` from F11 and `k A²` with a
positive lower end.

**S15 `facI_sound`.** If `W ∋ w > 0` and `0 ≤ f ≤ 1 - a w^(-k)`, then `facI P A K W ∋ f`.
*Proof.* F11 for `w^(-k)`, S2. **S16 `zeroI_sound`.** R4: `ordI` encloses `Dord` (`ordI_sound`,
derived); the second summand contains `0` (S3) and, on the overlap part of the box,
`2 (1 - k) g f₁ f₂` (S2 for `g`, S15 for `f₁`, `f₂`), because there
`1 - y ∈ [x.lo, (1 - y).hi]` and `1 - x ∈ [y.lo, (1 - x).hi]`.

In `Sound.lean` one statement is open: **T5 `loss_le`**, the integer inequality
`⌈Σ mag_i rad_i / 2^P⌉ ≤ F.lo` gives `Σ G_i d_i ≤ f` after division by `2^P`. The others are
proved from the statements above:

* **T1 `checkOrdered_sound`**: R5 with S5, S7. **T2 `checkZero_sound`**: S16 and F9.
* **T3 `gradI_sound`**: S12 twice (with `a` and `b` exchanged) and S13.
  **T4 `centreI_sound`**: S6, S8, `hint_pre_sound`, S11, F9 at the point intervals of the
  midpoint.
* **T6 `gradBox_bounds`**: at every point of the integer box, the absolute values of the three
  partial derivatives of `gap` are at most `magN / 2^P` of the three components of `gradBox`
  (T3 with `hintC_pre_sound`, F7). **T7 `centre_ge_loss`**: T4, T5 and the distances of S4.
* **T8 `checkFirst_sound`**: R12 on the integer box `[A.lo, A.hi] / 2^P × …`, which contains
  the rational box and the midpoint, with T6 and T7.
* **T9 `checkUpper_sound`**: S11 and F9 at a point. **T10 `checkAntiIvl_sound`**: S14, S8 and
  `hintC_pre_sound`. `checkIvl_sound`, `checkLeaf_sound` and `checkAnti_sound` follow by cases
  and S1.

## 6. Adaptations of the plan

1. Kind of order zero: the bound `Dord + 2 (1 - k) g f₁ f₂` in place of the monotone corner
   bound (Section 1).
2. Diagonal leaves are boxes with `b.B = b.A`; there is no separate two-parameter test. The
   conclusion of `checkLeaf_sound` then contains the diagonal statement. A two-parameter test
   that bounds the derivative along the diagonal by interval arithmetic computes the sum of two
   equal intervals where the box test adds two equal magnitudes, so it accepts the same leaves
   (measured in Section 7: the same 2,526 of the 2,957 diagonal leaves with the natural
   enclosure of `H`, `H_k`; all 2,957 with the corner enclosure, for both tests).
3. On a box, `Hint` and `HintK` are enclosed from two corners (`hintC`). The natural interval
   extension of the series is not tight (the three terms of `2 J(1/2) - J(x) - J(y)` are
   enclosed separately in `k`, and in the series of `JK` the factor `-log z` decreases while
   the other factors increase); the corner enclosure is the exact range up to the width of two point
   evaluations, at the price of a second evaluation of the series (R7, R8, S9, S10).
4. `checkLeaf` takes the three kinds as an argument and does not try them in order; the cover
   generator chooses the kind.
5. `Box` holds rational ends; the evaluator converts them once to integer intervals rounded
   outward and proves the inequality on the larger integer box. The midpoint and the radii are
   integers at the scale `2^P`, so no rational arithmetic occurs after the conversion.
6. No kind for the test `psi ≥ c (1 - k)` on a box (which rests on `DAB ≤ 1 - k`): the plan
   does not list it, and on the domain of the covers (`A, B ≥ 1/2`, `1/32 ≤ k ≤ 1/2`) the kinds
   `ordered` and `zero` treat the boxes near `A = B = 1`, where it would apply. It can be added
   as a fourth kind with one more real inequality if a cover needs it.

## 7. Measurements

Machine: 10-core Apple M5, Lean v4.36.0. Kernel time is the user time of `lake env lean` on a
file of `example : checkLeaf … = true := by decide +kernel`, minus the user time of the same
file without examples (1.52 s), divided by the number of examples. The leaves are the 20 real
leaves of the earlier probe (10 first-order outer leaves at `c = 9687/10^4`, 10 diagonal leaves
at `c = 968579669716/10^12`, the latter tested as boxes with `B = A`), each evaluated three
times.

| Run | Evaluations | User time | Per leaf |
|---|---|---|---|
| outer, first order, P = 56 | 30 | 3.66 s | 0.071 s |
| outer, first order, P = 64 | 30 | 3.96 s | 0.081 s |
| diagonal as boxes, first order, P = 56 | 30 | 3.57 s | 0.068 s |
| diagonal as boxes, first order, P = 64 | 30 | 3.93 s | 0.080 s |

The peak resident memory of these runs exceeds that of the file without examples by less than
0.1 GB. The earlier probe needed 2.3 to 3.7 s per leaf at `P = 64`. The difference comes from
the number of terms chosen from the size of `z` (8 terms for `z ≤ 2^-10`, 73 at `z = 1/2`),
from the single loop for `J` and `JK`, from the lazy second accumulator at the midpoint, and
from the kernel primitives of the interval library. With the natural enclosure of `H`, `H_k`
in place of the corner enclosure the time per leaf is 0.051 to 0.057 s.

Which leaves pass (interpreter, same function):

| P | outer (10) | diagonal as boxes (10) | all diagonal leaves of the earlier cover (2,957) |
|---|---|---|---|
| 40 | 10 | 3 | not run |
| 48 | 10 | 10 | 2,907 |
| 56 | 10 | 10 | 2,957 |
| 64 | 10 | 10 | 2,957 |

So the existing diagonal cover is certified by this evaluator at 56 and at 64 bits, as boxes
with `B = A`, and the 20 sample leaves pass at 48 bits and above. The survey of the 2,957
leaves takes about 30 s in the interpreter at `P = 64`. For comparison, with the natural
enclosure of `H`, `H_k` on the box: 9 of the 10 outer leaves, and 2,526 of the 2,957 diagonal
leaves at `P = 56` and at `P = 64`, for the box test and for a two-parameter diagonal test
alike. Not measured: the outer cover as a whole, and the kernel time and memory of chunks of
several leaves in one declaration.

Other evaluations by the kernel (in `Sound.lean`): the test at the point
`A = B = 1903315921165105 / 2^51`, `k = 5588413287807867 / 2^56` succeeds for
`c = 968579669717/10^12` and fails for `c = 968579669716/10^12` at `P = 64`; the convexity test
at `c = 7/8` succeeds on `[107/128, 215/256]² × [5/64, 21/256]` and fails near
`(0.7, 0.7, 0.3)`; a box of order zero across the surface `x + y = 1`
(`[125/128, 63/64]² × [1/32, 33/1024]`) and an ordered box succeed at `P = 48`.
