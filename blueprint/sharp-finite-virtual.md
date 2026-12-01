# Finite instances at equal shares: virtual values, the Lagrangian identity, the inverse kernel and its thresholds

Targets (namespace `Auctions.FinPartnership`, one side with `N` types; instance statements in
`Auctions.FinPartnership.Instance`):

* `sum_mul_virtualValue`, `sum_mul_virtualValue_eq_sum`, `Instance.lagrangian_eq`
  (`Auctions/Partnership/Finite/Virtual.lean`);
* `exists_kernel` (`Auctions/Partnership/Finite/Kernel.lean`);
* `threshold_of_gap_eq_zero`, `threshold_of_gap_pos`, `threshold_of_gap_neg`,
  `gap_le_one_sub_cum`, `gap_le_gap_add`, `neg_gap_le_cum`
  (`Auctions/Partnership/Finite/Threshold.lean`).

Notation. One side has values `v_0, …, v_{N-1}`, probabilities `w_i`, anchor weights `M_i`
(nonnegative, sum one) and a multiplier `k`. `F_i = w_0 + … + w_i` and `cum M` are the cumulative
sums, `D_i = cum M_i - F_i` is the gap (`gap w M`), `D⁺ = max D 0`, `D⁻ = max (-D) 0`. A sequence
on `Fin N` is extended by zero to the natural numbers (`ext`). The definitions `ext`, `cum`,
`gap`, `anchors`, `sideRent`, `virtualValue` and the instance are those of
`Auctions/Partnership/Finite/Model.lean`. The virtual value `α = virtualValue k v w M` is

    w_i α_i = (w_i + c_i + d_i) v_i - c_i v_{i+1} - d_i v_{i-1},                        (17)
    c_i = k D_i⁺ (absent for the last type),   d_i = k D_{i-1}⁻ (absent for the first type).

The edge between the types `h` and `h + 1` enters (17) in one direction only: at the type `h` if
`D_h > 0`, at the type `h + 1` if `D_h < 0`, and not at all if `D_h = 0`. "The type `i` does not
depend on its lower neighbour" means `d_i = 0`; "does not depend on its upper neighbour" means
`c_i = 0`.

## 0. Files

Status: every statement of the seven files below is proved; no leaf remains open.

| file | content | depends on |
|---|---|---|
| `Finite/Cum.lean` | `ext`, sums over a range, `cum`, `gap`, summation by parts, products over intervals (C1-C7) | `Model` |
| `Finite/Virtual.lean` | (17), its weights and the criteria for virtual values, the rent identity, identity (19), the Lagrangian identity (V1-V6) | `Cum` |
| `Finite/VirtualMap.lean` | linearity, constants, minimum principle, injectivity (M1-M5) | `Virtual` |
| `Finite/Kernel.lean` | monotone vectors, bijectivity, the kernel (K0-K7) | `VirtualMap` |
| `Finite/ThresholdPos.lean` | the threshold vector at a positive crossing (P1-P7) | `VirtualMap` |
| `Finite/ThresholdNeg.lean` | the threshold vector at a negative crossing (N1-N7) | `VirtualMap` |
| `Finite/Threshold.lean` | bounds (25), the three threshold statements (T1-T5) | `ThresholdPos`, `ThresholdNeg` |

`Kernel`, `ThresholdPos` and `ThresholdNeg` are independent of each other; `Virtual` and
`VirtualMap` can be proved at the same time (the second uses only statements of the first).

## C. Bookkeeping (`Cum.lean`)

**C1 (`ext_of_lt`, `ext_of_le`, `ext_val`, `ext_restrict`, `ext_add`, `ext_smul`, `ext_sub`).**
Values and linearity of the extension by zero. *Proof.* Unfold the definition.

**C2 (`sum_eq_sum_range_ext`, `sum_ite_succ_lt`, `sum_ite_pos`).** A sum over `Fin N` is the sum
of the extension over `range N`; the terms guarded by `i + 1 < N` are those with index in
`range (N - 1)`; the terms guarded by `0 < i` are the terms `h + 1`, `h ∈ range (N - 1)`.
*Proof.* `Fin.sum_univ_eq_sum_range`, then split off the last (first) term of the range, which is
zero.

**C3 (`cum_eq_sum_range`, `cum_succ`, `cum_zero`, `cum_last`, `cum_nonneg`, `cum_mono`,
`cum_le_sum`).** `cum w i` is the sum of the first `i + 1` terms; it increases by `w j` from `i`
to `j = i + 1`, equals `w i` at the first type and the total at the last type; for nonnegative
weights it is nonnegative, nondecreasing and at most the total. *Proof.* Rewrite the filtered sum
as a range sum; the rest are properties of range sums and of sums over subsets.

**C4 (`gap_succ`, `gap_zero`, `gap_last`).** `D_j = D_i + (M_j - w_j)` for `j = i + 1`;
`D_0 = M_0 - w_0`; the last gap is zero when `M` and `w` have the same total. *Proof.* C3.

**C5 (`ext_gap_zero`, `ext_gap_succ`, `sum_range_gap_mul_sub`, `sum_gap_mul_sub`).** For
`n < N`, `Σ_{h < n} D_h (v_{h+1} - v_h) = D_n v_n - Σ_{h ≤ n} (M_h - w_h) v_h`
(`sum_range_gap_mul_sub`). If `M` and `w` have the same total,
`Σ_{h < N-1} D_h (v_{h+1} - v_h) = Σ_i (w_i - M_i) v_i` (`sum_gap_mul_sub`). *Proof.* The first
identity by induction on `n`; the base and the step are C4 on natural indices (`ext_gap_zero`,
`ext_gap_succ`). The second is the first at `n = N - 1`, where the first term vanishes by C4.

**C6 (`monotone_of_forall_succ_le`).** A sequence on `Fin N` with `f i ≤ f j` whenever
`j = i + 1` is nondecreasing. *Proof.* Induction on the difference of the indices.

**C7 (`ext_succ_of_eq`, `ext_pred_of_eq`, `prod_Icc_fin`, `prod_Ioc_fin`).** For `j = i + 1` in
`Fin N`, `ext f (i + 1) = f j` and `ext f (j - 1) = f i`. A product over `Icc i j` or `Ioc i j`
in `Fin N` of a function of the value of the index is the product over the interval of natural
numbers. *Proof.* `ext_val`; the image of an interval of `Fin N` under the value map is the
interval of the values (`Fin.map_valEmbedding_Icc`, `Fin.map_valEmbedding_Ioc`).

## V. Virtual values and the Lagrangian (`Virtual.lean`)

**V1 (`mul_virtualValue`, `upWeight`, `downWeight`, `mul_virtualValue_eq`).** For `w_i ≠ 0`,
`mul_virtualValue` is the definition multiplied by `w_i` (the bracket form), and
`mul_virtualValue_eq` is (17) with the named weights `c = upWeight k w M`, `d = downWeight k w M`,
which are nonnegative for `k ≥ 0` (`upWeight_nonneg`, `downWeight_nonneg`). Their values:
`c_i = 0` at the last type or if `D_i ≤ 0`, `c_i = k D_i` if `D_i ≥ 0` and `i` is not the last
type; `d_i = 0` at the first type or if `D_{i-1} ≥ 0`, `d_i = -k D_{i-1}` if `D_{i-1} ≤ 0`
(`upWeight_of_*`, `downWeight_of_*`). Rearrangements of (17): `mul_self_sub_virtualValue`
(`w_i (v_i - α_i) = c_i (v_{i+1} - v_i) - d_i (v_i - v_{i-1})`) and `weights_mul_self`
(`(w_i + c_i + d_i) v_i = w_i α_i + c_i v_{i+1} + d_i v_{i-1}`). *Proof.* Multiply the
definition by `w_i` and split the two guards.

**V1' (criteria: `virtualValue_eq_of_three_term`, `virtualValue_eq_self_of_eq_zero`,
`virtualValue_restrict_eq`, `virtualValue_restrict_eq_self`,
`virtualValue_restrict_eq_zero_of_up`, `virtualValue_restrict_eq_zero_of_down`).** Converse of
(17), used to check that a given vector has given virtual values. (a) If
`(w_i + c_i + d_i) v_i = w_i t + c_i v_{i+1} + d_i v_{i-1}` and `w_i ≠ 0` then `α_i = t`.
(b) If `c_i (v_{i+1} - v_i) = 0` and `d_i (v_i - v_{i-1}) = 0` then `α_i = v_i` (no condition on
`w_i`). (c) For the restriction to `Fin N` of a sequence `g` on the natural numbers, (a) and (b)
hold with `g (i + 1)`, `g (i - 1)` in place of the extensions (`upWeight_mul_ext`,
`downWeight_mul_ext`: the weight of a missing neighbour is zero). (d) If `w_i > 0`, `k ≥ 0`,
`d_i g_{i-1} = 0` and `g_i = c_i / (w_i + c_i + d_i) · g_{i+1}` then `α_i = 0`; the same with
the roles of the two neighbours exchanged. *Proof.* (a) cancels `w_i` in V1; (b) rewrites the
bracket of the definition as `(c_i (v_{i+1} - v_i) - d_i (v_i - v_{i-1})) / w_i`; (d) is (a)
after cancelling the denominator, which is positive (`weights_pos`).

**V2 (`sum_mul_virtualValue`).** For `w_i ≠ 0` and every `X`,
`Σ_i w_i α_i X_i = Σ_i w_i v_i X_i - k · sideRent v w M X`. *Proof.* By V1 the left side is
`Σ w v X - k Σ_i [i+1<N] D_i⁺ (v_{i+1} - v_i) X_i + k Σ_i [0<i] D_{i-1}⁻ (v_i - v_{i-1}) X_i`.
By C2 the first guarded sum is `Σ_{h<N-1} D_h⁺ (v_{h+1} - v_h) X_h` and the second is
`Σ_{h<N-1} D_h⁻ (v_{h+1} - v_h) X_{h+1}`; their difference is the rent.

**V3 (`sideRent_one`).** `sideRent v w M 1 = Σ_{h<N-1} D_h (v_{h+1} - v_h)`. *Proof.*
`D⁺ - D⁻ = D`.

**V4 (`sum_mul_virtualValue_eq_sum`, identity (19)).** If `M` and `w` have the same total,
`Σ_i w_i α_i = Σ_i ((1 - k) w_i + k M_i) v_i`. *Proof.* V2 with `X = 1`, V3 and C5.

**V5 (`Instance.sum_mul_sub_eq`, `Instance.gains_eq_sum_slope`).** For `f` on partner 0's types
and `g` on partner 1's types,
`Σ_i Σ_j p_i q_j (y_ij - 1/2)(f_i - g_j) = Σ_i p_i f_i X⁰_i + Σ_j q_j g_j X¹_j`, where
`X⁰ = slope₀ y`, `X¹ = slope₁ y`. In particular the gains are this expression with `f = a`,
`g = b`. *Proof.* Expand and use `Σ q = 1` for the first part, `Σ p = 1` for the second.

**V6 (`Instance.lagrangian_eq`, headline).** For `κ ≥ 0`, all `M₀`, `M₁` and every rule `y`,
`L(κ, M₀, M₁; y) = (1 + κ) Σ_i Σ_j p_i q_j (y_ij - 1/2)(α_i - β_j)` with
`α = virtualValue (κ/(1+κ)) a p M₀`, `β = virtualValue (κ/(1+κ)) b q M₁`. *Proof.* With
`k = κ/(1+κ)`: by V5 the right side is `(1 + κ)(Σ p α X⁰ + Σ q β X¹)`; by V2 on each side this is
`(1 + κ)(Σ p a X⁰ + Σ q b X¹) - κ (rent₀ + rent₁)`; by V5 the first bracket is the gains, and
`L = (1 + κ) gains - κ (rent₀ + rent₁)` by definition.

## M. The virtual map (`VirtualMap.lean`)

**M1 (`virtualValue_add`, `virtualValue_smul`, `virtualMap`, `virtualValue_neg`,
`virtualValue_sub`).** `v ↦ α` is linear. *Proof.* The definition is linear in `v` term by term
(`ext` is linear).

**M2 (`virtualValue_const`, `virtualValue_one_sub`).** Constants are fixed; the virtual values of
`1 - v` are `1 - α`. *Proof.* All differences of a constant vector vanish; then M1.

**M3 (`virtualValue_le_of_forall_le`, minimum principle).** Let `k ≥ 0`, `w > 0`. If
`v_i ≤ v_l` for all `l`, then `α_i ≤ v_i`. *Proof.*
`v_i - α_i = (c_i (v_{i+1} - v_i) + d_i (v_{i-1} - v_i)) / w_i ≥ 0`.

**M4 (`nonneg_of_virtualValue_nonneg`).** If `α ≥ 0` then `v ≥ 0`. *Proof.* At a type `l` where
`v` is smallest, `v_l ≥ α_l ≥ 0` by M3.

**M5 (`virtualValue_injective`).** The virtual map is injective. *Proof.* If `v`, `v'` have the
same virtual values, M4 applies to `v - v'` and to `v' - v` (M1).

No property of `M` is used in this part, and `k ≥ 0` suffices.

## K. The inverse kernel (`Kernel.lean`)

Assume `k ≥ 0`, `w > 0` and `α` nondecreasing. By V1 (`weights_mul_self`) the value `v_i` is a
weighted mean of `α_i`, `v_{i+1}` and `v_{i-1}` with weights `w_i > 0`, `c_i ≥ 0`, `d_i ≥ 0`.

**K0 (`le_mean_of_le`, `mean_le_of_le`).** Let `(w + c + d) x = w α + c y + d z` with `w > 0`,
`c, d ≥ 0`. If `m ≤ α`, `m ≤ y` or `c = 0`, and `m ≤ z` or `d = 0`, then `m ≤ x`; the same with
all inequalities reversed. *Proof.* `(w + c + d) m ≤ (w + c + d) x` term by term.

**K0' (`upWeight_eq_zero_or_le_succ`, `downWeight_eq_zero_or_pred_le`,
`downWeight_eq_zero_of_forall`, `upWeight_eq_zero_of_imp`).** If `α_{i+1} ≤ v_{i+1}` whenever
`D_i > 0`, then `c_i = 0` or `α_i ≤ v_{i+1}`. If `v_{i-1} ≤ α_{i-1}` whenever `D_{i-1} < 0`, then
`d_i = 0` or `v_{i-1} ≤ α_i`. A type that does not depend on its lower (upper) neighbour has
`d_i = 0` (`c_i = 0`). *Proof.* The values of the weights (V1) and the monotonicity of `α`.

**K1 (`virtualValue_le_self_of_succ`, `virtualValue_le_self_of_monotone`).** If the type `i`
does not depend on its lower neighbour (`D_{i-1} ≥ 0`, or `i` is the first type), then
`α_i ≤ v_i`. *Proof.* The step `virtualValue_le_self_of_succ` assumes the statement at `i + 1`
when `D_i > 0`: then `d_i = 0`, and `c_i = 0` or `α_i ≤ v_{i+1}` (K0'), so K0 with `m = α_i`
gives `α_i ≤ v_i`. The statement follows by strong induction on `N - i`: if `D_i > 0` the type
`i + 1` does not depend on `i`.

**K2 (`self_le_virtualValue_of_pred`, `self_le_virtualValue_of_monotone`).** If the type `i` does
not depend on its upper neighbour (`D_i ≤ 0`, or `i` is the last type), then `v_i ≤ α_i`.
*Proof.* Mirror image of K1: a step from `i - 1` to `i` and strong induction on `i`.

**K3 (`le_succ_of_gap_pos`).** If `D_i > 0` and `j = i + 1` then `v_i ≤ v_j`. *Proof.* The type
`j` does not depend on `i`, so `α_j ≤ v_j` (K1) and `α_i ≤ α_j ≤ v_j`. By K0' and K2, `d_i = 0`
or `v_{i-1} ≤ α_i ≤ v_j`. K0 at `i` with `m = v_j` (upper bound).

**K4 (`le_succ_of_gap_neg`).** If `D_i < 0` and `j = i + 1` then `v_i ≤ v_j`. *Proof.* The type
`i` does not depend on `j`, so `v_i ≤ α_i ≤ α_j` (K2). By K0' and K1, `c_j = 0` or
`α_j ≤ v_{j+1}`, hence `v_i ≤ v_{j+1}`. K0 at `j` with `m = v_i` (lower bound).

**K5 (`le_succ_of_monotone_virtualValue`, `monotone_of_monotone_virtualValue`).** `v_i ≤ v_j`
for `j = i + 1`, hence `v` is nondecreasing. *Proof.* K3 if `D_i > 0`, K4 if `D_i < 0`; if
`D_i = 0` then `v_i ≤ α_i ≤ α_j ≤ v_j` by K2 and K1. Then C6.

**K6 (`exists_linearEquiv_virtualValue`, `exists_virtualValue_eq`).** The virtual map is a linear
bijection of `Fin N → ℝ`. *Proof.* It is linear (M1) and injective (M5) on a finite-dimensional
space (`LinearEquiv.ofInjectiveEndo`).

**K7 (`toMatrix'_symm_nonneg`, `toMatrix'_symm_row_sum`, `exists_kernel_of_nonneg`;
`exists_kernel`, headline).** Let `e` be the linear bijection of K6 and `K` the matrix of
`e.symm` (`LinearMap.toMatrix'`), so that `K.mulVec f = e.symm f`. The entry `K i j` is the
value at `i` of the vector whose virtual values are the indicator of `j`, which is nonnegative by
M4. The row sum `Σ_j K i j` is the value at `i` of `e.symm 1 = 1` (M2). `K` is a two-sided
inverse of the virtual map and preserves nondecreasing vectors by K5.
`exists_kernel_of_nonneg` states this for `k ≥ 0` and `w > 0` with no condition on `M`; the
headline `exists_kernel` is the special case with the hypotheses in the form in which it is
applied (`k ∈ (0, 1)`, `M` anchor weights, `Σ w = 1`), three of which are not used.

## P. A positive crossing (`ThresholdPos.lean`)

Let `i₀ ≤ j`, `j + 1 < N`, `D_h > 0` for `i₀ ≤ h ≤ j`, and `D_{i₀-1} ≤ 0` if `i₀ > 0`; `k ≥ 0`,
`w > 0`. Define, on natural indices,

    r_h = k D_h / (w_h + k D_h + [h = i₀] k D_{i₀-1}⁻)           (`posFactor`),
    u_i = 0 (i < i₀),  u_i = 1 (i > j),  u_i = Π_{h=i}^{j} r_h (i₀ ≤ i ≤ j)   (`posThreshold`).

In the definition the index `i₀ - 1` is a natural number; for `i₀ = 0` it is `0`, and the extra
weight is then `k (D_0)⁻ = 0`.

**P1 (`posThreshold_of_lt`, `posThreshold_of_gt`, `posThreshold_eq_mul`).** The values outside
the stretch, and `u_i = r_i u_{i+1}` for `i₀ ≤ i ≤ j`. *Proof.* Split the first factor off the
product; for `i = j` the remaining product is empty and `u_{j+1} = 1`.

**P2 (`posThreshold_eq`).** For indices of `Fin N`, `u_i` is the expression in the statement of
`threshold_of_gap_pos`. *Proof.* A product over an interval of `Fin N` is the product over the
interval of the values.

**P3 (`virtualValue_posThreshold_of_lt`).** `α(u)_i = 0` for `i < i₀`. *Proof.* `u_i = u_{i-1}
= 0`; `u_{i+1} = 0` unless `i + 1 = i₀`, and then `D_i⁺ = 0`.

**P4 (`virtualValue_posThreshold_of_gt`).** `α(u)_i = 1` for `i > j`. *Proof.* `u_i = u_{i+1}
= 1`; `u_{i-1} = 1` unless `i - 1 = j`, and then `D_j⁻ = 0`.

**P5 (`downWeight_eq_of_mem_stretch`, `posFactor_eq_weights`).** For `i₀ ≤ i ≤ j`, the lower
weight `d_i` is the extra weight of the factor at `i`: `k (D_{i₀-1})⁻` if `i = i₀` and zero
otherwise (for `i₀ = 0` both are zero, because `D_0 > 0`). Hence the factor at `i` is
`c_i / (w_i + c_i + d_i)`, with `c_i = k D_i`. *Proof.* The values of the weights (V1) and the
signs of the gaps on the stretch.

**P6 (`virtualValue_posThreshold_of_mem_stretch`, `virtualValue_posThreshold_of_mem`,
`virtualValue_posThreshold_start`).** For `i₀ ≤ i ≤ j` the virtual value of the threshold vector
at `i` is zero. *Proof.* V1'(d): the vector at `i` is its factor times its value at `i + 1` (P1),
the factor is `c_i / (w_i + c_i + d_i)` (P5), and `d_i u_{i-1} = 0` because `d_i = 0` for
`i > i₀` or `i = 0`, and `u_{i₀-1} = 0`. The two named cases (strictly inside, at the start) are
instances.

**P7 (`virtualValue_posThreshold`).** The virtual values of `u` are the indicator of `{i > j}`.
*Proof.* P3-P6.

## N. A negative crossing (`ThresholdNeg.lean`)

Let `j < i₁`, `D_h < 0` for `j ≤ h < i₁`, `D_{i₁} ≥ 0`, and `D_{i₁} ≤ 0` if `i₁` is the last
type; `k ≥ 0`, `w > 0`. Define

    s_h = k (-D_{h-1}) / (w_h + k (-D_{h-1}) + [h = i₁] k D_{i₁}⁺)      (`negFactor`),
    u_i = 1 (i ≤ j),  u_i = 0 (i > i₁),  u_i = Π_{h=j+1}^{i} s_h (j < i ≤ i₁)   (`negThreshold`).

**N1 (`negThreshold_of_le`, `negThreshold_of_gt`, `negThreshold_succ`).** The values outside the
stretch, and `u_{i+1} = s_{i+1} u_i` for `j ≤ i < i₁`. *Proof.* Split the last factor off the
product.

**N2 (`negThreshold_eq`).** For indices of `Fin N`, `u_i` is the expression in the statement of
`threshold_of_gap_neg`. *Proof.* As P2.

**N3 (`virtualValue_negThreshold_of_le`).** `α(u)_i = 1` for `i ≤ j`. *Proof.* `u_i = u_{i-1}
= 1`; `u_{i+1} = 1` unless `i = j`, and then `D_j⁺ = 0`.

**N4 (`virtualValue_negThreshold_of_gt`).** `α(u)_i = 0` for `i > i₁`. *Proof.* `u_i = u_{i+1}
= 0`; `u_{i-1} = 0` unless `i - 1 = i₁`, and then `D_{i₁}⁻ = 0`.

**N5 (`upWeight_eq_of_mem_stretch`, `negFactor_eq_weights`).** For `j < i ≤ i₁`, the upper
weight `c_i` is the extra weight of the factor at `i`: `k (D_{i₁})⁺` if `i = i₁` and zero
otherwise (if `i₁` is the last type both are zero, because then `D_{i₁} ≤ 0`). Hence the factor
at `i` is `d_i / (w_i + c_i + d_i)`, with `d_i = -k D_{i-1}`. *Proof.* The values of the weights
(V1) and the signs of the gaps on the stretch.

**N6 (`virtualValue_negThreshold_of_mem_stretch`, `virtualValue_negThreshold_of_mem`,
`virtualValue_negThreshold_end`).** For `j < i ≤ i₁` the virtual value of the vector at `i` is
zero. *Proof.* V1'(d) with the roles of the neighbours exchanged: the vector at `i` is its
factor times its value at `i - 1` (N1), the factor is `d_i / (w_i + c_i + d_i)` (N5), and
`c_i u_{i+1} = 0` because `c_i = 0` for `i < i₁` and `u_{i₁+1} = 0`. The two named cases
(strictly inside, at the end) are instances.

**N7 (`virtualValue_negThreshold`).** The virtual values of `u` are the indicator of `{i ≤ j}`.
*Proof.* N3-N6.

## T. The threshold statements and the bounds (`Threshold.lean`)

In T2-T4, `k ∈ (0, 1)`, `w > 0` with sum one, `M` anchor weights, and `v` is a vector whose
virtual values are the indicator of `{i > j}`.

**T1 (`gap_le_one_sub_cum`, `gap_le_gap_add`, `neg_gap_le_cum`, `max_neg_gap_le_cum`; the
bounds (25)).** `D_j ≤ 1 - F_j`, `D_i ≤ D_{i+1} + w_{i+1}`, `-D_i ≤ F_i`, and for `w ≥ 0` also
`D_i⁻ ≤ F_i`. *Proof.* `cum M ≤ 1`, `M ≥ 0`, `cum M ≥ 0` (C3, C4); the last one adds `F_i ≥ 0`.

**T2 (`virtualValue_indicator_of_gap_eq_zero`, `threshold_of_gap_eq_zero`).** If `D_j = 0`, the
indicator of `{i > j}` is its own vector of virtual values, hence `v` is this indicator.
*Proof.* The only nonzero difference of the indicator is across the edge `j`, where both `D_j⁺`
and `D_j⁻` vanish. Then M5.

**T3 (`threshold_of_gap_pos`, headline; formula (24)).** With `i₀ ≤ j`, `D > 0` on `[i₀, j]` and
`D_{i₀-1} ≤ 0` if `i₀ > 0`: `v_i = 0` for `i < i₀`, `v_i = 1` for `i > j`, and
`v_i = Π_{h=i}^{j} k D_h / (w_h + k D_h + [h = i₀] k D_{i₀-1}⁻)` on the stretch. *Proof.* `j` is
not the last type, since the last gap is zero (C4). By P7 the vector `u` has the same virtual
values as `v`; by M5, `v = u`; P2 gives the stated form.

**T4 (`threshold_of_gap_neg`, headline).** With `j < i₁`, `D < 0` on `[j, i₁)` and `D_{i₁} ≥ 0`:
`1 - v_i = 1` for `i ≤ j`, `0` for `i > i₁`, and
`Π_{h=j+1}^{i} k (-D_{h-1}) / (w_h + k (-D_{h-1}) + [h = i₁] k D_{i₁}⁺)` for `j < i ≤ i₁`.
*Proof.* The virtual values of `1 - v` are the indicator of `{i ≤ j}` (M2). If `i₁` is the last
type then `D_{i₁} = 0` (C4). By N7 and M5, `1 - v = u`; N2 gives the stated form.

## Remarks on the route

* The inverse of the virtual map is obtained from the minimum principle M3 (strict diagonal
  dominance of (17)) and finite dimensionality, and the threshold formulas by verifying the
  stated vectors in (17) and using injectivity. The description of the inverse as the absorption
  probabilities of a chain on the types is not formalized.
* Monotone vectors are handled directly (K1-K5), without the decomposition of a nondecreasing
  vector into constants and threshold indicators.
* The negative crossing is verified directly instead of by reversing the order of the types.
