# Finite instances at equal shares: the inequality for a regular dual point

Target (namespace `Auctions.FinPartnership`): `Instance.regular_bound`
(`Auctions/Partnership/Finite/Regular.lean`).

Notation. A finite instance `I`: values `a` (`n` types, probabilities `p > 0`) and `b` (`m`
types, probabilities `q > 0`); a multiplier `k ∈ (0, 1)`; anchor weights `M₀`, `M₁`; virtual
values `α = virtualValue k a p M₀`, `β = virtualValue k b q M₁`
([sharp-finite-virtual.md](sharp-finite-virtual.md)). `V_x` has the law
`Extremal.powerMeasure x k`, `Φ(x, τ) = E|V_x - τ|` is `Extremal.potential x k τ`,
`ψ(A, B) = 1 - A - B + 2AB` is `Extremal.psi`, and `Dxy x y k = (1 - k) E|V_x + V_y - 1|` for
independent `V_x`, `V_y` ([sharp-scalar-firstbest.md](sharp-scalar-firstbest.md)).

Statement. Let `c ∈ [0, 1]` satisfy `c · Dxy x y k ≤ ψ(x^k, y^k)` for all `x, y ∈ [0, 1]`, and
let `α` and `β` be nondecreasing. Then

    c (1 - k) Σ_{i,j} p_i q_j |a_i - b_j|  ≤  Σ_{i,j} p_i q_j |α_i - β_j|.

Status: proved. Every statement below, including the target, is proved in Lean. The items
marked "leaf" were the 15 statements left open in the skeleton; the column "leaves" of the table
counts them.

## 0. Files

| file | content | depends on | leaves |
|---|---|---|---|
| `Regular/Levels.lean` | level indicators (L1-L3) | mathlib | 3 |
| `Regular/LevelIntegral.lean` | integration over the level (I1-I4) | `Levels` | 7 |
| `Regular/Mixture.lean` | the potential as a function of the parameter (M1-M5) | `Scalar/Pair` | 0 |
| `Regular/Mixing.lean` | two steps with a dominating mixture (X1-X3) | `Mixture` | 2 |
| `Regular/Dominated.lean` | domination of the image of a level indicator (D0-D5) | `Contraction`, `Levels` | 1 |
| `Regular/Pair.lean` | pairs of dominated laws (P1-P4) | `Mixing`, `Dominated` | 2 |
| `Regular.lean` | one level, and the target (R1-R2) | `LevelIntegral`, `Pair`, `Kernel` | 0 |

`Levels` and `Mixture` are independent; every file can be proved from the statements of the
files it imports.

## 1. Outline

Let `K₀`, `K₁` be the inverse kernels of the two virtual maps (`exists_kernel`): matrices with
nonnegative entries and row sums one, with `a = K₀ α`, `b = K₁ β`. For a level `t ∈ ℝ` let
`u^t = 1{t < α}` and `ū^t = 1{t < β}` be the level indicators, and `v^t = K₀ u^t`,
`s^t = K₁ ū^t` their images (the vectors whose virtual values are the level indicators).

1. (Levels.) `α_i - β_j = ∫ (u^t_i - ū^t_j) dt` and `|α_i - β_j| = ∫ |u^t_i - ū^t_j| dt`, the
   integrals over the whole line. By linearity and the row sums,
   `a_i - b_j = ∫ (v^t_i - s^t_j) dt`, so `|a_i - b_j| ≤ ∫ |v^t_i - s^t_j| dt`.
2. (One side.) For a nondecreasing sequence the level indicator is the constant `1` or the
   indicator of the types above some `j`. In each case `v^t` or `1 - v^t` is dominated, potential
   by potential, by a mixture of power laws whose mean mass at `1` is the probability
   `A(t) = Σ p_i u^t_i` of the level set, respectively `1 - A(t)`.
3. (Pairs.) For two dominated laws the scalar inequality passes to the mixtures, because its
   right side is affine in each mass: with the constant one for the same orientation, with `c`
   for opposite orientations. In all four cases
   `c (1 - k) Σ p_i q_j |v^t_i - s^t_j| ≤ A(t)(1 - B(t)) + B(t)(1 - A(t)) = Σ p_i q_j |u^t_i - ū^t_j|`.
4. Integrate 3 over `t` and use 1.

## L. Level indicators (`Levels.lean`)

Definitions: `level f t i = 1` if `t < f i`, else `0`; `levelDiff x y t` is the difference of
the indicators of `t < x` and `t < y`, so that `level f t i - level g t j =
levelDiff (f i) (g j) t` (`level_sub_level`, by definition). For `y ≤ x`, `levelDiff x y t` is
the indicator of `y ≤ t < x` (`levelDiff_of_le`, proved), and
`levelDiff x y = -levelDiff y x` (`levelDiff_swap`, proved).

**L1 (`level_eq_one_or_eq_indicator`, leaf).** For a nondecreasing `f` and every `t`,
`level f t` is the constant `1` or the indicator of `{i : j < i}` for some type `j`. *Proof.*
If `t < f i` for all `i`, the first case. Otherwise let `j` be the greatest type with
`f j ≤ t`: for `i > j`, `t < f i` by the choice of `j`; for `i ≤ j`, `f i ≤ f j ≤ t`. (The
constant `0` is the case `j` = the last type.)

**L2 (`sum_abs_level_sub`, leaf).** If `Σ p = Σ q = 1`, then
`Σ p_i q_j |level f t i - level g t j| = A(1 - B) + B(1 - A)` with `A = Σ p_i level f t i`,
`B = Σ q_j level g t j`. *Proof.* For `u, u' ∈ {0, 1}`, `|u - u'| = u(1 - u') + u'(1 - u)`;
the double sum factors.

**L3 (`mulVec_sub_mulVec`, leaf).** If `K₀`, `K₁` have row sums one, then
`(K₀ f)_i - (K₁ g)_j = Σ_{l,l'} K₀_{il} K₁_{jl'} (f_l - g_{l'})`. *Proof.* Expand the right
side; each of the two double sums loses one factor by a row sum.

## I. Integration over the level (`LevelIntegral.lean`)

All integrals are for Lebesgue measure on the line.

**I1 (`integrable_levelDiff`, `integral_levelDiff`, `integral_abs_levelDiff`, leaves).**
`levelDiff x y` is integrable, `∫ levelDiff x y = x - y` and `∫ |levelDiff x y| = |x - y|`.
*Proof.* For `y ≤ x` the function is the indicator function of `[y, x)`
(`levelDiff_eq_indicator`, proved), of integral `x - y`; for `x ≤ y` use `levelDiff_swap`.

**I2 (`integrable_mulVec_level_sub`, `integral_mulVec_level_sub`, leaves;
`abs_mulVec_sub_le_integral`, proved).** For matrices with row sums one,
`t ↦ (K₀ level α t)_i - (K₁ level β t)_j` is integrable, with integral
`(K₀ α)_i - (K₁ β)_j`; hence
`|(K₀ α)_i - (K₁ β)_j| ≤ ∫ |(K₀ level α t)_i - (K₁ level β t)_j| dt`. *Proof.* By L3 the
integrand is `Σ_{l,l'} K₀_{il} K₁_{jl'} levelDiff (α_l) (β_{l'}) t`; I1 termwise, and L3 again
for `α`, `β`. The inequality is `|∫ f| ≤ ∫ |f|`.

**I3 (`integrable_sum_abs_level_sub`, `integral_sum_abs_level_sub`, leaves).**
`t ↦ Σ p_i q_j |level α t i - level β t j|` is integrable, with integral
`Σ p_i q_j |α_i - β_j|`. *Proof.* I1 termwise.

**I4 (`sum_abs_le_of_forall_level`, proved from I2, I3).** Let `K₀`, `K₁` have row sums one,
`p, q ≥ 0`, `κ ≥ 0`. If for every `t`
`κ Σ p_i q_j |(K₀ level α t)_i - (K₁ level β t)_j| ≤ Σ p_i q_j |level α t i - level β t j|`,
then `κ Σ p_i q_j |(K₀ α)_i - (K₁ β)_j| ≤ Σ p_i q_j |α_i - β_j|`. *Proof.* I2 for each pair,
then integrate the hypothesis (monotonicity of the integral) and use I3. No monotonicity of
`α`, `β` is used here.

## M. The potential as a function of the parameter (`Mixture.lean`, namespace `Auctions.Extremal`)

`ρ`, `ν` are measures on the line with `ρ([0, 1]ᶜ) = 0`.

**M1 (`integrable_of_continuousOn_Icc`, `integrable_potential_left`, `integrable_rpow_left`,
`integral_add_mul_rpow`, proved).** A function continuous on `[0, 1]` is integrable for a
finite `ρ`; in particular `x ↦ Φ(x, τ)` (continuous on `[0, 1]` by `continuousOn_potential`)
and `x ↦ x^k`. For a probability measure, `∫ (e₀ + e₁ x^k) dρ = e₀ + e₁ ∫ x^k dρ`.

**M2 (`potential_le_one`, `continuousOn_potential_prod`, proved).** For `x, τ ∈ [0, 1]`,
`Φ(x, τ) ≤ 1`; and `(x, τ) ↦ Φ(x, τ)` is continuous on `[0, 1] × ℝ`. *Proof.* `V_x ∈ [0, 1]`
almost surely. `Φ` is `1`-Lipschitz in `τ` uniformly in `x` (`lipschitzWith_potential`) and
continuous in `x ∈ [0, 1]` for each `τ`.

**M3 (`prod_restrict_Icc`, `continuousOn_potential_comp_prod`,
`aestronglyMeasurable_potential_comp_prod`, `integrable_potential_comp_prod`, proved).** For
probability measures `ν`, `ρ` on `[0, 1]` and a continuous `σ` with `σ([0, 1]) ⊆ [0, 1]`,
`(V, y) ↦ Φ(y, σ(V))` is integrable for `ν ⊗ ρ`. *Proof.* In three steps: the product measure
is carried by the unit square (its restriction to `[0, 1]²` is `ν ⊗ ρ`); by M2 the function is
continuous on `[0, 1]²`, hence almost everywhere strongly measurable for `ν ⊗ ρ`; and it is
between `0` and `1` on `[0, 1]²`.

**M4 (`sum_mul_potential_eq_integral`, proved).** For `x ∈ [0, 1]`:
`Σ_j q_j Φ(x, τ_j) = E[Σ_j q_j |V_x - τ_j|]`. *Proof.* Linearity of the integral.

**M5 (`integral_potential_one_sub_powerMeasure`, `potential_eq_integral_posPart_add`,
`integrable_potential_powerMeasure`, `integral_potential_powerMeasure_le`, proved).** For
`x, y ∈ [0, 1]`:
`(1 - k) E[Φ(y, 1 - V_x)] = Dxy x y k`, and
`(1 - k) E[Φ(y, V_x)] ≤ x^k (1 - y^k) + y^k (1 - x^k)`. *Proof.* The first is
`integral_abs_powerMeasure`, since `E|v + V_y - 1| = Φ(y, 1 - v)`. For the second, in three
steps: `Φ(y, v) = E[(v - V_y)⁺] + E[(V_y - v)⁺]` for every `v`, since
`|s - v| = (v - s)⁺ + (s - v)⁺` and both positive parts are integrable
(`integrable_posPart_const_sub_powerMeasure`, `integrable_posPart_sub_const_powerMeasure`);
`v ↦ Φ(y, v)` is integrable for the law of `V_x` (continuous, between `0` and `1` on `[0, 1]`
by M2), and so are the two terms; the two outer expectations are bounded by
`integral_posPart_same_le` and `integral_posPart_same_le_swap` (formula (30) of the written
proof and its mirror image; the proof of the mirror image in `Scalar/Pair` exchanges the order
of integration).

## X. Two steps with a dominating mixture (`Mixing.lean`, namespace `Auctions.Extremal`)

Hypothesis of this section: `ρ` is a probability measure on `[0, 1]` and
`Σ_i w_i |v_i - τ| ≤ ∫ Φ(x, τ) dρ(x)` for every `τ`.

**X1 (`mul_sum_le_of_dominated`, leaf).** Let `q_j ≥ 0`, `κ ≥ 0`. If
`κ Σ_j q_j Φ(x, τ_j) ≤ e₀ + e₁ x^k` for all `x ∈ [0, 1]`, then
`κ Σ_j q_j Σ_i w_i |v_i - τ_j| ≤ e₀ + e₁ ∫ x^k dρ`. *Proof.* Use the hypothesis at each `τ_j`,
move the finite sum inside the integral (M1), compare the integrands on `[0, 1]`, and M1 for
the affine function.

**X2 (`integral_sum_le_integral_integral`, leaf).** For a probability measure `ν` on `[0, 1]`
and `σ` as in M3:
`∫ Σ_i w_i |v_i - σ(V)| dν(V) ≤ ∫ ∫ Φ(y, σ(V)) dν(V) dρ(y)`. *Proof.* The hypothesis at
`τ = σ(V)`, integrated in `V`; then exchange the two integrals (Fubini, M3).

**X3 (`mul_integral_le_of_dominated`, proved from X2).** If moreover
`κ ∫ Φ(y, σ(V)) dν(V) ≤ e₀ + e₁ y^k` for all `y ∈ [0, 1]`, `κ ≥ 0`, then
`κ ∫ Σ_i w_i |v_i - σ(V)| dν(V) ≤ e₀ + e₁ ∫ y^k dρ`. *Proof.* X2, then compare the integrands
on `[0, 1]`, and M1.

## D. Domination of the image of a level indicator (`Dominated.lean`)

**D0 (definition `IsDominated k w v A`).** There is a probability measure `ρ` on `[0, 1]` with
`∫ x^k dρ = A` and `Σ_i w_i |v_i - τ| ≤ ∫ Φ(x, τ) dρ(x)` for every `τ`. The definition puts no
condition on `w`; the proof of the target applies it to the probabilities of an instance. This
is the form of the conclusions of `exists_measure_of_gap_pos` and `exists_measure_of_gap_neg`
([sharp-threshold-contraction.md](sharp-threshold-contraction.md)).

**D1 (`isDominated_of_le_twoPoint`, proved).** If `z, A ≥ 0`, `z + A = 1` and
`Σ_i w_i |v_i - τ| ≤ z |τ| + A |1 - τ|` for every `τ`, then `IsDominated k w v A`. *Proof.*
The mixing measure `z δ_0 + A δ_1` (`exists_measure_of_atoms` with no further atom):
`V_0 = 0`, `V_1 = 1`, so `∫ Φ(x, τ) dρ = z |τ| + A |1 - τ|` and `∫ x^k dρ = A`.

**D2 (`sum_mul_abs_indicator_sub`, leaf; `sum_mul_indicator`, proved).** For weights with sum one
and the indicator `u` of the types above `j`:
`Σ_i w_i |u_i - τ| = cum w j · |τ| + (1 - cum w j) |1 - τ|` and `Σ_i w_i u_i = 1 - cum w j`.
*Proof.* Split the sum into the types `i ≤ j` and the others.

**D3 (`isDominated_indicator`, `isDominated_one`, proved from D1, D2).** For `w ≥ 0` with sum
one, the indicator of the types above `j` is dominated with mean mass `1 - cum w j`, and the
constant `1` with mean mass `1`.

**D4 (`isDominated_or_of_threshold`, proved).** Let `w > 0` with sum one, `M` anchor weights,
and let the virtual values of `v` be the indicator of the types above `j`. Then `v` is dominated
with mean mass `1 - cum w j`, or `1 - v` with mean mass `cum w j`. *Proof.* Positive gap at
`j`: `exists_measure_of_gap_pos`. Negative gap: `exists_measure_of_gap_neg`. Zero gap: `v` is
the indicator (`threshold_of_gap_eq_zero`), and D3.

**D5 (`isDominated_or_of_level`, proved from L1, D2-D4).** Let `f` be nondecreasing and let the
virtual values of `v` be `level f t`; put `A = Σ_i w_i level f t i`. Then `v` is dominated with
mean mass `A`, or `1 - v` with mean mass `1 - A`. *Proof.* L1. Constant `1`: `v = 1` because
the virtual map is injective and fixes constants, `A = 1`, D3. Indicator of the types above
`j`: `A = 1 - cum w j` (D2), D4.

## P. Pairs of dominated laws (`Pair.lean`)

`(p, v)` and `(q, s)` are weighted families, `q ≥ 0`.

**P1 (`mul_sum_potential_le_same`, leaf).** If `IsDominated k q s B` and `x ∈ [0, 1]`, then
`(1 - k) Σ_j q_j Φ(x, s_j) ≤ B + (1 - 2B) x^k`. *Proof.* X3 with `ν` the law of `V_x`,
`σ = id`, `κ = 1 - k`, `e₀ = x^k`, `e₁ = 1 - 2x^k`: its hypothesis is M5 (second statement),
and its left side is `(1 - k) Σ_j q_j Φ(x, s_j)` by M4.

**P2 (`mul_sum_potential_le_opp`, leaf).** If moreover `c ≥ 0` satisfies the scalar inequality,
then `c (1 - k) Σ_j q_j Φ(x, 1 - s_j) ≤ (1 - B) + (2B - 1) x^k`. *Proof.* X3 with
`σ(V) = 1 - V`, `κ = c (1 - k)`, `e₀ = 1 - x^k`, `e₁ = 2x^k - 1`: its hypothesis is M5 (first
statement) and `c · Dxy x y k ≤ ψ(x^k, y^k)`; M4 with `|V - (1 - s_j)| = |s_j - (1 - V)|`.

**P3 (`pair_same`, `pair_opp`, proved from X1, P1, P2).** If `IsDominated k p v A` and
`IsDominated k q s B`:
`(1 - k) Σ p_i q_j |v_i - s_j| ≤ A(1 - B) + B(1 - A)`, and
`c (1 - k) Σ p_i q_j |v_i + s_j - 1| ≤ ψ(A, B)`. *Proof.* X1 for the mixing measure of the
first side with `τ_j = s_j` (respectively `1 - s_j`); its hypothesis is P1 (respectively P2).

**P4 (`pair_bound`, proved from P3).** Let `c ∈ [0, 1]`, `p, q ≥ 0`. If `v` is dominated with
mean mass `A` or `1 - v` with mean mass `1 - A`, and `s` is dominated with mean mass `B` or
`1 - s` with mean mass `1 - B`, then
`c (1 - k) Σ p_i q_j |v_i - s_j| ≤ A(1 - B) + B(1 - A)`. *Proof.* Same orientation (`v`, `s`
or `1 - v`, `1 - s`): `pair_same` and `c ≤ 1`. Opposite orientations: `pair_opp`, with
`|v_i - s_j| = |v_i + (1 - s_j) - 1|` and `ψ(A, 1 - B) = ψ(1 - A, B) = A(1 - B) + B(1 - A)`.

## R. The target (`Regular.lean`)

**R1 (`Instance.level_bound`, proved from L2, D5, P4).** Let `f`, `g` be nondecreasing and let
the virtual values of `v`, `s` be `level f t`, `level g t`. Then
`c (1 - k) Σ p_i q_j |v_i - s_j| ≤ Σ p_i q_j |level f t i - level g t j|`.

**R2 (`Instance.regular_bound`, headline, proved from R1 and I4).** *Proof.* `exists_kernel`
on both sides gives `K₀`, `K₁` with row sums one, `K₀ α = a`, `K₁ β = b`, and
`virtualValue k (K₀ u) p M₀ = u` for every `u`. Apply I4 with `κ = c (1 - k)`; its hypothesis
at the level `t` is R1 for `v = K₀ (level α t)`, `s = K₁ (level β t)`.

## Relation to the written proof

The written proof (Proposition "Regular instances" and the lemma on pairs of threshold vectors)
writes each virtual value as a lower level plus an integral of threshold indicators over a
bounded interval of levels, and compares laws in the convex order, using that
`(t, t') ↦ |t - t'|` and `|t + t' - 1|` are convex in each variable. Here:

* the levels are integrated over the whole line, with the differences of two level indicators
  as integrands, so that no common lower level is chosen;
* domination is used only for the functions `|· - τ|`, in the form supplied by the statements of
  the folder `Contraction`; the comparison of two laws with two mixtures is done in two steps
  (X3 for one power law on the first side, X1 for its mixing measure), with one exchange of
  integrals (X2), the only one in the files of the folder `Regular` (the mirror image of formula
  (30) in `Scalar/Pair`, used in M5, has another);
* a threshold with zero gap, and a level indicator that is constant, are counted with the first
  orientation: their images are two-point laws on `{0, 1}`, dominated by the mixture of the two
  point masses (D1, D3);
* the bound for the same orientation is formula (30) in the form M5.

## Tests

The chain was tested on 3,000 random instances with up to four types on each side
(`k ∈ {1/2, 1/3, 3/4, 1/5, 1/8, 1/10, 1/12, 1/20}`, point anchors, mixed anchors and anchors
equal to the probabilities; about 17,000 levels), with the definitions of `Model.lean`. In
exact rational arithmetic: the kernel is nonnegative with row sums one and inverts the virtual
map; the classification of D5; the identities of step 1 of the outline and L2; and the
inequality of P4 for the same orientation, with the constant one. In floating point: the
inequality of P4 for opposite orientations and the target, with the value of the scalar constant
computed on the diagonal (`1` for the five largest `k`, about `0.9687` at `k = 1/12`).

## Deviations from the plan

None in the statement of the target: `Instance.regular_bound` has the hypotheses and the
conclusion of the plan.

* Files: the plan names `Finite/Regular.lean`; the proof is split into that file and the six
  files of the folder `Finite/Regular`.
* New definitions: `level`, `levelDiff` (level indicators) and `IsDominated` (the conclusion of
  the two statements of the folder `Contraction`, as a predicate).
* The route differs from the written proof in the points listed above. The fallback of the
  plan (extreme anchors first) is not used: the statements hold for arbitrary anchor weights.
* In the skeleton the target and the statements that assemble it (D3-D5, I4, P3, P4, R1, X3)
  were proved from the leaves, and so were all the statements of M1-M5 and two short
  statements in D1, D2; the 15 leaves marked above were proved afterwards, with one added helper
  statement (`mulVec_level_sub_eq` in `LevelIntegral.lean`).
