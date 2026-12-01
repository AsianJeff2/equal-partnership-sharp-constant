# Finite instances at equal shares: threshold laws are dominated by mixtures of power laws

Targets (namespace `Auctions.FinPartnership`, one side with `N` types):

* `exists_measure_of_gap_pos` (`Auctions/Partnership/Finite/Contraction/Positive.lean`);
* `exists_measure_of_gap_neg` (`Auctions/Partnership/Finite/Contraction/Negative.lean`).

Notation. Values of the multiplier `k ∈ (0, 1)`, probabilities `w_i > 0` with sum one, anchor
weights `M`, gaps `D_i = cum M_i - cum w_i` (`gap w M`), as in
[sharp-finite-virtual.md](sharp-finite-virtual.md). `V_x` has the law `Extremal.powerMeasure x k`
(survival function `(x / t)^k` on `[x, 1)`, an atom of mass `x^k` at `1`; point masses for
`x = 0, 1`) and `Φ(x, τ) = E|V_x - τ|` is `Extremal.potential x k τ`, with the closed forms of
[sharp-scalar-firstbest.md](sharp-scalar-firstbest.md): with `m_x = (x^k - k x)/(1 - k)`,

    Φ(x, τ) = m_x - τ                                      (τ ≤ x),
    Φ(x, τ) = m_x + τ - 2x - 2 (x^k τ^(1-k) - x)/(1 - k)    (x ≤ τ ≤ 1),
    Φ(x, τ) = τ - m_x                                      (1 ≤ τ).

Statement. Let the virtual values of `v` be the indicator of the types above `j`. If `D_j > 0`
there is a probability measure `ρ` on `[0, 1]` with `∫ x^k dρ = 1 - cum w j` and
`Σ_i w_i |v_i - τ| ≤ ∫ Φ(x, τ) dρ(x)` for every `τ`. If `D_j < 0` the same holds for `1 - v` with
`∫ x^k dρ = cum w j`. The measure constructed has finitely many atoms: `0`, `1`, and one atom for
each type of the stretch of the threshold.

Status: skeleton. Every statement below is stated in Lean; the proofs marked "leaf" are open,
the others are proved.

## 0. Files

| file | content | depends on |
|---|---|---|
| `Contraction/Block.lean` | the block inequality for the potential (B1-B6) | `Scalar/Potential` |
| `Contraction/Atoms.lean` | values, masses, atoms, weights of a stretch (A1-A6) | mathlib |
| `Contraction/Flow.lean` | flow identities and the bound of one block (F1-F5) | `Atoms`, `Block` |
| `Contraction/Atomic.lean` | finitely supported measures (M1-M3) | mathlib |
| `Contraction/Stretch.lean` | the mixing measure of a stretch (S1-S6) | `Flow`, `Atomic` |
| `Contraction/Positive.lean` | positive gap (P1-P6) | `Stretch`, `Threshold` |
| `Contraction/Negative.lean` | negative gap (N1-N6) | `Stretch`, `Threshold` |
| `Contraction.lean` | overview | the two above |

`Block`, `Atoms` and `Atomic` are independent; `Positive` and `Negative` are independent of each
other; every file can be proved from the statements of the files it imports.

## B. The block inequality (`Block.lean`, namespace `Auctions.Extremal`)

For `0 < x ≤ y ≤ 1` put `powerBlockMass x y k = 1 - (x/y)^k` and
`powerBlockMoment x y k = k/(1-k) (x^k y^(1-k) - x)`: the mass and the first moment of the law of `V_x`
on `[x, y)`. (Conditioned on `V_x ≥ y`, which has probability `(x/y)^k`, `V_x` has the law of
`V_y`.) The proofs below use only the closed forms and the weighted inequality of the means
`u^k v^(1-k) ≤ k u + (1-k) v` (B0, `block_rpow_mul_rpow_le`, proved).

**B1 (`powerBlockMass_nonneg`, proved; `mul_powerBlockMass_le_powerBlockMoment`, `powerBlockMoment_le_mul_powerBlockMass`,
leaves).** `0 ≤ powerBlockMass` and `x · powerBlockMass ≤ powerBlockMoment ≤ y · powerBlockMass`. *Proof.*
`(1-k)(powerBlockMoment - x powerBlockMass) = (x/y)^k (k y + (1-k) x - x^(1-k) y^k)` and
`(1-k)(y powerBlockMass - powerBlockMoment) = (1-k) y + k x - x^k y^(1-k)`; both brackets are nonnegative
by B0.

**B2 (`potential_sub_mul_potential_of_le`, leaf).** For `τ ≤ x`:
`Φ(x,τ) - (x/y)^k Φ(y,τ) = powerBlockMoment - τ powerBlockMass`. *Proof.* Both potentials are `m - τ`, and
`m_x - (x/y)^k m_y = powerBlockMoment` because `(x/y)^k y^k = x^k` and `(x/y)^k y = x^k y^(1-k)`.

**B3 (`potential_sub_mul_potential_of_mem_Icc`, `potential_sub_mul_potential_of_one_le`, leaves).** For `y ≤ τ ≤ 1` and for
`1 ≤ τ`: `Φ(x,τ) - (x/y)^k Φ(y,τ) = τ powerBlockMass - powerBlockMoment`. *Proof.* Closed forms; for
`y ≤ τ ≤ 1` the terms `x^k τ^(1-k)` cancel.

**B4 (`powerBlockMoment_sub_le_potential_sub`, `sub_powerBlockMoment_le_potential_sub`, leaves).** For
`x ≤ τ ≤ y`: `±(powerBlockMoment - τ powerBlockMass) ≤ Φ(x,τ) - (x/y)^k Φ(y,τ)`. *Proof.* The two
differences are `2/(1-k) ((1-k) τ + k x - x^k τ^(1-k))` and
`2/(1-k) (x/y)^k (k y + (1-k) τ - y^k τ^(1-k))`, nonnegative by B0.

**B5 (`abs_powerBlockMoment_sub_add_le_potential`, leaf; the block inequality).** For every `τ`,

    |powerBlockMoment - τ powerBlockMass| + (x/y)^k Φ(y, τ) ≤ Φ(x, τ).

*Proof.* Four positions of `τ`. `τ ≤ x`: B2, and `powerBlockMoment - τ powerBlockMass ≥ 0` by B1.
`x ≤ τ ≤ y`: B4. `τ ≥ y`: B3, and `τ powerBlockMass - powerBlockMoment ≥ 0` by B1.

## A. The atoms of a stretch (`Atoms.lean`)

A stretch is an interval `[a, b)` of natural numbers with `p_l > 0`, `Δ_l > 0`. For `h ≤ b`:

    v_h = Π_{l ∈ [h,b)} k Δ_l/(p_l + k Δ_l)     (stretchValue),
    ϑ_h = Π_{l ∈ [h,b)} Δ_l/(p_l + Δ_l)         (stretchMass),
    x_h = (v_h/ϑ_h)^(1/(1-k))                   (stretchAtom),
    π_h = v_h/x_h                               (stretchWeight),

all equal to `1` at `h = b`. The two-point law `π_h δ_{x_h} + (1 - π_h) δ_0` plays the part of
the law of the product of the exponential clocks in the written proof: only its mean and its
`k`-th moment are used.

**A1 (proved).** Values at `h = b`, the recursions `v_h = k Δ_h/(p_h + k Δ_h) v_{h+1}`,
`ϑ_h = Δ_h/(p_h + Δ_h) ϑ_{h+1}`, positivity, and `π_h x_h = v_h` (`stretchWeight_mul_atom`).

**A2 (`ratio_le_massRatio`, `stretchValue_le_stretchMass`, leaves).**
`k Δ/(p + k Δ) ≤ Δ/(p + Δ)`, hence `v_h ≤ ϑ_h`. *Proof.* Cross-multiply: `k Δ p ≤ Δ p`.

**A3 (`stretchAtom_le_one`, `stretchAtom_le_succ`, leaves).** `x_h ≤ 1` and `x_h ≤ x_{h+1}`.
*Proof.* By A2 the base `v_h/ϑ_h` is at most one, and it is the base at `h + 1` times a factor
at most one; the power `1/(1-k)` is monotone.

**A4 (`stretchWeight_mul_atom_rpow`, leaf).** `π_h x_h^k = ϑ_h`. *Proof.* With `q = v_h/ϑ_h`:
`π_h x_h^k = v_h x_h^(k-1) = v_h q^(-1) = ϑ_h`.

**A5 (`massRatio_le_ratio_rpow`, `stretchMass_le_stretchValue_rpow`, leaves).**
`Δ/(p + Δ) ≤ (k Δ/(p + k Δ))^k`, hence `ϑ_h ≤ v_h^k`. *Proof.* With `u = k Δ/(p + k Δ)`,
`Δ/(p + Δ) = u/(k + (1-k) u)` and `u^(1-k) ≤ k + (1-k) u` by B0 at the points `1`, `u`.

**A6 (`stretchWeight_le_one`, leaf).** `π_h ≤ 1`. *Proof.* By A4 and A5,
`π_h x_h^k ≤ (π_h x_h)^k`, so `π_h ≤ π_h^k`, which fails for `π_h > 1`.

## F. One block (`Flow.lean`)

**F1 (`stretchMass_flow`, `stretchValue_flow`, leaves).** `(Δ_h + p_h) ϑ_h = Δ_h ϑ_{h+1}` and
`k/(1-k) (Δ_h v_{h+1} - (Δ_h + p_h) v_h) = p_h v_h` (identity (28)). *Proof.* The recursions A1.

**F2 (`stretchWeight_flow`, leaf).** `(Δ_h + p_h) π_h (x_h/x_{h+1})^k = Δ_h π_{h+1}`. *Proof.*
A4 at `h` and `h + 1`, and F1.

**F3 (`stretchWeight_mul_powerBlockMoment`, leaf).**
`(Δ_h + p_h) π_h powerBlockMoment(x_h, x_{h+1}) = p_h v_h`. *Proof.*
`(Δ_h + p_h) π_h x_h^k x_{h+1}^(1-k) = Δ_h ϑ_{h+1} x_{h+1}^(1-k) = Δ_h v_{h+1}` by A4, F1, A1; then F1.

**F4 (`stretchRest_eq`, `stretchRest_nonneg`, leaves).** With
`rest_h = p_h - (Δ_h + p_h) π_h + Δ_h π_{h+1}` (`stretchRest`):
`(Δ_h + p_h) π_h powerBlockMass(x_h, x_{h+1}) = p_h - rest_h` and `rest_h ≥ 0`. *Proof.* F2; and by B1
and F3, `x_h (Δ_h + p_h) π_h powerBlockMass ≤ p_h v_h = p_h π_h x_h ≤ p_h x_h` (A6).

**F5 (`block_bound`, `scaled_block_bound`, leaves).** For every `τ` and `s ∈ [0, 1]`,

    p_h |s v_h - τ| ≤ s [(Δ_h + p_h) π_h Φ(x_h, τ) - Δ_h π_{h+1} Φ(x_{h+1}, τ)]
                      + (s rest_h + (1 - s) p_h) |τ|.

*Proof.* `s = 1`: multiply B5 (for `x_h ≤ x_{h+1}`) by `(Δ_h + p_h) π_h`; by F2-F4 it reads
`|p_h v_h - τ (p_h - rest_h)| + Δ_h π_{h+1} Φ(x_{h+1}, τ) ≤ (Δ_h + p_h) π_h Φ(x_h, τ)`, and
`p_h |v_h - τ| ≤ |p_h v_h - τ (p_h - rest_h)| + rest_h |τ|`. General `s`:
`|s v - τ| ≤ s |v - τ| + (1 - s) |τ|`.

## M. Finitely supported measures (`Atomic.lean`)

**M1 (`integrable_atomicMeasure`, `integral_atomicMeasure`, leaves).** For
`atomicMeasure s c x = Σ_{i ∈ s} c_i δ_{x_i}` with `c_i ≥ 0`, every real function is integrable
and `∫ f = Σ_{i ∈ s} c_i f(x_i)`. *Proof.* Induction on `s`.

**M2 (`atomicMeasure_univ`, `atomicMeasure_compl_eq_zero`, leaves).** The total mass is
`Σ c_i`, and the complement of a measurable set containing the atoms is null.

**M3 (`exists_measure_of_atoms`, leaf).** If `c₀, c₁, c_i ≥ 0` have sum one and `x_i ∈ [0, 1]`,
there is a probability measure `ρ` on `[0, 1]` with
`∫ f dρ = c₀ f(0) + c₁ f(1) + Σ_{i ∈ s} c_i f(x_i)` for every `f`. *Proof.* M1, M2 for
`c₀ δ_0 + c₁ δ_1 + atomicMeasure s c x`.

## S. The mixing measure of a stretch (`Stretch.lean`)

Data: a stretch `[a, b)`, masses `z ≥ 0` below and `A ≥ 0` above with `z + Σ p_h + A = 1`,
`Δ_h ≤ Δ_{h+1} + p_{h+1}` for `a ≤ h`, `h + 1 < b`, `Δ_{b-1} ≤ A` if `a < b` (the bounds (25)),
and a scale `t ∈ [0, 1]` of the first value. Put `s_h = t` if `h = a`, else `1` (`firstScale`),
`in_h = 0` for `h ≤ a`, else `s_{h-1} Δ_{h-1}` (`inflow`),
`atomMass_h = (s_h (Δ_h + p_h) - in_h) π_h`, `zeroMass_h = s_h rest_h + (1 - s_h) p_h`.

**S1 (`sum_flow`, leaf).** For every sequence `g`,
`Σ_{[a,b)} s_h ((Δ_h + p_h) g_h - Δ_h g_{h+1}) = Σ_{[a,b)} (s_h (Δ_h + p_h) - in_h) g_h - in_b g_b`.
*Proof.* `in_{h+1} = s_h Δ_h` for `h ≥ a` and `in_a = 0`; telescope `in_h g_h`.

**S2 (`atomMass_nonneg`, `zeroMass_nonneg`, `inflow_le`, leaves).** `atomMass_h ≥ 0`,
`zeroMass_h ≥ 0`, `in_b ≤ A`. *Proof.* The first factor of `atomMass_h` is `t (Δ_a + p_a)` at
`h = a`, `Δ_h + p_h - t Δ_a` at `h = a + 1` and `Δ_h + p_h - Δ_{h-1}` above; use (25) and
`t ≤ 1`. The second claim is F4; the third is (25) and `s ≤ 1`.

**S3 (`sum_zeroMass_add_sum_atomMass`, leaf).** `Σ zeroMass_h + Σ atomMass_h = Σ p_h + in_b`.
*Proof.* `zeroMass_h = p_h - s_h ((Δ_h + p_h) π_h - Δ_h π_{h+1})`; S1 with `g = π`, `π_b = 1`.

**S4 (`sum_atomMass_mul_rpow`, leaf).** `Σ atomMass_h x_h^k = in_b`. *Proof.* A4, then S1 with
`g = ϑ`: the left side vanishes term by term (F1) and `ϑ_b = 1`.

**S5 (`sum_scaled_le`, leaf).**
`Σ p_h |s_h v_h - τ| ≤ Σ atomMass_h Φ(x_h, τ) - in_b |1 - τ| + (Σ zeroMass_h) |τ|`. *Proof.* Add
F5 over the stretch; S1 with `g_h = π_h Φ(x_h, τ)`, and `g_b = Φ(1, τ) = |1 - τ|`.

**S6 (`exists_measure_of_stretch`, leaf).** There is a probability measure `ρ` on `[0, 1]` with
`∫ x^k dρ = A` and
`z |τ| + Σ_{[a,b)} p_h |s_h v_h - τ| + A |1 - τ| ≤ ∫ Φ(x, τ) dρ(x)` for every `τ`. *Proof.* M3
with the atoms `x_h` of masses `atomMass_h`, `c₀ = z + Σ zeroMass_h`, `c₁ = A - in_b`. Masses
are nonnegative (S2) with sum one (S3); `∫ x^k dρ = c₁ + in_b = A` (S4; `0^k = 0`);
`∫ Φ dρ = c₀ |τ| + c₁ |1 - τ| + Σ atomMass_h Φ(x_h, τ)`, and S5.

## P. Positive gap (`Positive.lean`)

**P1 (`exists_stretch_start`, leaf).** If `D_j > 0` there is `i₀ ≤ j` with `D > 0` on `[i₀, j]`
and `D_{i₀-1} ≤ 0` (if `i₀ > 0`). *Proof.* The least `i ≤ j` with `D > 0` on `[i, j]`.

**P2 (`posScale_mem_Icc`, `posFactor_eq`, `posThreshold_eq_stretch`, leaves).** With
`t = (w_{i₀} + k D_{i₀})/(w_{i₀} + k D_{i₀} + k D_{i₀-1}⁻) ∈ [0, 1]` (`posScale`), each factor of
formula (24) is `s_h · k D_h/(w_h + k D_h)`, so for `i₀ ≤ i ≤ j` the threshold vector is
`s_i v_i` for the stretch `[i₀, j + 1)` with `p = w`, `Δ = D`. *Proof.* Only the factor at `i₀`
carries the extra weight.

**P3 (`sum_range_add_sum_Ico_add`, `sum_abs_posThreshold`, leaves).** With
`z = Σ_{h < i₀} w_h` and `A = 1 - cum w j`: `z + Σ_{[i₀, j]} w_h + A = 1` and
`Σ_i w_i |u_i - τ| = z |τ| + Σ_{[i₀, j]} w_h |u_h - τ| + A |1 - τ|` for the threshold vector `u`
(zero below `i₀`, one above `j`).

**P4 (`exists_measure_posThreshold`, leaf).** The statement for `u`. *Proof.* S6; the bounds
(25) are `gap_le_gap_add` and `gap_le_one_sub_cum`; P2, P3.

**P5 (`exists_measure_of_gap_pos`, headline, proved from P1 and P4).** `v = u` by
`threshold_of_gap_pos`.

## N. Negative gap (`Negative.lean`)

**N1 (`exists_stretch_end`, leaf).** If `D_j < 0` there is `i₁ > j` with `D < 0` on `[j, i₁)` and
`D_{i₁} ≥ 0`. *Proof.* The last gap is zero; take the least `i > j` with `D_i ≥ 0`.

**N2 (`negScale_mem_Icc`, `negFactor_eq`, `negThreshold_eq_stretch`, leaves).** Read downwards:
`p'_l = w_{i₁-l}`, `Δ'_l = -D_{i₁-l-1}` for `0 ≤ l < i₁ - j` (`negProb`, `negGap`). The mirror
image `1 - v` of the threshold vector at `i = i₁ - l` is `s_l v'_l` for this stretch, with the
scale `negScale` at `l = 0`. *Proof.* Reflect the product over `(j, i]`.

**N3 (`one_sub_cum_add_sum_add_cum`, `sum_abs_negThreshold`, leaves).** With `z = 1 - cum w i₁`
and `A = cum w j`: `z + Σ_l p'_l + A = 1`, and the potential of the law of `1 - v` splits as in
P3.

**N4 (`exists_measure_negThreshold`, leaf).** *Proof.* S6; the bounds (25) for the reflected
stretch are `gap_le_gap_add` and `neg_gap_le_cum`.

**N5 (`exists_measure_of_gap_neg`, headline, proved from N1 and N4).** `1 - v` is the mirror
image by `threshold_of_gap_neg`.

## Relation to the written proof

The written proof takes for the mixing law the law of `V_ω^k`, where `V_h` is a product of
independent variables `R_l` with `E R_l = k Δ_l/(p_l + k Δ_l)` and
`E R_l^k = Δ_l/(p_l + Δ_l)` (exponential clocks), and applies Jensen's inequality on random
blocks. The decomposition of the mixture into blocks uses only these two moments of each `R_l`.
Here each `R_l` is replaced by a two-point variable with values `0` and a positive number and
the same two moments, so that `V_h` is `x_h` with probability `π_h` and `0` otherwise; the
block `[x_h, x_{h+1})` of the power law at `x_h` has mass and first moment in closed form, and
Jensen's inequality on a block is the triangle inequality B5. The extra weight at the first
type is a scale `t` of the first value, which the written proof treats by a convex combination
of two stretches. The construction was tested in exact rational arithmetic (`k = 1 - 1/n`,
`n = 2, 3, 4`, up to five types, about 33,000 thresholds with nonzero gap) and in floating
point for general `k`.
