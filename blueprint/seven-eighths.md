# Equal shares, arbitrary laws: the second best is at least 7/8 of the first best

Target (`Auctions/Partnership/Law/SevenEighths.lean`): for all `L₀ L₁ : ValueLaw`,
`7/8 * firstBest (1/2) L₀ L₁ ≤ secondBest (1/2) L₀ L₁`, hence `7/8 ≤ rho (1/2)`.

Notation. `F`, `H` are the distribution functions of `L₀`, `L₁`; `F⁻`, `H⁻` their left limits
(`cdfLeft`). Partner `0` has value `s`, partner `1` value `t`; `x` is partner `0`'s final share.
`FB`, `SB` are the first and second best at the share `1/2`. All constraints are imposed at every
value of `[lo, hi]`, and the allocation rule below is defined at every real profile.

## 0. Files

| file | content |
|---|---|
| `Mechanism/ExAnteBudget.lean` | budget lemma for two agents (S1) |
| `Partnership/Law/Anchored.lean` | anchored envelope payments, rents (S2) |
| `Partnership/Law/Median.lean` | medians, the lower-half selector (S3) |
| `Partnership/Law/LayerCake.lean` | weighted layer cake, first best as an integral (S4) |
| `Partnership/Law/MedianSplit.lean` | the rule, its interim slopes (S5) |
| `Partnership/Law/MedianSplitGains.lean` | gains of the rule (S6) |
| `Partnership/Law/MedianSplitBudget.lean` | budget surplus, feasibility (S7) |
| `Analysis/IntervalRestrict.lean` | bounded measurable functions are interval integrable; restriction of an interval integral to a subinterval (used in S2, S6, S7) |
| `Analysis/PrimitiveSubst.lean` | substitution along a primitive (S8) |
| `Analysis/MonotonePair.lean`, `MonotonePairRefined.lean`, `MonotonePairBound.lean`, `SevenEighthsCubic.lean` | the scalar inequality (S9) |
| `Partnership/Law/SevenEighths.lean` | assembly (S10) |

S1-S7 and S8-S9 are independent of each other.

## S1. Budget lemma (two agents, any environment)

**Lemma 1.1** (`Mechanism.exists_isBIC_isIR_isBudgetBalanced_of_sum_expectedPayment_nonneg`).
If `M` is BIC and IR and `e := E[p₀ + p₁] ≥ 0` (`p_i` is what agent `i` pays), there is a BIC, IR,
ex post budget balanced mechanism with the same allocation rule.

*Proof.* Let `P_i(s)` be agent `i`'s interim expected payment. Put
`p₀'(θ) = P₀(θ₀) - P₁(θ₁) - E p₀`, `p₁' = -p₀'`. `P_i` is measurable and `P_i(θ_i)` is integrable
with integral `E p_i` (Fubini), so `p'` is an admissible payment rule. Its interim payments are
`P₀(s) - E p₁ - E p₀ = P₀(s) - e` and `P₁(s) - E p₀ + E p₀ = P₁(s)`. So every interim utility of
agent `0` rises by the constant `e ≥ 0` and those of agent `1` are unchanged: BIC and IR are
kept, and `p₀' + p₁' = 0` at every profile.

## S2. Anchored implementation

Fix a measurable rule `y`, a share `r` and an anchor `m ∈ ℝ`. `Q_i` is the interim slope of
partner `i` (`Q₀(s) = E_t y(s,t) - r`, `Q₁(t) = r - E_s y(s,t)`), defined at every real report.
The anchored mechanism charges partner `i` the envelope payment
`E[value | θ_i] - ∫_m^{θ_i} Q_i`, a function of the own report.

**Lemma 2.1** (`truthfulUtility_anchored`). `U_i(t) = ∫_m^t Q_i` on the type interval. (The
interim payment of an own-report payment is the payment; library envelope identity.)

**Lemma 2.2** (`anchored_isBIC`). If each `Q_i` is monotone on the type interval, the anchored
mechanism is BIC. (Library criterion with base point `lo_i`: `∫_m^t = ∫_{lo}^t + ∫_m^{lo}`.)

**Lemma 2.3** (`anchored_isIR`). If `Q_i ≤ 0` below `m` and `Q_i ≥ 0` above `m`, then `U_i ≥ 0`.

**Lemma 2.4** (`sum_expectedPayment_anchored`). With the rent `R_i := E[∫_m^{v_i} Q_i]`, the
expected payments sum to `G(y) - R₀ - R₁`, `G` the gains. (`E[payment_i] = E[value_i] - R_i` by
conditioning on the own type; the two expected values sum to the gains.)

**Proposition 2.5** (`gains_mem_feasibleGains_of_anchored`). Monotone slopes, the sign condition
at `m` and `R₀ + R₁ ≤ G(y)` imply `G(y) ∈ feasibleGains`. (2.2, 2.3, 2.4 and Lemma 1.1.)

**Lemma 2.6** (`rent_eq_intervalIntegral`, `rent_eq_intervalIntegral_ite`). If the law of
partner `i` is carried by `[c, d]`, then
`R_i = ∫_c^d Q_i(z) (1 - F_i⁻(z)) dz - ∫_c^m Q_i`, and for `m ∈ [c, d]`
`R_i = ∫_c^d Q_i(z) (1{m < z} - F_i⁻(z)) dz`. (`∫_m^t = ∫_c^t - ∫_c^m` and the library formula for
the expectation of a primitive.)

## S3. Medians and the selector

`a` is a median of `L` if `F⁻(a) ≤ 1/2 ≤ F(a)`. Medians exist (the least point with `2F ≥ 1`)
and lie in `[lo, hi]`. For a median `a`: `F ≥ 1/2` on `[a, ∞)`, `F ≤ 1/2` on `(-∞, a)`.

The lower-half selector: `ℓ(s) = 1` for `s < a`, `ℓ(a) = λ := (1/2 - F⁻(a)) / (F(a) - F⁻(a))`
(`0` if there is no atom at `a`), `ℓ(s) = 0` for `s > a`. Then `0 ≤ ℓ ≤ 1` and

**Lemma 3.1** (`integral_lowerSel`). `E ℓ = F⁻(a) + λ (F(a) - F⁻(a)) = 1/2` (without an atom,
`F⁻(a) = F(a) = 1/2`).

**Lemma 3.2** (`integral_lowerSel_mul_ite_le`, `..._lt`). `E[ℓ 1{s ≤ z}] = F(z)` for `z < a` and
`1/2` for `z ≥ a`; `E[ℓ 1{s < z}] = F⁻(z)` for `z ≤ a` and `1/2` for `z > a`.

**Lemma 3.3** (`cdfLeft_ae_eq_cdf`). `F⁻ = F` Lebesgue-almost everywhere (they differ only at
discontinuities of the monotone `F`, a countable set).

**Lemma 3.4** (`integral_ite_lt_mul_ite_le`). `P(u < s ≤ w) = F(w) - F(u)` for `u < w`, else `0`.

## S4. Weighted layer cake

**Lemma 4.1** (`integral_mul_mul_max`). For bounded measurable `φ`, `ψ` and `[c, d]` carrying
both laws,
`E[φ(s) ψ(t) (t - s)⁺] = ∫_c^d E[φ(s) 1{s ≤ z}] · E[ψ(t) 1{z < t}] dz`.
(`(t - s)⁺ = ∫_c^d 1{s ≤ z} 1{z < t} dz` for `s, t ∈ [c, d]`, Fubini, independence.)

**Lemma 4.2** (`firstBest_half_eq_intervalIntegral`).
`FB = (1/2) ∫_c^d [F (1 - H) + H (1 - F)] dz`. (4.1 with `φ = ψ = 1`, twice, and the first best
is affine in the share.)

## S5. The rule

Medians `a` of `L₀`, `b` of `L₁`, `a < m < b`; `ℓ` the selector of `(L₀, a)`, `k` the selector of
`(L₁, b)`. Partner `0`'s share at `(s, t)`:
`1` if `t ≤ s`; otherwise `1 - ℓ(s)` if `t ≤ m`; `k(t)` if `m < s`; `0` if `s ≤ m < t`.
(Efficient outside the regions `{s < t ≤ m}` and `{m < s < t}`. Inside them partner `1` gets the
asset only when `s` is in the lower half of `L₀` selected by `ℓ` (first region), resp. `t` is
outside the lower half of `L₁` selected by `k` (second region); otherwise partner `0` gets it. So
partner `0` gets the whole asset when `a < s < t ≤ m` and when `m < s < t < b`. The
cut `m` may be an atom: with `α = F(m)`, `β = H(m)` all formulas below are exact.)

**Lemma 5.0** (`interimSlope_splitRule_zero`, `interimSlope_splitRule_one`). At every real
report, `Q₀(s) = E[x(s, t)] - 1/2` and `Q₁(t) = 1/2 - E[x(s, t)]`, the expectation taken over the
other partner's value. (The share is measurable with values in `[0, 1]`.)

**Lemma 5.1** (interim slopes, four statements). With `α = F(m)`, `β = H(m)`:

* `Q₀(s) = β - ℓ(s)(β - H(s)) - 1/2` for `s ≤ m`; `Q₀(s) = 0` for `m < s < b`;
  `Q₀(s) = H(s) - 1/2` for `s ≥ b`.
* `Q₁(t) = F⁻(t) - 1/2` for `t ≤ a`; `Q₁(t) = 0` for `a < t ≤ m`;
  `Q₁(t) = F⁻(t) - 1/2 - k(t)(F⁻(t) - α)` for `t > m`.

*Proof.* By Lemma 5.0, integrate the share in the other coordinate: for `s ≤ m` it is
`1{t ≤ s} + (1 - ℓ(s))(1{t ≤ m} - 1{t ≤ s})`; for `s > m`, `1{t ≤ s} + k(t) - k(t) 1{t ≤ s}`
(Lemmas 3.1, 3.2); for `t ≤ m`, `1 - ℓ(s) 1{s < t}`; for `t > m`,
`1 - 1{s < t} + k(t)(1{s < t} - 1{s ≤ m})`.

**Lemma 5.2** (monotonicity and signs). `Q₀`, `Q₁` are nondecreasing on `ℝ`, `≤ 0` below `m` and
`≥ 0` above `m`. (`β ≤ 1/2 ≤ α`; `ℓ`, `k` are nonincreasing with values in `[0, 1]`;
`F⁻ ≤ 1/2` on `(-∞, a]`, `H ≥ 1/2` on `[b, ∞)`, `F⁻(t) ≥ α` for `t > m`.)
Monotonicity is proved separately on `(-∞, m]` and on `[m, ∞)`
(`monotoneOn_interimSlope_splitRule_zero_Iic`, `..._zero_Ici`, `..._one_Iic`, `..._one_Ici`; the
piece of `Q₀` on `[m, ∞)` uses `m < b`, the piece of `Q₁` on `[m, ∞)` uses `a < m`), and the two
pieces are joined at `m` (mathlib `MonotoneOn.Iic_union_Ici`).

## S6. Gains

`X = 2F - 1`, `Y = 1 - 2H`, `J = ∫_a^b XY`, `K(m) = Y(m) ∫_a^m X + X(m) ∫_m^b Y`.

**Lemma 6.1** (`gains_splitRule_eq_sub`). `G = FB - E[(1-ℓ(s)) 1{s ≤ m} 1{t ≤ m} (t-s)⁺]
- E[1{m < s} k(t) 1{m < t} (t-s)⁺]`. (Pointwise in the four regions.)

**Lemma 6.2** (`integral_lossLow`, `integral_lossHigh`). The two losses are
`∫_a^m (F - 1/2)(β - H) dz` and `∫_m^b (F - α)(1/2 - H) dz`. (Lemma 4.1; the inner expectations
are `(F(z) - 1/2) 1{z ≥ a}` and `(β - H(z)) 1{z < m}`, resp. `(F(z) - α) 1{z > m}` and
`(1/2 - H(z)) 1{z < b}`, by Lemmas 3.2, 3.4. The integrand over `[c, d]` vanishes on `(c, a)` and
`(m, d)`, resp. on `(c, m)` and `(b, d)`: `intervalIntegral_eq_of_eq_on_Ioo`.)

**Proposition 6.3** (`gains_splitRule`). `G = FB - (J - K(m)) / 4`.
(`(F - 1/2)(β - H) = X (Y - Y(m)) / 4`, `(F - α)(1/2 - H) = (X - X(m)) Y / 4`.)

## S7. Budget

Take `[c, d] = [min lo, max hi]`. By 6.1, 6.2, 4.2, `G = ∫_c^d γ` with
`γ = (F(1-H) + H(1-F))/2 - 1{a < z ≤ m}(F - 1/2)(β - H) - 1{m < z ≤ b}(F - α)(1/2 - H)`
(`gains_splitRule_eq_intervalIntegral`; the two loss integrals are moved to `[c, d]` with
`intervalIntegral_ite_mem_Ioc`). Write `ρ(z) = Q₀(z)(1{m<z} - F⁻(z)) + Q₁(z)(1{m<z} - H⁻(z))`
(`rentDensity`). Both `γ` and `ρ` are measurable and bounded, hence integrable on every interval
(`intervalIntegrable_gainDensity`, `intervalIntegrable_rentDensity`,
`intervalIntegrable_of_abs_le`).

**Lemma 7.1** (four regions). Let `z` be an atom of neither law (only `F⁻(z) = F(z)` is used on
`(a, m)`, only `H⁻(z) = H(z)` on `(m, b)`). Then

* `ρ + FH = γ` for `z < a` (`rentDensity_add_of_lt_left`, uses `a < m`);
* `ρ + β/2 = γ` for `a < z < m` (`rentDensity_add_of_mem_Ioo_left`);
* `ρ + (1 - α)/2 = γ` for `m < z < b` (`rentDensity_add_of_mem_Ioo_right`);
* `ρ + (1-F)(1-H) = γ` for `z > b` (`rentDensity_add_of_right_lt`, uses `m < b`).

Hence `ρ(z) ≤ γ(z)` at every `z ∉ {a, m, b}` that is an atom of neither law
(`rentDensity_le_gainDensity`), and therefore for Lebesgue-almost every `z`
(`ae_rentDensity_le_gainDensity`, Lemma 3.3).

**Lemma 7.2** (`rent_add_rent_eq_intervalIntegral`). For `a ≤ m ≤ b`, `R₀ + R₁ = ∫_c^d ρ`.
(Lemma 2.6 for both partners; `c ≤ a ≤ m ≤ b ≤ d`.)

**Proposition 7.3** (`rent_add_rent_le_gains`, `splitRule_gains_mem_feasibleGains`).
`R₀ + R₁ ≤ G`, so by Proposition 2.5 and Lemma 5.2, `FB - (J - K(m))/4 ∈ feasibleGains` for
every `m ∈ (a, b)`. (Lemma 7.2, `G = ∫_c^d γ`, Lemma 7.1 almost everywhere.)

## S8. Substitution along a primitive

**Lemma 8.1** (`integral_comp_primitive_mul`). Let `g` be measurable, locally integrable and
continuous off a countable set, `V(z) = ∫_a^z g`, and `Φ' = φ` continuous. Then
`∫_{z₁}^{z₂} φ(V(z)) g(z) dz = Φ(V(z₂)) - Φ(V(z₁))`. (`Φ ∘ V` is continuous and has derivative
`φ(V) g` off the countable set; fundamental theorem of calculus with countably many exceptional
points.) A product of a nondecreasing and a nonincreasing function is such a `g`.

## S9. The scalar inequality

Data (`MonotonePair a b X Y M`): `a < b`, `X` nondecreasing, `Y` nonincreasing, both in `[0, 1]`
on `(a, b)`, and `Y(z) ∫_a^z X + X(z) ∫_z^b Y ≤ M` for all `z ∈ (a, b)`. Write `g = XY`,
`V(z) = ∫_a^z g`, `J = V(b)`, `T = b - a`.

**Theorem 9.0** (`MonotonePair.seven_mul_sub_eight_mul_le`). `7J - 8M ≤ T`.

**Lemma 9.1.** `V ≤ ∫_a^z X`, `J - V ≤ ∫_z^b Y` (as `0 ≤ X, Y ≤ 1`), hence
`V Y + (J - V) X ≤ M` on `(a, b)`, and `M ≥ 0`.

**Lemma 9.2** (middle). `4 V (J - V) g ≤ M²`. (`(p + q)² ≥ 4pq` with `p = VY`, `q = (J-V)X`.)

**Lemma 9.3** (`two_thirds_cube_le`). `(2/3) J³ ≤ M² T`. (Integrate 9.2 with Lemma 8.1,
`Φ(v) = 2Jv² - (4/3)v³`.) In particular `J > 0` implies `M > 0`.

**Lemma 9.4a** (`weight_mul_le`; real numbers only). Let `0 < M`, `0 ≤ v ≤ M/2`,
`x, y ∈ [0, 1]`, `v ≤ A`, `B₀ ≤ B`, `yA + xB ≤ M`. If `W (M - v) ≤ M³ B₀` then `W xy ≤ M³`.
*Proof.* `yv + xB₀ ≤ M` gives `B₀ xy ≤ My - vy² ≤ M - v` because `(1 - y)(M - v(1 + y)) ≥ 0`. So
`W (M - v) xy ≤ M³ B₀ xy ≤ M³ (M - v)` and `M - v > 0`.

**Lemma 9.4b** (`plain_weight_mul_sub_le`, `refined_weight_mul_sub_le`; real numbers only). For
`M ≤ J`, `v ≥ 0`: `[M³ + (J - M)(M² + Mv + v²)](M - v) ≤ M³ (J - v)` (the difference is
`(J - M)v³`). For `0 < M ≤ J`, `v ≥ 0`:
`[M³ + (J - M)(M² + Mv + v²) + M(J - M - v)²/2](M - v) ≤ M³ ((J - v)² + M²)/(2M)` (the difference
is `(J - M)v³ + Mv(J - M - v)²/2`).

**Lemma 9.4** (ends). Let `0 < M ≤ J`. If `V(z) ≤ M/2` then
`[M³ + (J - M)(M² + MV + V²)] g ≤ M³`; symmetrically with `J - V` in place of `V` when
`V(z) ≥ J - M/2`.
*Proof.* Lemma 9.4a with `v = V`, `x = X`, `y = Y`, `A = ∫_a^z X`, `B = ∫_z^b Y`, `B₀ = J - V`
(Lemma 9.1) and Lemma 9.4b. At the other end: `v = J - V`, `x = Y`, `y = X`, `A = ∫_z^b Y`,
`B = ∫_a^z X`, `B₀ = V`.

**Lemma 9.5** (refinement). Let `M > 0`. If `V(z) ≤ J - M` then
`∫_z^b Y ≥ ((J - V)² + M²) / (2M)`; if `V(z) ≥ M` then `∫_a^z X ≥ (V² + M²) / (2M)`.
*Proof.* Take `z₀ ≥ z` with `V(z₀) = J - M`. On `(z, z₀)`, `X ∫_w^b Y ≤ M` and
`∫_w^b Y ≥ J - V(w)` give `(J - V) g ≤ M Y`; integrate with Lemma 8.1:
`((J - V(z))² - M²)/2 ≤ M ∫_z^{z₀} Y`. Add `∫_{z₀}^b Y ≥ J - V(z₀) = M`.

**Lemma 9.6** (refined ends). Let `M > 0`, `3M ≤ 2J`. If `V(z) ≤ M/2` then
`[M³ + (J - M)(M² + MV + V²) + M (J - M - V)²/2] g ≤ M³`; symmetrically at the other end.
*Proof.* As 9.4 with `B₀ := ((J - V)² + M²)/(2M) = (J - V) + (J - M - V)²/(2M) ≤ ∫_z^b Y`
(Lemma 9.5, `V ≤ M/2 ≤ J - M`) and the second inequality of Lemma 9.4b; at the other end
`B₀ := (V² + M²)/(2M) ≤ ∫_a^z X` (Lemma 9.5, `M ≤ J - M/2 ≤ V`) and `v = J - V`.

**Lemma 9.7** (three pieces). Choose `z₁ ≤ z₂` with `V(z₁) = M/2`, `V(z₂) = J - M/2`
(`exists_cuts`: intermediate values of the continuous nondecreasing `V`; then `V ≤ M/2` on
`(a, z₁)` and `V ≥ J - M/2` on `(z₂, b)`). With
`κ = 1` if `3M ≤ 2J` and `κ = 0` otherwise, Lemma 8.1 gives

* `M⁴/2 + (2/3)(J - M)M³ + κ M [(J - M)³ - (J - 3M/2)³]/6 ≤ M³ (z₁ - a)`, and the same bound
  for `M³ (b - z₂)`;
* `(2/3)J³ - JM² + M³/3 ≤ M² (z₂ - z₁)`.

Adding the two end bounds and `M` times the middle bound (`three_pieces`):
`2J³ + JM² + κ[(J-M)³ - (J-3M/2)³] ≤ 3M²T`.

**Lemma 9.8** (cubics). `16 + 12c - 190c² + 211c³ > 0` on `[0, 1]`;
`2 - 20c² + 24c³ ≥ 0` for `c ≥ 2/3`; homogeneous forms
`16J³ + 12J²M - 190JM² + 211M³ ≥ 0` (`0 ≤ M ≤ J`), `2J³ - 20JM² + 24M³ ≥ 0` (`0 ≤ 2J ≤ 3M`).
(Bernstein coefficients of the first cubic: `16, 18, 25/6, 7/8` on `[0, 1/2]`;
`7/8, 47/144, 61/864, 397/1728` on `[1/2, 7/12]`; `397/1728, 7/18, 26/27, 56/27` on
`[7/12, 2/3]`; for `c ≥ 2/3`, with `d = c - 2/3`, it is `56/27 + 40d + 232d² + 211d³`. One lemma per interval:
`cubic_pos_of_le_half`, `cubic_pos_of_half_le_of_le`, `cubic_pos_of_seven_twelfths_le_of_le`,
`cubic_pos_of_two_thirds_le`.) Consequences for real numbers (`seven_mul_sub_le_of_refined`,
`seven_mul_sub_le_of_plain`): if `0 < M ≤ J` and `2J³ + JM² + (J-M)³ - (J-3M/2)³ ≤ 3M²T` then
`7J - 8M ≤ T`; if `0 < M`, `0 ≤ 2J ≤ 3M` and `2J³ + JM² ≤ 3M²T` then `7J - 8M ≤ T` (eight times,
resp. one times, the difference `2J³ + JM² + κ[…] - 3M²(7J - 8M)` is the homogeneous cubic).

*Proof of 9.0.* If `M ≥ J` then `7J - 8M ≤ 0 < T`. Otherwise `M > 0` by 9.3. Summing 9.7,
`3M²T ≥ 2J³ + JM² + κ[(J-M)³ - (J-3M/2)³]`, and `3M²(7J - 8M)` is at most the right side by 9.8.

## S10. Assembly

**Lemma 10.1** (`firstBest_half_ge`). For medians `a < b`: `FB ≥ (T + J)/4`.
(Lemma 4.2; the integrand is `≥ 0` and equals `(1 + XY)/2` on `(a, b)`.)

**Lemma 10.2** (`monotonePair_split`). `(a, b, X, Y, M)` with `M := J - 4(FB - SB)` is a
`MonotonePair`: `X ≥ 0` on `[a, ∞)`, `Y ≥ 0` on `(-∞, b)`, and Proposition 7.3 with 6.3 gives
`FB - (J - K(z))/4 ≤ SB` for every `z ∈ (a, b)`.

**Theorem 10.3** (`seven_eighths_mul_firstBest_le_secondBest`). `(7/8) FB ≤ SB`.
*Proof.* Take medians `a`, `b`. If `a = b`, `SB = FB` (library, common quantile). If `b < a`
exchange the partners. If `a < b`: 9.0 and 10.2 give `32(FB - SB) ≤ T + J ≤ 4 FB`.

**Corollary 10.4** (`seven_eighths_le_rho_half`). `7/8 ≤ rho (1/2)`.

## Differences from the written proof

* The cut may be any point of `(a, b)`; no supremum or limiting argument is needed.
* One selector is used for both partners (`h = 1 - k`).
* The scalar bound uses the unnormalized variable `V`, a truncated geometric series in place of
  `log 2 ≥ 2/3`, and a single integration in place of the exponential bound.
