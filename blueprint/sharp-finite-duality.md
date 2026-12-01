# Finite instances at equal shares: rents at anchor weights and the duality step

Target (`Auctions/Partnership/Finite/Duality.lean`): for a finite instance `I`,

    if for every κ ≥ 0 and all anchor weights M₀, M₁ some rule y with nondecreasing interim
    net shares has  I.lagrangian κ M₀ M₁ y ≥ c,  then  c ≤ I.secondBest.

The second target (`Auctions/Partnership/Finite/Rent.lean`) is the characterization of the rules
that admit feasible utilities: a rule with nondecreasing interim net shares is feasible if and
only if its gains cover the two rents at all anchor weights.

The model is `Auctions/Partnership/Finite/Model.lean`. Strong duality of linear programming is
not used: the budget multiplier comes from a separation in the plane, and the exchange of
"for all anchor weights" and "some rule" from Sion's minimax theorem
(`Sion.exists_isSaddlePointOn` in mathlib).

Notation for one side. Types `0, …, N - 1`; values `v` (increasing); probabilities `w`
(positive, sum one); `F_h = w_0 + … + w_h` (`cum w h`); gaps `d_h = v_{h+1} - v_h` for
`h < N - 1`; interim net shares `X`. Anchor weights `M` are nonnegative with sum one
(`anchors N`); `D_h = cum M h - F_h` (`gap w M h`); `D⁺ = max D 0`, `D⁻ = max (-D) 0`. The rent
is

    R(X; M) = Σ_{h < N-1} d_h [ D_h⁺ X_h - D_h⁻ X_{h+1} ]            (`sideRent v w M X`).

A utility vector `u` is *admissible for `X`* if `u ≥ 0` and
`u_i ≥ u_{i'} + X_{i'} (v_i - v_{i'})` for all `i, i'`.

For an instance: partner `0` has `(a, p)`, partner `1` has `(b, q)`; a rule is a matrix `y`;
`X = slope₀ y`, `X' = slope₁ y`; `G(y)` are the gains, `R₀(y; M₀) = R(X; M₀)` for `(a, p)` and
`R₁(y; M₁) = R(X'; M₁)` for `(b, q)`;
`L(κ, M₀, M₁; y) = G(y) + κ (G(y) - R₀(y; M₀) - R₁(y; M₁))`. `𝒴` is the set of rules with values
in `[0, 1]` and `X`, `X'` nondecreasing (`monotoneRules`).

## 0. Files

| File | Content |
|---|---|
| `Partnership/Finite/Cum.lean` | cumulative sums, summation by parts (S1) |
| `Partnership/Finite/SideRent.lean` | the rent as a function of `X` and of `M`; adjacent incentive constraints (S2) |
| `Partnership/Finite/RentUtility.lean` | the cheapest utility vector (S3) |
| `Partnership/Finite/RentAnchor.lean` | the anchor weights that attain the rent (S4) |
| `Partnership/Finite/Rent.lean` | anchors, weak duality, attainment, concavity, feasibility (S5) |
| `Partnership/Finite/SecondBest.lean` | the second best is a supremum of a nonempty bounded set (S6) |
| `Partnership/Finite/Rules.lean`, `RulesTopology.lean` | `𝒴` is convex and compact; affine and continuous dependence on the rule (S7) |
| `Analysis/PlanarSeparation.lean` | a multiplier from strict separation in the plane; a closed set of the plane from a compact family (S8) |
| `Partnership/Finite/Saddle.lean` | the minimax step (S9) |
| `Partnership/Finite/Duality.lean` | the attainable set and the target (S10) |

S1-S4, S6, S7 and S8 do not depend on one another beyond the definitions (S2 uses S1, S3 uses
S2, S4 uses S3; S7 uses the statements of S2 and S6). S5 uses S1-S4. S9 uses S5 and S7. S10
uses S5-S9.

## S1. Cumulative sums

**Lemma 1.1** (`ext_cum`, `ext_cum_pred`). For `h < N`, `cum w h = Σ_{j ≤ h} w_j` as a sum over
`range (h + 1)`, and the last cumulative sum is the total.

*Proof.* Reindex the sum over `{j : Fin N | j ≤ h}` by `j ↦ (j : ℕ)`. ∎

**Lemma 1.1a** (`ext_le_ext_succ`, `sum_univ_eq_sum_range_ext`, `sum_filter_le_eq_ext_cum`,
`sum_filter_lt_eq`). With `ext` the extension by zero: for `X` nondecreasing and `h + 1 < N`,
`ext X h ≤ ext X (h + 1)`; `Σ_i f_i = Σ_{i ∈ range N} ext f i`; for `h < N`,
`Σ_{i ≤ h} w_i = F_h`, and if `Σ w = 1` then `Σ_{i > h} w_i = 1 - F_h`.

*Proof.* The definitions; the last one because the two sets of types partition all types. ∎

These four statements carry the conversions between sums over `Fin N` with a filter and sums
over `range` of the extension by zero, which Lemmas 1.1, 1.2 and 3.4 would otherwise repeat.

**Lemma 1.2** (`sum_sub_mul_eq_sum_gap`, summation by parts). If `Σ w = Σ M` then for every `u`

    Σ_i (w_i - M_i) u_i = Σ_{h < N-1} D_h (u_{h+1} - u_h).

*Proof.* Abel summation for `c = w - M`: `Σ_{i<N} u_i c_i = u_{N-1} C_{N-1} - Σ_{h<N-1}
(u_{h+1} - u_h) C_h` with `C_h = Σ_{j ≤ h} c_j = -D_h` and `C_{N-1} = Σ w - Σ M = 0`. ∎

**Lemma 1.3** (`cum_mono`, `cum_mem_Icc`). For `w ≥ 0`, `cum w` is nondecreasing; for anchor
weights `M`, `0 ≤ cum M i ≤ 1`.

**Lemma 1.4** (`cum_diff`). For every sequence `C`, the sequence `M_i = C_i - C_{i-1}`
(`C_{-1} = 0`) has `cum M = C`. *Proof.* Telescoping, by induction on the index. ∎

**Lemma 1.5** (`gap_combo`). For `s + t = 1`, `gap w (s M + t M') = s gap w M + t gap w M'`.

## S2. The rent as a function of its arguments

**Lemma 2.1** (`max_mul_sub_max_neg_mul`). For `a ≤ b`, `D⁺ a - D⁻ b = min (D a, D b)`.

*Proof.* If `D ≥ 0` the left side is `D a ≤ D b`; if `D ≤ 0` it is `D b ≤ D a`. ∎

**Lemma 2.2** (`mul_max_sub_le`). If `a d ≤ δ ≤ b d` then `d (D⁺ a - D⁻ b) ≤ D δ`.

*Proof.* If `D ≥ 0` the left side is `D (a d) ≤ D δ`; if `D ≤ 0` it is `D (b d) ≤ D δ`. ∎

**Lemma 2.2a** (`min_mul_combo_le`). For `s, t ≥ 0` and all `D, D', a, b`,
`s min (D a, D b) + t min (D' a, D' b) ≤ min ((s D + t D') a, (s D + t D') b)`.

*Proof.* `(s D + t D') a = s (D a) + t (D' a)` is at least the left side, and the same with
`b`. ∎

**Lemma 2.2b** (`sideRent_eq_sum_min`). For `X` nondecreasing,
`R(X; M) = Σ_{h < N-1} d_h min (D_h X_h, D_h X_{h+1})`.

*Proof.* Lemma 2.1 in every term, with `X_h ≤ X_{h+1}` (Lemma 1.1a). ∎

**Lemma 2.3** (`sideRent_combo`, `continuous_sideRent_anchor`, `continuous_sideRent_share`).
`R(X; M)` is linear in `X`, and continuous in `M` and in `X`.

*Proof.* A finite sum of products of coordinates of `X` with continuous functions of `M`
(`max` of affine functions of the coordinates). ∎

**Lemma 2.4** (`le_sub_of_adjacent`, `sub_le_of_adjacent`, `ic_of_adjacent`). Let `v` and `X` be
nondecreasing and `X_h d_h ≤ u_{h+1} - u_h ≤ X_{h+1} d_h` for all `h < N - 1`. Then
`u_i ≥ u_{i'} + X_{i'} (v_i - v_{i'})` for all `i, i'`.

*Proof.* For `i' ≤ i`: `u_i - u_{i'} = Σ_{i' ≤ h < i} (u_{h+1} - u_h) ≥ Σ X_h d_h ≥ X_{i'}
(v_i - v_{i'})`, by induction on `i - i'`. For `i ≤ i'`: `u_{i'} - u_i ≤ Σ_{i ≤ h < i'} X_{h+1} d_h
≤ X_{i'} (v_{i'} - v_i)`. ∎

## S3. The cheapest utility vector

Let `X` be nondecreasing. Put `θ_h = max (X_h, min (X_{h+1}, 0))` (`slopeChoice X h`; at the
last type the missing neighbour counts as `0`): the point of `[X_h, X_{h+1}]` nearest to zero.
Define

    u_i = Σ_{h < N-1} d_h ( θ_h⁺ if h < i,  θ_h⁻ if h ≥ i )            (`rentUtility v X i`).

**Lemma 3.1** (`ext_le_slopeChoice`, `slopeChoice_le`, `slopeChoice_mono`).
`X_h ≤ θ_h ≤ X_{h+1}` for `h < N - 1`, and `θ` is nondecreasing on `0, …, N - 1`.

*Proof.* The first two are immediate from `X_h ≤ X_{h+1}`. For `h < h'`:
`θ_h ≤ X_{h+1} ≤ X_{h'} ≤ θ_{h'}`. ∎

**Lemma 3.2** (`rentUtility_nonneg`, `rentUtility_succ_sub`). `u ≥ 0`, and
`u_{h+1} - u_h = d_h θ_h` for `h < N - 1`.

*Proof.* Every term of `u_i` is a product of nonnegative numbers. The sums for `u_{h+1}` and
`u_h` differ only in the term `h`, by `d_h (θ_h⁺ - θ_h⁻) = d_h θ_h`. ∎

**Lemma 3.3** (`rentUtility_ic`). `u` is admissible for `X`. *Proof.* Lemmas 2.4, 3.1, 3.2. ∎

**Lemma 3.4** (`sum_mul_rentUtility`). If `Σ w = 1` then

    Σ_i w_i u_i = Σ_{h < N-1} d_h [ θ_h⁺ (1 - F_h) + θ_h⁻ F_h ].

*Proof.* Exchange the sums: the increment `h` is counted with `θ_h⁺` by the types `i > h`, of
total weight `1 - F_h`, and with `θ_h⁻` by the types `i ≤ h`, of total weight `F_h`
(Lemma 1.1a). ∎

## S4. The anchor weights that attain the rent

Let `C_h = 0` if `θ_h < 0`, `C_h = 1` if `θ_h > 0`, `C_h = F_h` if `θ_h = 0` (`rentCum w X h`),
and `M*_i = C_i - C_{i-1}` (`rentAnchor w X`). When `X_h < 0 < X_{h+1}` for some `h`, the weight
`M*` is positive at both `h` and `h + 1` (a split anchor).

**Lemma 4.1** (`rentCum_mono`, `ext_rentCum_pred`, `rentAnchor_mem_anchors`, `cum_rentAnchor`).
`C` is nondecreasing with `C_{N-1} = 1`; hence `M*` is a vector of anchor weights with
`cum M* = C`.

*Proof.* `θ` is nondecreasing (Lemma 3.1) and `0 ≤ F_h ≤ 1` is nondecreasing, so `C` runs
through `0`, then values `F_h`, then `1`. At the last type `θ_{N-1} = max (X_{N-1}, 0) ≥ 0`, and
`F_{N-1} = 1`. The rest is Lemma 1.4 and Lemma 1.1. ∎

**Lemma 4.2** (`rent_term_eq`, `sideRent_rentAnchor`).

    R(X; M*) = Σ_{h < N-1} d_h [ θ_h⁺ (1 - F_h) + θ_h⁻ F_h ].

*Proof.* Termwise, with `D_h = C_h - F_h`. If `θ_h < 0` then `X_{h+1} < 0`, `θ_h = X_{h+1}` and
`D_h = -F_h ≤ 0`: both brackets are `-F_h X_{h+1}`. If `θ_h > 0` then `X_h > 0`, `θ_h = X_h` and
`D_h = 1 - F_h ≥ 0`: both are `(1 - F_h) X_h`. If `θ_h = 0` then `D_h = 0` and both vanish. ∎

## S5. Rents: weak duality, attainment, concavity, feasibility

**Lemma 5.1** (`convex_anchors`, `isCompact_anchors`, `anchors_nonempty`). The set of anchor
weights is convex and compact, and nonempty for `N ≥ 1`.

*Proof.* It is closed and contained in the box `[0, 1]^N`; a point mass is an element. ∎

**Lemma 5.2** (`sideRent_le_sum`, weak duality). Let `Σ w = 1`, `M` anchor weights and `u`
admissible for `X`. Then `R(X; M) ≤ Σ_i w_i u_i`.

*Proof.* `Σ w u ≥ Σ (w - M) u` since `M, u ≥ 0`. By Lemma 1.2 the right side is
`Σ_h D_h (u_{h+1} - u_h)`. The constraints for the pairs `(h + 1, h)` and `(h, h + 1)` give
`X_h d_h ≤ u_{h+1} - u_h ≤ X_{h+1} d_h`, so each term is at least `d_h (D_h⁺ X_h - D_h⁻ X_{h+1})`
by Lemma 2.2. Neither the order of `v` nor the sign of `w` is used. ∎

**Lemma 5.3** (`exists_sum_eq_sideRent`, attainment). For `v` increasing, `w > 0` with sum one
and `X` nondecreasing, there are `u` admissible for `X` and anchor weights `M` with
`Σ w u = R(X; M)`.

*Proof.* `u` of S3 and `M*` of S4: Lemmas 3.2, 3.3, 3.4, 4.1, 4.2. ∎

**Lemma 5.4** (`concaveOn_sideRent`). For `v` and `X` nondecreasing, `M ↦ R(X; M)` is concave
on the anchor weights.

*Proof.* By Lemma 2.2b each bracket is `min (D_h X_h, D_h X_{h+1})`, a minimum of two functions
that are affine in `M` (Lemma 1.5), hence concave in `M` (Lemma 2.2a); it is multiplied by
`d_h ≥ 0` and summed. ∎

**Lemma 5.5** (`Instance.monotone_slope_of_isFeasible`). The rule of a feasible triple is in
`𝒴`.

*Proof.* Adding the incentive constraints for `(i, i')` and `(i', i)` gives
`(a_{i'} - a_i)(X_{i'} - X_i) ≥ 0`. ∎

**Theorem 5.6** (`Instance.exists_isFeasible_iff`). For `y ∈ 𝒴`: feasible utilities exist if and
only if `R₀(y; M₀) + R₁(y; M₁) ≤ G(y)` for all anchor weights `M₀`, `M₁`.

*Proof.* If `(y, u₀, u₁)` is feasible, Lemma 5.2 for each partner and the budget inequality give
the bound. Conversely take `(u₀, M₀)` and `(u₁, M₁)` from Lemma 5.3; then
`Σ p u₀ + Σ q u₁ = R₀(y; M₀) + R₁(y; M₁) ≤ G(y)`. ∎

## S6. The second best

**Lemma 6.1** (`Instance.pos_left`, `pos_right`). `n, m ≥ 1`, since the probabilities sum to one.

**Lemma 6.2** (`Instance.gains_le_fb`). For a rule with values in `[0, 1]`, `G(y) ≤ FB`.

*Proof.* `|y - 1/2| ≤ 1/2`, termwise. ∎

**Lemma 6.3** (`Instance.isFeasible_half`, `gains_half`, `slope₀_half`, `slope₁_half`). The rule
`y ≡ 1/2` has zero net shares and zero gains, and is feasible with zero utilities.

**Corollary 6.4** (`zero_mem_feasibleGains`, `bddAbove_feasibleGains`, `gains_le_secondBest`,
`secondBest_nonneg`, `secondBest_le_fb`). The set of feasible gains contains `0` and is bounded
by `FB`; so `G(y) ≤ SB` for every feasible rule, and `0 ≤ SB ≤ FB`.

## S7. The set of rules

**Lemma 7.1** (`slope₀_combo`, `slope₁_combo`, `gains_combo`, `rent₀_combo`, `rent₁_combo`,
`lagrangian_combo`). For `s + t = 1`, the net shares, the gains, the rents at fixed anchor
weights and the Lagrangian of `s y + t y'` are the same combinations of those of `y` and `y'`.

*Proof.* The net shares and the gains are affine in `y`; the rent is linear in the net shares
(Lemma 2.3). ∎

**Lemma 7.2** (`half_mem_monotoneRules`, `convex_monotoneRules`, `isClosed_monotoneRules`,
`isCompact_monotoneRules`; `continuous_slope₀`, `continuous_slope₁`, `continuous_gains`,
`continuous_rent₀`, `continuous_rent₁`, `continuous_lagrangian_rule`). `𝒴` is a nonempty convex
compact set, and the net shares, gains, rents and the Lagrangian are continuous in the rule.

*Proof.* `𝒴` is cut out of the box `[0, 1]^{n × m}` by finitely many weak inequalities between
affine continuous functions. ∎

## S8. A multiplier from strict separation in the plane

**Lemma 8.1** (`exists_strict_separation_of_isClosed`). A point `x` outside a closed convex set
`H ⊆ ℝ²` is strictly separated from it: there are `A, B, u` with `z₁ A + z₂ B < u` on `H` and
`u < x₁ A + x₂ B`.

*Proof.* `geometric_hahn_banach_closed_point`, and a continuous linear functional on `ℝ²` is
`z ↦ z₁ f(1, 0) + z₂ f(0, 1)`. ∎

**Lemma 8.2** (`exists_multiplier_of_isClosed_convex`). Let `H ⊆ ℝ²` be closed, convex, a lower
set in both coordinates, with `(0, 0) ∈ H` and `(c, 0) ∉ H`. Then some `κ ≥ 0` has
`z₁ + κ z₂ < c` for all `z ∈ H`.

*Proof.* Separate `(c, 0)` from `H`: `z₁ A + z₂ B < u < c A` on `H`. From `(0, 0) ∈ H`, `u > 0`.
If `A < 0` then `(u / A, 0) ∈ H` (lower set) and the inequality fails there; so `A ≥ 0`, and
likewise `B ≥ 0`. Since `c A > u > 0`, `A > 0`. Divide by `A` and put `κ = B / A`. ∎

**Lemma 8.3** (`isClosed_setOf_exists_le`). Let `K` be a compact subset of a topological space,
`f` continuous and `g_i`, `i ∈ S`, a family of continuous functions. The set of pairs `(z₁, z₂)`
such that some `y ∈ K` has `z₁ ≤ f(y)` and `z₂ ≤ g_i(y)` for all `i ∈ S` is closed in `ℝ²`.

*Proof.* The set of `(y, z) ∈ K × ℝ²` with `z₁ ≤ f(y)` and `z₂ ≤ g_i(y)` for all `i ∈ S` is
closed, as an intersection of closed sets; the set of the statement is its image under the
projection to `ℝ²`, which is a closed map because `K` is compact
(`isClosedMap_snd_of_compactSpace`). ∎

## S9. The minimax step

Fix `κ ≥ 0`.

**Lemma 9.1** (`concaveOn_lagrangian_rule`, `convexOn_lagrangian_anchors`,
`continuous_lagrangian_anchors`). `L` is affine and continuous in `y`; for `y ∈ 𝒴` it is convex
and continuous in `(M₀, M₁)` on the product of the two sets of anchor weights.

*Proof.* Lemmas 7.1, 7.2 for the rule. For the anchors: `-κ R₀(y; ·)` and `-κ R₁(y; ·)` are
convex by Lemma 5.4 (the net shares of `y ∈ 𝒴` are nondecreasing) and continuous by
Lemma 2.3. ∎

**Theorem 9.2** (`exists_isSaddlePointOn_lagrangian`). There are anchor weights `(M₀*, M₁*)` and
`y* ∈ 𝒴` with `L(κ, M₀*, M₁*; y) ≤ L(κ, M₀, M₁; y*)` for all anchor weights `(M₀, M₁)` and all
`y ∈ 𝒴`.

*Proof.* Sion's minimax theorem in saddle point form: both sets are nonempty, convex and compact
(Lemmas 5.1, 6.1, 7.2); `L` is lower semicontinuous and quasiconvex in the anchors, upper
semicontinuous and quasiconcave in the rule (Lemma 9.1). ∎

**Corollary 9.3** (`exists_forall_le_lagrangian`). If for all anchor weights `(M₀, M₁)` some
`y ∈ 𝒴` has `L(κ, M₀, M₁; y) ≥ c`, then some `y* ∈ 𝒴` has `L(κ, M₀, M₁; y*) ≥ c` for all anchor
weights.

*Proof.* Apply the hypothesis at `(M₀*, M₁*)` and the saddle inequality. ∎

## S10. The attainable set and the target

Let `H` (`Instance.attainable`) be the set of pairs `(g, s)` such that some `y ∈ 𝒴` has
`g ≤ G(y)` and `s ≤ G(y) - R₀(y; M₀) - R₁(y; M₁)` for all anchor weights `M₀`, `M₁`.

**Lemma 10.1** (`mem_attainable_of_le`, `zero_mem_attainable`, `convex_attainable`,
`isClosed_attainable`). `H` is a lower set, contains `(0, 0)`, and is convex and closed.

*Proof.* Lower set: by definition. Origin: `y ≡ 1/2` has zero gains and zero net shares, hence
zero rents. Convex: for fixed anchor weights the gains and the rents are affine in `y`
(Lemma 7.1) and `𝒴` is convex. Closed: Lemma 8.3 with `K = 𝒴` (compact), `f = G` and the
family `y ↦ G(y) - R₀(y; M₀) - R₁(y; M₁)` indexed by the pairs of anchor weights; these
functions are continuous (Lemma 7.2). ∎

**Lemma 10.2** (`fst_le_secondBest_of_mem_attainable`). If `(g, s) ∈ H` and `s ≥ 0` then
`g ≤ SB`.

*Proof.* The rule `y` of the definition satisfies `R₀ + R₁ ≤ G(y)` at all anchor weights, so it
is feasible by Theorem 5.6, and `g ≤ G(y) ≤ SB` by Corollary 6.4. ∎

**Lemma 10.3** (`exists_isMaxOn_sideRent`, `exists_mem_attainable`). For every `y ∈ 𝒴` there are
anchor weights `M₀`, `M₁` with `(G(y), G(y) - R₀(y; M₀) - R₁(y; M₁)) ∈ H`.

*Proof.* Take maximizers of the two rents over the anchor weights (a continuous function on a
nonempty compact set, Lemmas 2.3, 5.1, 6.1). ∎

**Lemma 10.4** (`exists_multiplier_lt`). If `SB < c`, some `κ ≥ 0` has `g + κ s < c` on `H`.

*Proof.* `(c, 0) ∉ H` by Lemma 10.2; apply Lemma 8.2 with Lemma 10.1. ∎

**Theorem 10.5** (`Instance.le_secondBest_of_forall_lagrangian`). If for every `κ ≥ 0` and all
anchor weights `M₀`, `M₁` some `y ∈ 𝒴` has `L(κ, M₀, M₁; y) ≥ c`, then `c ≤ SB`.

*Proof.* Suppose `SB < c` and take `κ` from Lemma 10.4. By Corollary 9.3 some `y* ∈ 𝒴` has
`L(κ, M₀, M₁; y*) ≥ c` for all anchor weights. With `M₀`, `M₁` from Lemma 10.3,
`L(κ, M₀, M₁; y*) = g + κ s` for a point `(g, s) ∈ H`, which is less than `c`: a
contradiction. ∎

## Remarks

* The maximum of the rent over anchor weights is in general larger than its maximum over point
  anchors: with two equally likely types, `v = (0, 1)` and `X = (-1/10, 1/5)`, the rents at the
  two point anchors are `-1/20` and `-1/10`, and the rent at the weights `(1/2, 1/2)` is `0`
  (the examples in `SideRent.lean` and `RentAnchor.lean`).
* The set `H` is defined with the budget surplus at all anchor weights, not with the surplus at
  the maximizing anchors; so its convexity needs only that gains and rents are affine in the
  rule, and its closedness only their continuity. The closed form of the maximal rent is not
  used.
* No rule with strictly positive budget surplus is needed: closedness of `H` replaces it.
