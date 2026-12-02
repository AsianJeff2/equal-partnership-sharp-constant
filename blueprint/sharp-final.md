# The worst-case ratio at equal shares

Target (namespace `Auctions.LawTwoPartner`, file `Auctions/Partnership/Sharp/Main.lean`):

- `rho_half_eq : rho (1 / 2) = Extremal.B (1 / 2)`;
- `rho_half_enclosure : 968579669716 / 10 ^ 12 ≤ rho (1 / 2) ∧ rho (1 / 2) ≤ 968579669717 / 10 ^ 12`.

Setting. Three objects, all defined in earlier files.

- *The worst-case ratio* (`Auctions/Partnership/Law/Ratio.lean`). A value law is a probability
  law on the real line that gives mass one to a bounded interval `[lo, hi]`; the interval is part
  of the data and may be larger than the support; atoms and gaps are allowed. A mechanism is
  feasible when it is Bayesian incentive compatible, interim individually rational and ex post
  budget balanced, with the incentive and participation constraints **at every value of the two
  intervals**. `FB(L₀, L₁)` and `SB(L₀, L₁)` are the first best and the second best at the share
  `1/2`, and `rho(1/2)` is the infimum of `SB / FB` over the pairs of laws with `FB > 0`.
- *The constant* (`Auctions/Partnership/Extremal/Main.lean`). `B(1/2)` is the infimum of the
  bounds `UB(1/2, x, k) / FB(1/2, x, k)` of the two-parameter family of pairs of laws over
  `0 < x < 1/2`, `0 < k < 1`. The results of `blueprint/sharp-scalar-main.md` prove that
  it is attained, that it lies between `968579669716/10^12` and `968579669717/10^12`, and that
  it satisfies the *scalar inequality* `B(1/2) · Dxy x y k ≤ psi (x^k) (y^k)` for `0 < k < 1`
  and `x, y ∈ [0, 1]`.
  This `B(1/2)` is the infimum over the whole rectangle of parameters. The function `B` of the
  paper is the infimum over the admissible parameters only (those at which the paper's parameter
  `alpha` is at most `1`), so the library's `B(1/2)` is at most the paper's. The two agree
  because the parameters at which the minimum over the rectangle is attained are admissible
  (paper, proof of Theorem 4.12); this step is not machine checked. The twelve-digit enclosure
  of `rho(1/2)` (H2 below) does not depend on it.
- *Finite instances* (`Auctions/Partnership/Finite/Model.lean`). An instance `I` has `n` types
  `a_1 < … < a_n` with probabilities `p_i > 0` on one side and `m` types `b_1 < … < b_m` with
  probabilities `q_j > 0` on the other, independent. A rule `y_ij ∈ [0, 1]` is the final share of
  partner `0`. Incentive compatibility and individual rationality are imposed **at the types of
  the instance only**, and the budget is ex ante. `I.fb = E|a − b| / 2` and `I.secondBest` is the
  supremum of the gains of the feasible rules.

Method. The upper bound `rho(1/2) ≤ B(1/2)` is `Extremal.rho_le_B`. The lower bound is a chain
of four implications, each of which is an earlier statement except the second, which
is proved here (Section 1):

1. the scalar inequality holds at `c = B(1/2)` (`sharp-scalar-main.md`);
2. a constant `c ∈ [0, 1]` that satisfies the scalar inequality has `c · I.fb ≤ I.secondBest`
   for every finite instance (`Finite/Main.lean`, this document);
3. such a bound for all finite instances holds for all pairs of value laws (`blueprint/sharp-reduction.md`);
4. a bound `c · FB ≤ SB` for all pairs of value laws gives `c ≤ rho(1/2)` (`le_rho`).

## 0. Files

| file | content |
|---|---|
| `Partnership/Finite/Main.lean` | the share as a function of a difference (S1-S4); the comparing rule (C1-C3); replacing sequences by their ironings (I1, I2); the rule of a dual point and its Lagrangian (R1-R3); the second best of a finite instance (M) |
| `Partnership/Sharp/Main.lean` | the constant is in `[0, 1]` (B1); finite instances at `B(1/2)` (F1, F2); all pairs of laws (L1, L2); the two headlines (H1, H2); consequences (K1-K3) |

Every statement is proved in the two files.

## 1. Finite instances, from the scalar inequality (`Finite/Main.lean`)

Throughout, `I` is a finite instance, `κ ≥ 0` a budget multiplier, `M₀`, `M₁` anchor weights
(nonnegative, sum one), `k = κ / (1 + κ) ∈ [0, 1)`, `α = virtualValue k a p M₀` and
`β = virtualValue k b q M₁` the virtual values of the two partners at the multiplier `k`, and
`ᾱ = iron p α`, `β̄ = iron q β` their ironings (weighted isotonic regressions,
`blueprint/sharp-finite-ironing.md`).

**S1 `tieShare`** (definition). `s(z) = 1` if `z > 0`, `1/2` if `z = 0`, `0` if `z < 0`.

**S2 `tieShare_nonneg`, `tieShare_le_one`.** `0 ≤ s(z) ≤ 1`. Proof: the three cases.

**S3 `monotone_tieShare`.** `s` is nondecreasing. Proof: cases on the sign of the smaller
argument; if it is negative the left side is `0`; if it is `0` the larger one is `0` or
positive; if it is positive so is the larger one.

**S4 `tieShare_sub_half_mul`.** `(s(z) − 1/2) · z = |z| / 2`. Proof: the three cases.

**C1 `compareRule`** (definition). For sequences `f` on the types of partner `0` and `g` on the
types of partner `1`: `y_ij = s(f_i − g_j)`.

**C2 `compareRule_sub_half_mul`.** `(y_ij − 1/2)(f_i − g_j) = |f_i − g_j| / 2`. Proof: S4.

**C3 `Instance.compareRule_mem_monotoneRules`.** If `f` and `g` are nondecreasing, the
comparing rule has values in `[0, 1]` and nondecreasing interim net shares
`Σ_j q_j y_ij − 1/2` (in `i`) and `1/2 − Σ_i p_i y_ij` (in `j`). Proof: S2; by S3, `y_ij` is
nondecreasing in `i` and nonincreasing in `j`, and the weights `p`, `q` are nonnegative.

**I1 `sum_mul_sub_iron`.** Let `w`, `u` be positive weights and let `z_ij` depend on `i` only
through `iron w f` and on `j` only through `iron u g`. Then
`Σ_ij w_i u_j z_ij (iron w f_i − iron u g_j) = Σ_ij w_i u_j z_ij (f_i − g_j)`.
Proof: split the difference. The part with `f` is `Σ_i w_i Z_i f_i` with the marginal sum
`Z_i = Σ_j u_j z_ij`, which is constant on the level sets of `iron w f`; `sum_mul_iron` (a
sequence constant on the level sets of the ironing has the same weighted sum against the ironing
and against the sequence) replaces `f` by its ironing. The part with `g` is the same after
exchanging the two sums.

**I2 `virtualValue_zero`.** At the multiplier `0` the virtual value is the value. Proof: the
correction term of the definition has the factor `k = 0`.

**R1 `Instance.ironedRule`** (definition). The rule of the dual point `(k, M₀, M₁)` is the
comparing rule of `ᾱ` and `β̄`: partner `0` gets the asset if `ᾱ_i > β̄_j`, partner `1` if
`ᾱ_i < β̄_j`, and the shares stay `1/2` if `ᾱ_i = β̄_j`.

**R2 `Instance.ironedRule_mem_monotoneRules`.** The rule of a dual point has values in `[0, 1]`
and nondecreasing interim net shares. Proof: C3, because ironings are nondecreasing
(`iron_monotone`).

**R3 `Instance.lagrangian_ironedRule`.** For `κ ≥ 0`, the Lagrangian of the rule of the dual
point `(κ / (1 + κ), M₀, M₁)` at `(κ, M₀, M₁)` is `(1 + κ)/2 · Σ_ij p_i q_j |ᾱ_i − β̄_j|`.
Proof: by the Lagrangian identity `Instance.lagrangian_eq`
(`blueprint/sharp-finite-virtual.md`) the Lagrangian of a rule `y` is
`(1 + κ) Σ_ij p_i q_j (y_ij − 1/2)(α_i − β_j)`. The rule depends on `i` only through `ᾱ_i` and
on `j` only through `β̄_j`, so I1 replaces `α`, `β` by `ᾱ`, `β̄`; C2 evaluates each term.

**M `Instance.mul_fb_le_secondBest`** (headline of `Finite/Main.lean`). Let `c ∈ [0, 1]` with
`c · Dxy x y k ≤ psi (x^k) (y^k)` for all `0 < k < 1` and `x, y ∈ [0, 1]`. Then
`c · I.fb ≤ I.secondBest`.
Proof: by the duality step `Instance.le_secondBest_of_forall_lagrangian`
(`blueprint/sharp-finite-duality.md`) it is enough to find, for every `κ ≥ 0` and all anchor
weights, a rule with values in `[0, 1]` and nondecreasing interim net shares whose Lagrangian is
at least `c · I.fb`. Take the rule of the dual point `(k, M₀, M₁)` (R2); by R3 its Lagrangian is
`(1 + κ)/2 · Σ p_i q_j |ᾱ_i − β̄_j|`.
- If `κ > 0`, then `k ∈ (0, 1)` and `Instance.ironed_bound` (`blueprint/sharp-ironed-bound.md`)
  gives `Σ p_i q_j |ᾱ_i − β̄_j| ≥ c (1 − k) Σ p_i q_j |a_i − b_j| = 2 c (1 − k) · I.fb`. Since
  `(1 + κ)(1 − k) = 1`, the Lagrangian is at least `c · I.fb`.
- If `κ = 0`, then `k = 0`, the virtual values are the values (I2), which are increasing, so
  ironing does not change them (`iron_of_monotone`); the Lagrangian is
  `1/2 · Σ p_i q_j |a_i − b_j| = I.fb ≥ c · I.fb`, because `c ≤ 1` and `I.fb ≥ 0`.

Remarks. (i) The paper's rule gives the asset to partner `1` at a tie; the rule here leaves the
shares at `1/2`. At a tie the term `(y − 1/2)(ᾱ − β̄)` is `0` for every `y`, and both rules are
constant on the level sets of the two ironings, so the Lagrangian is the same. (ii) Only the
inequality "second best at least the infimum of the dual values" is used; the equality of the
two (the paper's Proposition on the dual on finite supports) is not stated in Lean. (iii) The
theorem does not use a numerical value of `c`.

Checks in the file: the three values of `s`; at `k = 0` the rule of a dual point is the efficient
rule and its Lagrangian is `I.fb`; `(1 + κ)(1 − κ/(1 + κ)) = 1`; with `c = 1` the conclusion
would read `I.secondBest = I.fb`.

## 2. The worst-case ratio (`Sharp/Main.lean`)

**B1 `Extremal.B_half_mem_Icc`.** `B(1/2) ∈ [0, 1]`. Proof: `7/8 ≤ B(1/2) ≤ 968582/10^6`
(`seven_eighths_le_B_half`, `B_half_le`).

**F1 `FinPartnership.Instance.B_half_mul_fb_le_secondBest`.** `B(1/2) · I.fb ≤ I.secondBest`
for every finite instance. Proof: M with `c = B(1/2)`; the hypotheses are B1 and
`Extremal.B_half_mul_Dxy_le_psi`.

**F2 `FinPartnership.Instance.B_half_le_secondBest_div_fb`.** If `I.fb > 0` then
`B(1/2) ≤ I.secondBest / I.fb`. Proof: F1 divided by `I.fb`.

**L1 `B_half_mul_firstBest_le_secondBest_of_finiteSupport`.** `B(1/2) · FB ≤ SB` for every pair
of value laws with finite support. Proof: F1 and
`mul_firstBest_le_secondBest_of_forall_instance_of_hasFiniteSupport`: such a pair is the pair of
laws of the two sides of a finite instance with the same first best, whose second best is at
most that of the laws.

**L2 `B_half_mul_firstBest_le_secondBest`.** `B(1/2) · FB ≤ SB` for every pair of value laws.
Proof: F1 and `mul_firstBest_le_secondBest_of_forall_instance`.

**H1 `rho_half_eq`** (headline). `rho(1/2) = B(1/2)`. Proof: `rho(1/2) ≤ B(1/2)` is
`Extremal.rho_le_B`; `B(1/2) ≤ rho(1/2)` is `le_rho` applied to L2.

**H2 `rho_half_enclosure`** (headline). `968579669716/10^12 ≤ rho(1/2) ≤ 968579669717/10^12`.
Proof: H1 and `Extremal.B_half_enclosure`.

**K1 `rho_half_isLeast`.** `rho(1/2)` is the least element of the set of the bounds
`UB(1/2, x, k) / FB(1/2, x, k)`, `0 < x < 1/2`, `0 < k < 1`. Proof: H1 and
`Extremal.B_half_isLeast`.

**K2 `exists_family_ratio_eq_rho_half`, `exists_ratio_eq_rho_half`.** Some pair of value laws
with `FB > 0` has `SB / FB = rho(1/2)`; the first statement names the pair: the laws
`Extremal.buyerLaw`, `Extremal.sellerLaw` of the family at some parameters `0 < x < 1/2`,
`0 < k < 1`. Proof: by `Extremal.B_half_isLeast` there are parameters `(x, k)` with
`UB / FB = B(1/2)`. The pair of laws of the family at `(x, k)` has first best `FB(1/2, x, k) > 0`
(`firstBest_family`, `FB_pos`) and second best at most `UB(1/2, x, k)` (`secondBest_le_UB`), so
its ratio is at most `B(1/2) = rho(1/2)`; and `rho(1/2)` is at most every ratio
(`rho_le_ratio`).

**K3 `exists_instance_ratio_lt_of_B_half_lt`.** For `c > B(1/2)` some finite instance with
`I.fb > 0` has `I.secondBest / I.fb < c`. Proof: H1 and
`exists_instance_ratio_lt_of_rho_half_lt`. With F2, the infimum of the ratios of the finite
instances is `B(1/2)` as well.

Checks in the file: the hypotheses of the reduction hold at `c = B(1/2)`, and the reduction then
gives `B(1/2) ≤ rho(1/2)`; `rho(1/2)` is by definition the infimum of the ratios of the pairs
with positive first best; `7/8 < rho(1/2) < 968582/10^6`; every pair of laws with positive first
best has ratio at least `968579669716/10^12`; with H1 the bound L2 reads
`rho(1/2) · FB ≤ SB`; the scalar inequality does not hold with `c = 1` (otherwise M and the
reduction would give `1 ≤ rho(1/2)`, against H2).

## 3. What the statements say about the two models

The value laws of the library live on bounded intervals, and the mechanisms behind `SB` satisfy
the incentive and participation constraints at every value of the two intervals, whether or not
it is in the support. The feasible set is therefore contained in the feasible set of the model
with constraints on the supports only, so `SB` here is at most the second best of that model, and
a lower bound for `rho(1/2)` in the library's model is a lower bound in that model as well. The
upper bound `rho(1/2) ≤ B(1/2)` is proved in the library's model. For laws with finite support
the two second bests are compared in `blueprint/sharp-finite-bridge.md`. Laws with unbounded
support are not value laws of the library, and the statements here say nothing about them. The
comparison of the two models in this section is a remark; apart from the statements cited, it is
not a Lean statement.

## 4. Dependencies

| statement | uses |
|---|---|
| M | `Instance.le_secondBest_of_forall_lagrangian` (`sharp-finite-duality.md`), `Instance.lagrangian_eq` (`sharp-finite-virtual.md`), `sum_mul_iron`, `iron_monotone`, `iron_of_monotone` (`sharp-finite-ironing.md`), `Instance.ironed_bound` (`sharp-ironed-bound.md`) |
| F1 | M, `Extremal.B_half_mul_Dxy_le_psi`, `Extremal.seven_eighths_le_B_half`, `Extremal.B_half_le` (`sharp-scalar-main.md`) |
| L1, L2 | F1, `Sharp/Reduction.lean` (`sharp-reduction.md`, with `sharp-finite-bridge.md` and `sharp-coarsening.md`) |
| H1 | L2, `LawTwoPartner.le_rho`, `Extremal.rho_le_B` |
| H2 | H1, `Extremal.B_half_enclosure` |
| K1, K2 | H1, `Extremal.B_half_isLeast`, the family of `Extremal` |
| K3 | H1, `LawTwoPartner.exists_instance_ratio_lt_of_rho_half_lt` |

The numerical inputs are those of `sharp-scalar-main.md`: covers by boxes checked by kernel reduction of an
interval evaluator (`blueprint/sharp-scalar-covers.md`, `blueprint/sharp-scalar-evaluator.md`).
