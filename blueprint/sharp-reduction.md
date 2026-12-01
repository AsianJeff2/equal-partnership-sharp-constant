# The reduction to finite instances at equal shares (package reduction)

Setting. Two models of the dissolution problem at equal shares.

- *Finite instances* (`Auctions/Partnership/Finite/Model.lean`,
  `blueprint/sharp-finite-duality.md`).
  An instance `I` has `n` types `a_1 < … < a_n` with probabilities `p_i > 0` on one side and `m`
  types `b_1 < … < b_m` with probabilities `q_j > 0` on the other, independent. A rule `y_ij ∈
  [0, 1]` is the final share of partner `0`. Incentive compatibility and individual rationality
  are imposed **at the types of the instance only**, in utility form, and the budget is ex ante.
  `I.fb = E|a - b| / 2` is the first best and `I.secondBest` the supremum of the gains of the
  feasible rules.
- *Value laws* (`Auctions/Partnership/Law/Basic.lean`, `Law/Ratio.lean`). A value law is a
  probability law on the real line that gives mass one to a bounded interval `[lo, hi]`; the
  interval is part of the data and may be larger than the support. A mechanism is feasible when
  it is Bayesian incentive compatible, interim individually rational and ex post budget
  balanced, with the incentive and participation constraints **at every value of the two
  intervals**. `FB(L₀, L₁)` and `SB(L₀, L₁)` are the first best and the second best at the share
  `1/2`, and `rho(1/2)` is the infimum of `SB / FB` over the pairs of laws with `FB > 0`.

Purpose. A constant `c ∈ [0, 1]` with `c · I.fb ≤ I.secondBest` for every finite instance `I`
satisfies `c ≤ rho(1/2)` (milestone M-R of the project plan, which is not part of the
repository). So a bound proved in the
finite model, with constraints at the types only, is a bound for the worst-case ratio of the
model with constraints on the whole intervals.

Method. Three steps, each an application of an earlier package.

1. A pair of laws with finite support is the pair of laws of the two sides of a finite instance;
   the first bests agree and the second best of the instance is at most that of the laws
   (package finite-bridge). So the bound passes from instances to pairs of laws with finite
   support.
2. A bound `c · FB ≤ SB` for all pairs of laws with finite support holds for all pairs of laws
   (package coarsening). The headline D3 uses the statement of that package for `c ∈ [0, 1]`;
   D2 is this step for every real `c`, and the ratio forms D4 and D5 use it.
3. A bound `c · FB ≤ SB` for all pairs of laws is a lower bound for `rho(1/2)`
   (`LawTwoPartner.le_rho`).

## 0. Files

| file | content | open statements |
|---|---|---|
| `Partnership/Sharp/Reduction.lean` | product and ratio form of a bound for an instance (F1, F2); the reduction (D1-D5) | 0 |

Every statement is a combination of earlier ones and is proved in the file.

## 1. A bound for one instance (`Reduction.lean`)

**F1 `FinPartnership.Instance.fb_nonneg`.** `I.fb ≥ 0`. Proof: `0 ≤ I.secondBest ≤ I.fb`
(`secondBest_nonneg`, `secondBest_le_fb`); the first holds because the constant rule `1/2` is
feasible with gains `0`, the second because the gains of a rule with values in `[0, 1]` are at
most the first best.

**F2 `FinPartnership.Instance.mul_fb_le_secondBest_iff`.** For a real `c`:
`c · I.fb ≤ I.secondBest` if and only if (`I.fb > 0` implies `c ≤ I.secondBest / I.fb`).
Proof: if `I.fb > 0`, divide by it (`le_div_iff₀`). If `I.fb = 0` (the other case by F1), the
left side reads `0 ≤ I.secondBest`, which holds, and the right side holds vacuously.

## 2. The reduction (`Reduction.lean`)

Throughout, `h(c)` is the hypothesis: `c · I.fb ≤ I.secondBest` for all `n`, `m` and all
instances `I` with `n` and `m` types.

**D1 `mul_firstBest_le_secondBest_of_forall_instance_of_hasFiniteSupport`.** Let `c` be real
with `h(c)`. Then `c · FB(L₀, L₁) ≤ SB(L₀, L₁)` for every pair of value laws with finite support.
Proof: by `ValueLaw.exists_instance_of_hasFiniteSupport` there is an instance `I` such that `L₀`
is the sum of the point masses `p_i` at `a_i` and `L₁` the sum of the point masses `q_j` at
`b_j`. By `FinPartnership.Instance.secondBest_le_of_law`, `FB(L₀, L₁) = I.fb` and
`I.secondBest ≤ SB(L₀, L₁)`. Hence `c · FB = c · I.fb ≤ I.secondBest ≤ SB`. No sign of `c` is
used, and the intervals of the two laws are arbitrary.

**D2 `mul_firstBest_le_secondBest_of_forall_instance`.** Let `c` be real with `h(c)`. Then
`c · FB(L₀, L₁) ≤ SB(L₀, L₁)` for every pair of value laws. Proof: if `c ≥ 0`, D1 is the
hypothesis of `mul_firstBest_le_secondBest_of_forall_finiteSupport_of_mem_Ioo` at `r = 1/2`,
which gives the bound for all pairs. If `c ≤ 0`, then `c · FB ≤ 0 ≤ SB` because `FB ≥ 0` and
`SB ≥ 0` at a share in `[0, 1]` (`firstBest_nonneg`, `secondBest_nonneg`).

**D3 `le_rho_half_of_forall_instance`** (headline, M-R). Let `c ∈ [0, 1]` with `h(c)`. Then
`c ≤ rho(1/2)`. Proof: D1 is the hypothesis of
`mul_firstBest_le_secondBest_of_forall_finiteSupport` (the case `r = 1/2`, `c ∈ [0, 1]` of the
package coarsening), which gives `c · FB ≤ SB` for all pairs of laws. For a pair with `FB > 0`
this is `c ≤ SB / FB`, so `c` is a lower bound of the set of ratios, which is nonempty; hence
`c ≤ rho(1/2)` (`le_rho`).

**D4 `le_rho_half_of_forall_instance_ratio`.** Let `c` be real with `c ≤ I.secondBest / I.fb`
for every instance with `I.fb > 0`. Then `c ≤ rho(1/2)`. Proof: by F2 the hypothesis is `h(c)`;
D2 gives `c · FB ≤ SB` for all pairs of laws, and `le_rho` concludes.

**D5 `exists_instance_ratio_lt_of_rho_half_lt`.** For every `c > rho(1/2)` there is a finite
instance `I` with `I.fb > 0` and `I.secondBest / I.fb < c`. Proof: otherwise
`c ≤ I.secondBest / I.fb` for every instance with `I.fb > 0`, and D4 gives `c ≤ rho(1/2)`.

## 3. Remarks

- **First best zero.** `rho(1/2)` is an infimum over the pairs of laws with `FB > 0` only, and
  the hypothesis `h(c)` is in product form: for an instance with `I.fb = 0` (one type on each
  side, with the same value) it reads `0 ≤ I.secondBest` and holds for every `c`. No quotient with
  denominator `0` occurs in D1-D3; in D4 and D5 the quotient is taken for `I.fb > 0` only.
- **The range of `c`.** D3 is stated for `c ∈ [0, 1]` as in the plan. Neither bound is needed
  for the conclusion: D2 and D4 hold for every real `c`. For `c < 0` the conclusion
  follows from `rho(1/2) ≥ 0`; and `h(c)` implies `c ≤ rho(1/2) ≤ 1`, so the upper bound follows from the
  hypothesis on the instances.
- **Intervals.** The hypothesis of the package coarsening quantifies over the laws with finite
  support on an arbitrary interval containing the support. D1 supplies it in this generality,
  because `FinPartnership.Instance.secondBest_le_of_law` holds for every interval that carries
  the law.
- **Direction.** The statements bound `rho(1/2)` from below by the ratios of the finite
  instances. The opposite comparison (an upper bound for `SB` of a pair of laws with finite
  support by the second best of the instance) is not stated in this package and is not used.
- **Constants with `h(c)`.** This package does not prove `h(c)` for any `c > 0`. The checks
  apply D3 with `c = 0` only, and show for one instance with positive first best that the bound
  `c · I.fb ≤ I.secondBest` holds exactly when `c ≤ 1`. At this point the library has no bound
  `c · I.fb ≤ I.secondBest` with `c > 0` for all finite instances; the bounds it has for
  `rho(1/2)` are stated for pairs of laws, and the comparison of the package finite-bridge goes
  from instances to laws, so it does not carry them over to instances.

## 4. Checks

`Reduction.lean` ends with checks: `rho (1 / 2)` unfolds to the infimum over the pairs of laws
with positive first best; with `c = 0` the hypothesis holds and D3 gives `0 ≤ rho (1 / 2)`; for
an instance with first best `0` the hypothesis holds for every `c`; the instance with one type on
each side, values `0` and `1`, has first best `1/2`; it also has second best `1/2` (the rule that
gives the whole asset to the partner with value `1` is feasible with utilities `0`), so for this
instance `c · I.fb ≤ I.secondBest` holds exactly when `c ≤ 1`; a constant with `h(c)` is at most
`1`; under the hypotheses of D3 the bound `c · FB ≤ SB` holds for every pair of laws
(`le_rho_iff`).

## 5. Deviations from the plan

The project plan (Section 1 and milestone M-R; the plan is not part of the repository) is
followed.

1. **Statement.** `LawTwoPartner.le_rho_half_of_forall_instance` has the plan's name and
   statement; no name had to be adapted (`FinPartnership.Instance`, `Instance.fb`,
   `Instance.secondBest`, `LawTwoPartner.rho` are the declarations the plan refers to).
2. **Additional statements.** D1 and D2 (the two intermediate bounds, for every real `c`), F1
   and F2 (one instance), D4 (ratio form, every real `c`) and D5 (an instance with ratio below
   a given `c > rho(1/2)`) are not in the plan.
3. **Place.** The plan lists M-R among the statements of the last package (`Sharp/Main.lean`);
   here it has its own file `Sharp/Reduction.lean`, which depends only on the packages
   finite-bridge and coarsening.
