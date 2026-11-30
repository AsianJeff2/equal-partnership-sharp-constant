/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Examples.TiedAuction
import Auctions.Mechanism.Favorite
import Auctions.Probability.ValueDistribution

/-!
# The agent-by-agent payment bound fails when efficient alternatives tie

In the auction `TiedAuction.env` (two bidders, one object, each value equal to `1` with
probability one) every number is computed: maximal welfare is `1`, each bidder's least interim
welfare is `1`, the VCG surplus is `1`.  The second-price auction in which ties go to bidder
`0` (`TiedAuction.secondPrice`: the VCG mechanism of the rule `TiedAuction.favorFirst` with
basis `0`, whose payments are written out in `TiedAuction.payment_secondPrice_zero` and
`TiedAuction.payment_secondPrice_one`) collects `1` from bidder `0` and `0` from bidder `1`.
The generalized VCG mechanism of the rule that favors bidder `0` collects the same expected
payments, and that of the rule that favors bidder `1` collects `0` and `1`.

Consequently (`TiedAuction.exists_expectedPayment_generalizedVCG_lt`) there is an efficient,
dominant-strategy (so Bayesian) incentive compatible and interim individually rational
mechanism, the second-price auction above, in which bidder `0` expects to pay strictly more
than in the generalized VCG mechanism of the efficient rule `TiedAuction.favorSecond`, and no
mechanism maximizes the expected payment of both bidders
(`TiedAuction.not_exists_forall_expectedPayment_le`).

The witness is `TiedAuction.secondPrice` and not `env.generalizedVCG favorFirst _`, because
the basis of the latter is `Environment.worstOffType`, a type chosen among the minimizers of
interim welfare.  Here every type of `[0, 1]` is a minimizer, so the chosen basis is not
explicit and, away from the profile `(1, 1)`, neither are the payments.

## What this does and does not refute

The statement "the generalized VCG mechanism maximizes the expected payment of each agent
among efficient, incentive compatible, individually rational mechanisms" is proved in
`Environment.generalizedVCG_maximizes_expectedPayment_of_hasUniqueEfficientValue` under the
hypothesis that ties among efficient alternatives almost surely do not affect any agent's
value.  How this relates to the sources, as we read them (the wording of both sources has
to be checked against the printed texts):

* Krishna's Proposition 5.5 is stated for the allocation of a single object, and the proof
  notes that an efficient mechanism has the allocation rule of the VCG mechanism.  When the
  values have densities two bidders tie with probability zero
  (`Environment.hasUniqueEfficientValue_singleObject`), so that step is harmless and the
  tied auction of this file does not contradict the proposition.  It shows that the
  proposition does not extend to value laws with atoms.
* Krishna and Perry (Theorem 1) allow several alternatives.  They do not assume that ties
  among efficient alternatives have probability zero: they assert it, as a consequence of
  their assumption that types have densities, and their proof compares mechanisms with the
  same efficient rule.  Read in that way the theorem is
  `Environment.expectedPayment_le_generalizedVCG_of_ae_eq` and holds with no hypothesis on
  ties.  The
  assertion itself fails for type sets of lower dimension than the set of alternatives,
  which their examples use: in `Environment.favorite` with uniform types
  (`TiedAuction.exists_expectedPayment_generalizedVCG_lt_favoriteUniform` below) the type
  laws have continuous positive densities, every alternative is efficient at every profile,
  and the comparison over all efficient rules fails.

So the hypothesis on ties cannot be dropped in the two directions in which the library
generalizes the single-object statement:

* type laws with atoms, even for a single object (`TiedAuction`, this file);
* several alternatives with one-dimensional types, even when the type laws have continuous
  positive densities (`Environment.favorite`).

What survives without any hypothesis on ties is the bound on total expected payments and the
agent-by-agent bound for mechanisms with the same allocation rule
(`Environment.generalizedVCG_maximizes_expectedPayment`).

## References

* V. Krishna, *Auction Theory*, 2nd edition, Section 5.3.
* V. Krishna and M. Perry, *Efficient mechanism design* (1998), Theorem 1.
-/

open MeasureTheory Function Set

namespace Auctions

namespace TiedAuction

/-- In the type box, a profile with a coordinate equal to `1` has maximal welfare `1`.

Proof sketch. `le_antisymm`: `Environment.maxWelfare_le` with `env_welfare` and `θ x ≤ 1`
(`Environment.mem_typeBox`, `mem_typeSet_env`); and `Environment.welfare_le_maxWelfare` at the
alternative `j`, rewritten with `env_welfare` and `hj`. -/
theorem maxWelfare_eq_one {θ : Fin 2 → ℝ} (hθ : θ ∈ env.typeBox) {j : Fin 2}
    (hj : θ j = 1) : env.maxWelfare θ = 1 := by
  rw [Environment.mem_typeBox] at hθ
  refine le_antisymm (Environment.maxWelfare_le _ fun x => ?_) ?_
  · rw [env_welfare]
    exact (mem_typeSet_env.1 (hθ x)).2
  · have := env.welfare_le_maxWelfare j θ
    rwa [env_welfare, hj] at this

/-- Proof sketch. `Environment.expectedMaxWelfare`, `integral_prior`, and `maxWelfare_eq_one`
at the profile `fun _ => 1` (in the type box by `Environment.mem_typeBox`). -/
theorem expectedMaxWelfare_env : env.expectedMaxWelfare = 1 := by
  rw [Environment.expectedMaxWelfare, integral_prior]
  exact maxWelfare_eq_one (j := 0) (Environment.mem_typeBox.2 fun _ =>
    mem_typeSet_env.2 (right_mem_Icc.2 zero_le_one)) rfl

/-- Every type of the interval has interim welfare `1`: the rival's value is `1`.

Proof sketch. `Environment.interimWelfare`, `interim_def`; the integral is for
`Measure.pi env.μ = env.prior`, so `integral_prior` applied to
`fun θ => env.maxWelfare (update θ i s)` gives `env.maxWelfare (update (fun _ => 1) i s)`.
Apply `maxWelfare_eq_one` with the other coordinate `j ≠ i` (`fin_cases i`, `j = 1` or `0`,
`update_of_ne`); the updated profile is in the type box by `Environment.update_mem_typeBox`. -/
theorem interimWelfare_env (i : Fin 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    env.interimWelfare i s = 1 := by
  have h1 : (fun _ : Fin 2 => (1 : ℝ)) ∈ env.typeBox :=
    Environment.mem_typeBox.2 fun _ => mem_typeSet_env.2 (right_mem_Icc.2 zero_le_one)
  rw [Environment.interimWelfare, interim_def]
  change ∫ θ, env.maxWelfare (update θ i s) ∂env.prior = 1
  rw [integral_prior]
  have hb := Environment.update_mem_typeBox (i := i) h1 (mem_typeSet_env.2 hs)
  fin_cases i
  · exact maxWelfare_eq_one hb (j := 1) (by simp)
  · exact maxWelfare_eq_one hb (j := 0) (by simp)

/-- Proof sketch. `le_antisymm`: `Environment.minInterimWelfare_le` at `env.lo_mem_typeSet i`
and `Environment.le_minInterimWelfare`, both with `interimWelfare_env`. -/
theorem minInterimWelfare_env (i : Fin 2) : env.minInterimWelfare i = 1 := by
  refine le_antisymm ?_ (Environment.le_minInterimWelfare fun t ht => ?_)
  · have := Environment.minInterimWelfare_le (env.lo_mem_typeSet i)
    rwa [interimWelfare_env i (mem_typeSet_env.1 (env.lo_mem_typeSet i))] at this
  · rw [interimWelfare_env i (mem_typeSet_env.1 ht)]

/-- The VCG surplus of the tied auction is `1`.

Proof sketch. `Environment.vcgSurplus`, `Fin.sum_univ_two`, `minInterimWelfare_env`,
`expectedMaxWelfare_env`, `Fintype.card_fin`; `norm_num`. -/
theorem vcgSurplus_env : env.vcgSurplus = 1 := by
  rw [Environment.vcgSurplus, Fin.sum_univ_two, minInterimWelfare_env, minInterimWelfare_env,
    expectedMaxWelfare_env, Fintype.card_fin]
  norm_num

/-- The generalized VCG mechanism of the rule that favors bidder `0` collects `1` from
bidder `0` and `0` from bidder `1`. -/
theorem expectedPayment_generalizedVCG_favorFirst (i : Fin 2) :
    (env.generalizedVCG favorFirst measurable_favorFirst).expectedPayment i =
      if i = 0 then 1 else 0 := by
  rw [Environment.expectedPayment_generalizedVCG _ isEfficient_favorFirst,
    minInterimWelfare_env, expectedMaxWelfare_env, integral_value_favorFirst]
  ring

/-- The generalized VCG mechanism of the rule that favors bidder `1` collects `0` from
bidder `0` and `1` from bidder `1`. -/
theorem expectedPayment_generalizedVCG_favorSecond (i : Fin 2) :
    (env.generalizedVCG favorSecond measurable_favorSecond).expectedPayment i =
      if i = 1 then 1 else 0 := by
  rw [Environment.expectedPayment_generalizedVCG _ isEfficient_favorSecond,
    minInterimWelfare_env, expectedMaxWelfare_env, integral_value_favorSecond]
  ring

/-! ### The second-price auction with ties to bidder `0` -/

/-- The maximal welfare in the tied auction is the larger report.

Proof sketch. `le_antisymm`: `Environment.maxWelfare_le` with `env_welfare` and
`Fin.forall_fin_two` (`le_max_left`, `le_max_right`); and `max_le` of
`Environment.welfare_le_maxWelfare` at the alternatives `0` and `1`, rewritten with
`env_welfare`. -/
theorem maxWelfare_env (θ : Fin 2 → ℝ) : env.maxWelfare θ = max (θ 0) (θ 1) := by
  refine le_antisymm (Environment.maxWelfare_le _ fun x => ?_) (max_le ?_ ?_)
  · rw [env_welfare]
    fin_cases x
    · exact le_max_left _ _
    · exact le_max_right _ _
  · simpa using env.welfare_le_maxWelfare 0 θ
  · simpa using env.welfare_le_maxWelfare 1 θ

/-- The second-price auction in which ties go to bidder `0`: the VCG mechanism of the rule
`favorFirst` whose basis is the lowest type `0` of each bidder.  The payments are computed in
`payment_secondPrice_zero` and `payment_secondPrice_one`. -/
noncomputable def secondPrice : Mechanism env :=
  env.vcgMechanism favorFirst measurable_favorFirst 0

@[simp]
theorem alloc_secondPrice : secondPrice.alloc = favorFirst :=
  rfl

/-- Bidder `0` pays the report of bidder `1` when winning (ties included) and nothing
otherwise.

Proof sketch. `secondPrice`, `Environment.payment_vcgMechanism`, `Environment.vcgPayment`,
`maxWelfare_env` (with `update_self`, `update_of_ne`, `Pi.zero_apply`, and
`max_eq_right (hθ 1).1` after `Environment.mem_typeBox`), `Environment.othersWelfare` as the
single term `env.value 1 (favorFirst θ) (θ 1)` (the set `Finset.univ.erase 0` is `{1}`),
`env_value`; then unfold `favorFirst` and `split_ifs`. -/
theorem payment_secondPrice_zero {θ : Fin 2 → ℝ} (hθ : θ ∈ env.typeBox) :
    secondPrice.payment 0 θ = if θ 1 ≤ θ 0 then θ 1 else 0 := by
  rw [Environment.mem_typeBox] at hθ
  have h1 := (mem_typeSet_env.1 (hθ 1)).1
  have he : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  rw [secondPrice, Environment.payment_vcgMechanism, Environment.vcgPayment, maxWelfare_env,
    Environment.othersWelfare, he, Finset.sum_singleton, env_value]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [update_self, update_of_ne h10, Pi.zero_apply, max_eq_right h1, favorFirst]
  split_ifs <;> simp_all

/-- Bidder `1` pays the report of bidder `0` when winning (ties excluded) and nothing
otherwise.

Proof sketch. As `payment_secondPrice_zero`, with `max_eq_left (hθ 0).1`. -/
theorem payment_secondPrice_one {θ : Fin 2 → ℝ} (hθ : θ ∈ env.typeBox) :
    secondPrice.payment 1 θ = if θ 1 ≤ θ 0 then 0 else θ 0 := by
  rw [Environment.mem_typeBox] at hθ
  have h0 := (mem_typeSet_env.1 (hθ 0)).1
  have he : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  rw [secondPrice, Environment.payment_vcgMechanism, Environment.vcgPayment, maxWelfare_env,
    Environment.othersWelfare, he, Finset.sum_singleton, env_value]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [update_self, update_of_ne h01, Pi.zero_apply, max_eq_left h0, favorFirst]
  split_ifs <;> simp_all

theorem secondPrice_isEfficient : secondPrice.IsEfficient :=
  Environment.vcgMechanism_isEfficient _ _ isEfficient_favorFirst

theorem secondPrice_isDSIC : secondPrice.IsDSIC :=
  Environment.vcgMechanism_isDSIC _ _ isEfficient_favorFirst

theorem secondPrice_isBIC : secondPrice.IsBIC :=
  secondPrice_isDSIC.isBIC

/-- The second-price auction is interim individually rational: the basis `0` minimizes
interim welfare, which is constant on `[0, 1]`. -/
theorem secondPrice_isIR : secondPrice.IsIR :=
  Environment.vcgMechanism_isIR _ _ isEfficient_favorFirst fun i =>
    isMinOn_iff.mpr fun t ht => by
      rw [Pi.zero_apply, interimWelfare_env i (left_mem_Icc.2 zero_le_one),
        interimWelfare_env i (mem_typeSet_env.1 ht)]

/-- The second-price auction with ties to bidder `0` collects `1` from bidder `0` and `0` from
bidder `1`. -/
theorem expectedPayment_secondPrice (i : Fin 2) :
    secondPrice.expectedPayment i = if i = 0 then 1 else 0 := by
  rw [secondPrice, Environment.expectedPayment_vcgMechanism _ _ isEfficient_favorFirst,
    Pi.zero_apply, interimWelfare_env i (left_mem_Icc.2 zero_le_one), expectedMaxWelfare_env,
    integral_value_favorFirst]
  ring

/-- **Headline.**  In the tied auction there is an efficient, dominant-strategy (so Bayesian)
incentive compatible and interim individually rational mechanism, the second-price auction
`secondPrice` in which ties go to bidder `0` and bidder `0` pays `1`, in which bidder `0`
expects to pay strictly more than in the generalized VCG mechanism of the efficient rule that
favors bidder `1` (where bidder `0` pays `0`).  So the agent-by-agent payment bound of
`Environment.generalizedVCG_maximizes_expectedPayment_of_hasUniqueEfficientValue` fails without
its hypothesis on ties.  See the module docstring for what this says about the sources. -/
theorem expectedPayment_generalizedVCG_lt_secondPrice :
    secondPrice.IsEfficient ∧ secondPrice.IsDSIC ∧ secondPrice.IsBIC ∧ secondPrice.IsIR ∧
      (env.generalizedVCG favorSecond measurable_favorSecond).expectedPayment 0 <
        secondPrice.expectedPayment 0 :=
  ⟨secondPrice_isEfficient, secondPrice_isDSIC, secondPrice_isBIC, secondPrice_isIR, by
    rw [expectedPayment_secondPrice, expectedPayment_generalizedVCG_favorSecond]
    simp⟩

/-- **Headline**, existential form of `expectedPayment_generalizedVCG_lt_secondPrice`: an
efficient, Bayesian incentive compatible and interim individually rational mechanism in which
bidder `0` expects to pay strictly more than in the generalized VCG mechanism of the efficient
rule that favors bidder `1`. -/
theorem exists_expectedPayment_generalizedVCG_lt :
    ∃ M : Mechanism env, M.IsEfficient ∧ M.IsBIC ∧ M.IsIR ∧
      (env.generalizedVCG favorSecond measurable_favorSecond).expectedPayment 0 <
        M.expectedPayment 0 :=
  ⟨secondPrice, secondPrice_isEfficient, secondPrice_isBIC, secondPrice_isIR,
    expectedPayment_generalizedVCG_lt_secondPrice.2.2.2.2⟩

/-- **Headline.**  In the tied auction no efficient, Bayesian incentive compatible and interim
individually rational mechanism collects from both bidders at least as much as every other
such mechanism. -/
theorem not_exists_forall_expectedPayment_le :
    ¬ ∃ V : Mechanism env, V.IsEfficient ∧ V.IsBIC ∧ V.IsIR ∧
      ∀ M : Mechanism env, M.IsEfficient → M.IsBIC → M.IsIR →
        ∀ j, M.expectedPayment j ≤ V.expectedPayment j :=
  Environment.not_exists_forall_expectedPayment_le_of_integral_lt env measurable_favorFirst
    measurable_favorSecond isEfficient_favorFirst isEfficient_favorSecond (i := 0) (by
      rw [integral_value_favorFirst, integral_value_favorSecond]
      simp)

/-- Consistency with
`Environment.generalizedVCG_maximizes_expectedPayment_of_hasUniqueEfficientValue`: in the tied
auction, ties do affect bidder `0`'s value. -/
theorem not_hasUniqueEfficientValue : ¬ env.HasUniqueEfficientValue 0 :=
  Environment.not_hasUniqueEfficientValue_of_integral_lt env measurable_favorFirst
    measurable_favorSecond isEfficient_favorFirst isEfficient_favorSecond (by
      rw [integral_value_favorFirst, integral_value_favorSecond]
      simp)

/-- Sanity check: the payments of either mechanism add up to the VCG surplus. -/
example : ∑ i, (env.generalizedVCG favorFirst measurable_favorFirst).expectedPayment i =
    env.vcgSurplus := by
  rw [vcgSurplus_env, Fin.sum_univ_two, expectedPayment_generalizedVCG_favorFirst,
    expectedPayment_generalizedVCG_favorFirst]
  simp

/-! ### Several alternatives, types with densities -/

/-- Two agents with types uniform on `[0, 1]` and two alternatives; agent `i` of type `t`
values alternative `x` at `t + 1` if `x = i` and at `t` otherwise. -/
noncomputable def favoriteUniform : Environment (Fin 2) (Fin 2) :=
  Environment.favorite (fun _ => 0) (fun _ => 1)
    (fun _ => (ValueDistribution.uniform 0 1 one_pos).law)
    fun _ => (ValueDistribution.uniform 0 1 one_pos).law_Icc

/-- With uniform types the generalized VCG mechanism of the constant rule `x` collects `1`
from agent `x` and `0` from the other agent. -/
theorem expectedPayment_generalizedVCG_favoriteUniform (x i : Fin 2) :
    (favoriteUniform.generalizedVCG (fun _ => x) measurable_const).expectedPayment i =
      if x = i then 1 else 0 :=
  (Environment.expectedPayment_generalizedVCG_favorite _ _ _ _ x i).trans (zero_add _)

/-- **Headline.**  With two agents whose types are uniform on `[0, 1]` (continuous positive
densities, full support) and two alternatives, there is an efficient, Bayesian incentive
compatible and interim individually rational mechanism in which agent `0` expects to pay
strictly more than in the generalized VCG mechanism of the efficient constant rule `1`. -/
theorem exists_expectedPayment_generalizedVCG_lt_favoriteUniform :
    ∃ M : Mechanism favoriteUniform, M.IsEfficient ∧ M.IsBIC ∧ M.IsIR ∧
      (favoriteUniform.generalizedVCG (fun _ => 1) measurable_const).expectedPayment 0 <
        M.expectedPayment 0 :=
  ⟨favoriteUniform.generalizedVCG (fun _ => 0) measurable_const,
    Environment.generalizedVCG_isEfficient _ (Environment.isEfficient_favorite _ _ _ _ _),
    Environment.generalizedVCG_isBIC _ (Environment.isEfficient_favorite _ _ _ _ _),
    Environment.generalizedVCG_isIR _ (Environment.isEfficient_favorite _ _ _ _ _), by
      rw [expectedPayment_generalizedVCG_favoriteUniform,
        expectedPayment_generalizedVCG_favoriteUniform]
      simp⟩

/-- With uniform types and two alternatives, no efficient, Bayesian incentive compatible and
interim individually rational mechanism maximizes the expected payment of both agents. -/
theorem not_exists_forall_expectedPayment_le_favoriteUniform :
    ¬ ∃ V : Mechanism favoriteUniform, V.IsEfficient ∧ V.IsBIC ∧ V.IsIR ∧
      ∀ M : Mechanism favoriteUniform, M.IsEfficient → M.IsBIC → M.IsIR →
        ∀ j, M.expectedPayment j ≤ V.expectedPayment j :=
  Environment.not_exists_forall_expectedPayment_le_favorite _ _ _ _

end TiedAuction

end Auctions
