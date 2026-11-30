/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Law.Basic

/-!
# Value distributions with densities as value laws: the two-partner benchmarks agree

For two value distributions `D₀ D₁ : ValueDistribution` (continuous positive density on a compact
interval), the dissolution environment for arbitrary laws at `D₀.toValueLaw`, `D₁.toValueLaw` is
the environment `TwoPartner.env r D₀ D₁`, and so the gains, the first best, the set of feasible
gains and the second best of `Auctions.Partnership.Law.Basic` are those of
`Auctions.Partnership.TwoPartner`.  Hence every statement about `LawTwoPartner.firstBest` and
`LawTwoPartner.secondBest` for all pairs of laws specializes to the pairs of distributions with
densities.

## Main statements

* `LawTwoPartner.env_toValueLaw`, `LawTwoPartner.firstBest_toValueLaw`,
  `LawTwoPartner.feasibleGains_toValueLaw`, `LawTwoPartner.secondBest_toValueLaw`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace LawTwoPartner

/-- The dissolution environment for a family of two laws; `env r L₀ L₁` is the case of the
family `laws L₀ L₁`. -/
private noncomputable def envOfLaws (r : ℝ) (Λ : Fin 2 → ValueLaw) :
    Environment (Fin 2) unitInterval where
  lo i := (Λ i).lo
  hi i := (Λ i).hi
  μ i := (Λ i).law
  isProbabilityMeasure_μ i := (Λ i).isProbabilityMeasure_law
  μ_Icc i := (Λ i).law_Icc
  q i x := TwoPartner.side i * ((x : ℝ) - r)
  c _ _ := 0
  measurable_q _ := measurable_const.mul (measurable_subtype_coe.sub_const _)
  measurable_c _ := measurable_const
  bounded_q i := (env r (Λ 0) (Λ 1)).bounded_q i
  bounded_c _ := ⟨0, fun _ => by simp⟩

variable (r : ℝ) (D₀ D₁ : ValueDistribution)

/-- The family of the two laws of value distributions with densities. -/
theorem laws_toValueLaw :
    laws D₀.toValueLaw D₁.toValueLaw = fun i => (BilateralTrade.dist D₀ D₁ i).toValueLaw := by
  funext i
  fin_cases i <;> rfl

/-- For value distributions with densities, the dissolution environment for their laws is the
environment of `Auctions.Partnership.TwoPartner`. -/
theorem env_toValueLaw : env r D₀.toValueLaw D₁.toValueLaw = TwoPartner.env r D₀ D₁ := by
  show envOfLaws r (laws D₀.toValueLaw D₁.toValueLaw) =
    envOfLaws r (fun i => (BilateralTrade.dist D₀ D₁ i).toValueLaw)
  rw [laws_toValueLaw]

/-- The prior is the prior of the bilateral trade environment. -/
theorem prior_toValueLaw :
    prior D₀.toValueLaw D₁.toValueLaw = (BilateralTrade.env D₀ D₁).prior := by
  rw [← prior_eq 0, env_toValueLaw]
  rfl

/-- The gains of a reallocation rule agree. -/
theorem gains_toValueLaw (x : (Fin 2 → ℝ) → unitInterval) :
    gains r D₀.toValueLaw D₁.toValueLaw x = TwoPartner.gains r D₀ D₁ x := by
  unfold gains TwoPartner.gains
  rw [env_toValueLaw]

/-- The first best agrees. -/
theorem firstBest_toValueLaw :
    firstBest r D₀.toValueLaw D₁.toValueLaw = TwoPartner.firstBest r D₀ D₁ := by
  unfold firstBest TwoPartner.firstBest
  rw [env_toValueLaw]

/-- The sets of feasible gains agree. -/
theorem feasibleGains_toValueLaw :
    feasibleGains r D₀.toValueLaw D₁.toValueLaw = TwoPartner.feasibleGains r D₀ D₁ := by
  unfold feasibleGains TwoPartner.feasibleGains gains TwoPartner.gains
  rw [env_toValueLaw]

/-- **Headline.**  For value distributions with densities, the second best of the dissolution
problem for arbitrary laws, at the laws of `D₀` and `D₁`, is the second best
`TwoPartner.secondBest r D₀ D₁`; likewise the first best (`firstBest_toValueLaw`).  So the
statements for all pairs of laws contain the statements for the pairs with densities. -/
theorem secondBest_toValueLaw :
    secondBest r D₀.toValueLaw D₁.toValueLaw = TwoPartner.secondBest r D₀ D₁ := by
  rw [secondBest, TwoPartner.secondBest, feasibleGains_toValueLaw]

/-- Sanity check: a statement for all laws gives the statement of
`TwoPartner.secondBest_le_firstBest` for distributions with densities. -/
example (hr : r ∈ Icc (0 : ℝ) 1) : TwoPartner.secondBest r D₀ D₁ ≤ TwoPartner.firstBest r D₀ D₁ := by
  rw [← secondBest_toValueLaw, ← firstBest_toValueLaw]
  exact secondBest_le_firstBest _ _ hr

end LawTwoPartner

end Auctions
