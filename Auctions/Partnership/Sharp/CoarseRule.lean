/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Law.SurplusDefs
import Auctions.Partnership.Sharp.Cells

/-!
# A rule for the coarsened laws as a rule for the laws

Fix a share `r`, two value laws `L₀`, `L₁`, and `N : ℕ`; write `L₀.coarsen N`, `L₁.coarsen N` for
the laws of the valuations rounded down to the grids of width `1 / (N + 1)`
(`Auctions.Partnership.Sharp.Cells`).  A reallocation rule `y` for the coarsened laws becomes a
rule for `L₀`, `L₁` by rounding the profile first: `coarseRule L₀ L₁ N y θ = y (coarseMap θ)`.

* The interim slope of the new rule at the valuation `t` is the interim slope of `y`, for the
  coarsened laws, at the rounded valuation; this holds at every `t`.  Hence monotone interim
  slopes are inherited.
* For `r ∈ [0, 1]` the gains of the two rules differ by at most the width `1 / (N + 1)`, and the
  first best of `L₀`, `L₁` is at most the first best of the coarsened laws plus the width.

## Main definitions

* `LawTwoPartner.coarseRule`.

## Main statements

* `LawTwoPartner.interimSlope_coarseRule`, `LawTwoPartner.isInterimMonotone_coarseRule`.
* `LawTwoPartner.abs_gains_coarseRule_sub_le`,
  `LawTwoPartner.firstBest_le_firstBest_coarsen_add`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace LawTwoPartner

variable (r : ℝ) (L₀ L₁ : ValueLaw) (N : ℕ) (y : (Fin 2 → ℝ) → unitInterval)

/-- The rule `y` applied to the profile with both valuations rounded down to the grid. -/
noncomputable def coarseRule : (Fin 2 → ℝ) → unitInterval :=
  fun θ => y (coarseMap L₀ L₁ N θ)

theorem coarseRule_apply (θ : Fin 2 → ℝ) :
    coarseRule L₀ L₁ N y θ = y (coarseMap L₀ L₁ N θ) := rfl

variable {y} in
/-- Rounding the profile first keeps a rule measurable. -/
theorem measurable_coarseRule (hy : Measurable y) : Measurable (coarseRule L₀ L₁ N y) :=
  hy.comp (measurable_coarseMap L₀ L₁ N)

/-! ### Interim slopes -/

variable {y} in
/-- The interim slope of the rule `y ∘ coarseMap` for the laws `L₀`, `L₁` at the valuation `t` is
the interim slope of `y` for the coarsened laws at the rounded valuation.  The identity holds at
every `t`: the integral over the profiles of the laws is an integral over their rounded
profiles (`integral_prior_coarsen`), and rounding commutes with replacing the own valuation
(`coarseMap_update`). -/
theorem interimSlope_coarseRule (hy : Measurable y) (i : Fin 2) (t : ℝ) :
    (env r L₀ L₁).interimSlope (coarseRule L₀ L₁ N y) i t =
      (env r (L₀.coarsen N) (L₁.coarsen N)).interimSlope y i
        (gridFloor (laws L₀ L₁ i).lo N t) := by
  have hF : Measurable fun θ' : Fin 2 → ℝ => (env r (L₀.coarsen N) (L₁.coarsen N)).q i
      (y (update θ' i (gridFloor (laws L₀ L₁ i).lo N t))) :=
    ((env r _ _).measurable_q i).comp (hy.comp measurable_update_left)
  have h := integral_prior_coarsen L₀ L₁ N hF
  simp only [← coarseMap_update] at h
  exact h.symm

variable {y} in
/-- If the interim slopes of `y` are monotone for the coarsened laws, the interim slopes of
`y ∘ coarseMap` are monotone for the laws: by `interimSlope_coarseRule` they are the slopes of
`y` at the rounded valuations, and rounding is nondecreasing and maps each type interval into
itself. -/
theorem isInterimMonotone_coarseRule (hy : Measurable y)
    (hm : IsInterimMonotone r (L₀.coarsen N) (L₁.coarsen N) y) :
    IsInterimMonotone r L₀ L₁ (coarseRule L₀ L₁ N y) := by
  intro i s hs t ht hst
  rw [interimSlope_coarseRule r L₀ L₁ N hy, interimSlope_coarseRule r L₀ L₁ N hy]
  have e : (env r (L₀.coarsen N) (L₁.coarsen N)).typeSet i =
      Icc (laws L₀ L₁ i).lo (laws L₀ L₁ i).hi := by
    fin_cases i <;> rfl
  have hs' : s ∈ Icc (laws L₀ L₁ i).lo (laws L₀ L₁ i).hi := hs
  have ht' : t ∈ Icc (laws L₀ L₁ i).lo (laws L₀ L₁ i).hi := ht
  exact hm i (e ▸ gridFloor_mem_Icc hs' N) (e ▸ gridFloor_mem_Icc ht' N)
    (monotone_gridFloor _ N hst)

/-! ### Gains and the first best -/

variable {y} in
/-- The gains of `y` for the coarsened laws, as an integral for the prior of the laws: the rule
`y ∘ coarseMap` is paired with the rounded valuations. -/
theorem gains_coarsen (hy : Measurable y) :
    gains r (L₀.coarsen N) (L₁.coarsen N) y =
      ∫ θ, (((coarseRule L₀ L₁ N y θ : ℝ) - r) * coarseMap L₀ L₁ N θ 0 +
        ((1 - (coarseRule L₀ L₁ N y θ : ℝ)) - (1 - r)) * coarseMap L₀ L₁ N θ 1)
        ∂prior L₀ L₁ := by
  have hc : Measurable fun θ => ((y θ : unitInterval) : ℝ) := measurable_subtype_coe.comp hy
  exact integral_prior_coarsen L₀ L₁ N
    (F := fun θ => ((y θ : ℝ) - r) * θ 0 + ((1 - (y θ : ℝ)) - (1 - r)) * θ 1)
    (((hc.sub_const r).mul (measurable_pi_apply 0)).add
      (((measurable_const.sub hc).sub_const (1 - r)).mul (measurable_pi_apply 1)))

variable {r y} in
/-- For `r ∈ [0, 1]` the gains of `y ∘ coarseMap` for the laws and the gains of `y` for the
coarsened laws differ by at most the width of a cell.

Proof sketch.  Write `M := coarseMap L₀ L₁ N` and `z := coarseRule L₀ L₁ N y`.  The first gains
are `∫ θ, ((z θ - r) * θ 0 + ((1 - z θ) - (1 - r)) * θ 1) ∂prior L₀ L₁` (`gains`, `prior_eq`),
integrable by `integrable_gains_integrand r L₀ L₁ (measurable_coarseRule L₀ L₁ N hy)`; the second
are given by `gains_coarsen`, with an integrable integrand by `integrable_prior_coarsen` applied
to `integrable_gains_integrand r (L₀.coarsen N) (L₁.coarsen N) hy`.  By `integral_sub` the
difference is the integral of `(z θ - r) * ((θ 0 - M θ 0) - (θ 1 - M θ 1))` (`ring`).  Here
`|z θ - r| ≤ 1` (`(z θ).2`, `hr`, `abs_le`) and both `θ i - M θ i` lie in `[0, 1 / (N + 1)]`
(`coarseMap_apply_le`, `sub_lt_coarseMap_apply`), so the integrand has absolute value at most
`1 / (N + 1)` (`abs_mul`, `abs_le`); conclude with `norm_integral_le_of_norm_le_const` and
`probReal_univ`. -/
theorem abs_gains_coarseRule_sub_le (hr : r ∈ Icc (0 : ℝ) 1) (hy : Measurable y) :
    |gains r L₀ L₁ (coarseRule L₀ L₁ N y) - gains r (L₀.coarsen N) (L₁.coarsen N) y| ≤
      1 / ((N : ℝ) + 1) := by
  sorry

variable {r} in
/-- For `r ∈ [0, 1]` the first best of the laws is at most the first best of the coarsened laws
plus the width of a cell.

Proof sketch.  Write `M := coarseMap L₀ L₁ N` and
`f θ := max (θ 0) (θ 1) - (r * θ 0 + (1 - r) * θ 1)`, a measurable function.  By
`integral_prior_coarsen` the first best of the coarsened laws is `∫ θ, f (M θ) ∂prior L₀ L₁`,
with an integrable integrand (`integrable_prior_coarsen`, `integrable_firstBest`).  Pointwise
`f θ ≤ f (M θ) + 1 / (N + 1)`: `max (θ 0) (θ 1) ≤ max (M θ 0) (M θ 1) + 1 / (N + 1)` by
`sub_lt_coarseMap_apply` and `max_le` (`le_max_left`, `le_max_right`), and
`r * M θ 0 + (1 - r) * M θ 1 ≤ r * θ 0 + (1 - r) * θ 1` by `coarseMap_apply_le` and `hr`
(`mul_le_mul_of_nonneg_left`).  Conclude with `integral_mono`, `integral_add`,
`integral_const` and `probReal_univ`. -/
theorem firstBest_le_firstBest_coarsen_add (hr : r ∈ Icc (0 : ℝ) 1) :
    firstBest r L₀ L₁ ≤ firstBest r (L₀.coarsen N) (L₁.coarsen N) + 1 / ((N : ℝ) + 1) := by
  sorry

/-! ### Sanity checks -/

/-- Sanity check: the new rule evaluates `y` at the two rounded valuations. -/
example (θ : Fin 2 → ℝ) :
    coarseRule L₀ L₁ N y θ = y ![gridFloor L₀.lo N (θ 0), gridFloor L₁.lo N (θ 1)] := by
  rw [coarseRule_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Sanity check: a constant rule is not changed. -/
example (x : unitInterval) : coarseRule L₀ L₁ N (fun _ => x) = fun _ => x := rfl

/-- Sanity check: at a profile of grid points the new rule agrees with `y`. -/
example (θ : Fin 2 → ℝ) (h : coarseMap L₀ L₁ N θ = θ) : coarseRule L₀ L₁ N y θ = y θ := by
  rw [coarseRule_apply, h]

end LawTwoPartner

end Auctions
