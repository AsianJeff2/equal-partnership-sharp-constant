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
  `LawTwoPartner.firstBest_le_firstBest_coarsen_add`, with the bounds at each profile
  `LawTwoPartner.abs_gains_integrand_coarseRule_sub_le` and
  `LawTwoPartner.firstBest_integrand_le_coarseMap_add`.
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

variable {r} in
/-- For `r ∈ [0, 1]` and every profile, the integrand of the gains of `y ∘ coarseMap` at the
profile and at the rounded profile differ by at most the width of a cell.

Proof sketch.  Write `M := coarseMap L₀ L₁ N θ` and `z := (coarseRule L₀ L₁ N y θ : ℝ)`.  The
difference is `(z - r) * ((θ 0 - M 0) - (θ 1 - M 1))` (`ring`).  Here `|z - r| ≤ 1`
(`(coarseRule L₀ L₁ N y θ).2`, `hr`, `abs_le`) and both `θ i - M i` lie in `[0, 1 / (N + 1)]`
(`coarseMap_apply_le`, `sub_lt_coarseMap_apply`), so their difference has absolute value at
most `1 / (N + 1)` (`abs_le`).  Conclude with `abs_mul`, `mul_le_mul` and `one_mul`. -/
theorem abs_gains_integrand_coarseRule_sub_le (hr : r ∈ Icc (0 : ℝ) 1) (θ : Fin 2 → ℝ) :
    |(((coarseRule L₀ L₁ N y θ : ℝ) - r) * θ 0 +
          ((1 - (coarseRule L₀ L₁ N y θ : ℝ)) - (1 - r)) * θ 1) -
        (((coarseRule L₀ L₁ N y θ : ℝ) - r) * coarseMap L₀ L₁ N θ 0 +
          ((1 - (coarseRule L₀ L₁ N y θ : ℝ)) - (1 - r)) * coarseMap L₀ L₁ N θ 1)| ≤
      1 / ((N : ℝ) + 1) := by
  have hz0 : (0 : ℝ) ≤ (coarseRule L₀ L₁ N y θ : ℝ) := (coarseRule L₀ L₁ N y θ).2.1
  have hz1 : (coarseRule L₀ L₁ N y θ : ℝ) ≤ 1 := (coarseRule L₀ L₁ N y θ).2.2
  have a0 := coarseMap_apply_le L₀ L₁ N θ 0
  have a1 := coarseMap_apply_le L₀ L₁ N θ 1
  have b0 := sub_lt_coarseMap_apply L₀ L₁ N θ 0
  have b1 := sub_lt_coarseMap_apply L₀ L₁ N θ 1
  generalize (coarseRule L₀ L₁ N y θ : ℝ) = z at *
  generalize coarseMap L₀ L₁ N θ 0 = m₀ at *
  generalize coarseMap L₀ L₁ N θ 1 = m₁ at *
  have e : ((z - r) * θ 0 + ((1 - z) - (1 - r)) * θ 1) - ((z - r) * m₀ + ((1 - z) - (1 - r)) * m₁) =
      (z - r) * ((θ 0 - m₀) - (θ 1 - m₁)) := by ring
  rw [e, abs_mul]
  have h1 : |z - r| ≤ 1 := abs_le.2 ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩
  have h2 : |(θ 0 - m₀) - (θ 1 - m₁)| ≤ 1 / ((N : ℝ) + 1) :=
    abs_le.2 ⟨by linarith, by linarith⟩
  calc |z - r| * |(θ 0 - m₀) - (θ 1 - m₁)| ≤ 1 * (1 / ((N : ℝ) + 1)) :=
        mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = 1 / ((N : ℝ) + 1) := one_mul _

variable {r y} in
/-- For `r ∈ [0, 1]` the gains of `y ∘ coarseMap` for the laws and the gains of `y` for the
coarsened laws differ by at most the width of a cell.

The first gains are an integral for the prior of the laws, and so are the second
(`gains_coarsen`); both integrands are integrable, and the integrands differ by at most the
width at every profile (`abs_gains_integrand_coarseRule_sub_le`). -/
theorem abs_gains_coarseRule_sub_le (hr : r ∈ Icc (0 : ℝ) 1) (hy : Measurable y) :
    |gains r L₀ L₁ (coarseRule L₀ L₁ N y) - gains r (L₀.coarsen N) (L₁.coarsen N) y| ≤
      1 / ((N : ℝ) + 1) := by
  have hc : Measurable fun θ => ((y θ : unitInterval) : ℝ) := measurable_subtype_coe.comp hy
  have h1 := integrable_gains_integrand r L₀ L₁ (measurable_coarseRule L₀ L₁ N hy)
  have h2 : Integrable (fun θ => ((coarseRule L₀ L₁ N y θ : ℝ) - r) * coarseMap L₀ L₁ N θ 0 +
      ((1 - (coarseRule L₀ L₁ N y θ : ℝ)) - (1 - r)) * coarseMap L₀ L₁ N θ 1) (prior L₀ L₁) :=
    integrable_prior_coarsen L₀ L₁ N
      (F := fun θ => ((y θ : ℝ) - r) * θ 0 + ((1 - (y θ : ℝ)) - (1 - r)) * θ 1)
      (((hc.sub_const r).mul (measurable_pi_apply 0)).add
        (((measurable_const.sub hc).sub_const (1 - r)).mul (measurable_pi_apply 1)))
      (integrable_gains_integrand r (L₀.coarsen N) (L₁.coarsen N) hy)
  have e : gains r L₀ L₁ (coarseRule L₀ L₁ N y) =
      ∫ θ, (((coarseRule L₀ L₁ N y θ : ℝ) - r) * θ 0 +
        ((1 - (coarseRule L₀ L₁ N y θ : ℝ)) - (1 - r)) * θ 1) ∂prior L₀ L₁ := rfl
  rw [e, gains_coarsen r L₀ L₁ N hy, ← integral_sub h1 h2, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1 / ((N : ℝ) + 1))
    (ae_of_all _ fun θ => ?_)).trans (by rw [probReal_univ, mul_one])
  rw [Real.norm_eq_abs]
  exact abs_gains_integrand_coarseRule_sub_le L₀ L₁ N y hr θ

variable {r} in
/-- For `r ∈ [0, 1]` and every profile, the first-best integrand at the profile is at most the
first-best integrand at the rounded profile plus the width of a cell.

Proof sketch.  Write `M := coarseMap L₀ L₁ N θ`.  `max (θ 0) (θ 1) ≤ max (M 0) (M 1) + 1 / (N + 1)`
by `sub_lt_coarseMap_apply` and `max_le` (`le_max_left`, `le_max_right`), and
`r * M 0 + (1 - r) * M 1 ≤ r * θ 0 + (1 - r) * θ 1` by `coarseMap_apply_le` and `hr`
(`mul_le_mul_of_nonneg_left`, `add_le_add`).  `linarith`. -/
theorem firstBest_integrand_le_coarseMap_add (hr : r ∈ Icc (0 : ℝ) 1) (θ : Fin 2 → ℝ) :
    max (θ 0) (θ 1) - (r * θ 0 + (1 - r) * θ 1) ≤
      max (coarseMap L₀ L₁ N θ 0) (coarseMap L₀ L₁ N θ 1) -
        (r * coarseMap L₀ L₁ N θ 0 + (1 - r) * coarseMap L₀ L₁ N θ 1) + 1 / ((N : ℝ) + 1) := by
  have a0 := coarseMap_apply_le L₀ L₁ N θ 0
  have a1 := coarseMap_apply_le L₀ L₁ N θ 1
  have b0 := sub_lt_coarseMap_apply L₀ L₁ N θ 0
  have b1 := sub_lt_coarseMap_apply L₀ L₁ N θ 1
  generalize coarseMap L₀ L₁ N θ 0 = m₀ at *
  generalize coarseMap L₀ L₁ N θ 1 = m₁ at *
  have c0 : r * m₀ ≤ r * θ 0 := mul_le_mul_of_nonneg_left a0 hr.1
  have c1 : (1 - r) * m₁ ≤ (1 - r) * θ 1 := mul_le_mul_of_nonneg_left a1 (by linarith [hr.2])
  have hmax : max (θ 0) (θ 1) ≤ max m₀ m₁ + 1 / ((N : ℝ) + 1) :=
    max_le (by linarith [le_max_left m₀ m₁]) (by linarith [le_max_right m₀ m₁])
  linarith

variable {r} in
/-- For `r ∈ [0, 1]` the first best of the laws is at most the first best of the coarsened laws
plus the width of a cell.

The first best of the coarsened laws is the integral, for the prior of the laws, of the
first-best integrand at the rounded profile (`integral_prior_coarsen`); the integrand at the
profile is at most the integrand at the rounded profile plus the width
(`firstBest_integrand_le_coarseMap_add`). -/
theorem firstBest_le_firstBest_coarsen_add (hr : r ∈ Icc (0 : ℝ) 1) :
    firstBest r L₀ L₁ ≤ firstBest r (L₀.coarsen N) (L₁.coarsen N) + 1 / ((N : ℝ) + 1) := by
  have hF : Measurable fun θ : Fin 2 → ℝ => max (θ 0) (θ 1) - (r * θ 0 + (1 - r) * θ 1) :=
    ((measurable_pi_apply 0).max (measurable_pi_apply 1)).sub
      ((measurable_const.mul (measurable_pi_apply 0)).add
        (measurable_const.mul (measurable_pi_apply 1)))
  have e : firstBest r (L₀.coarsen N) (L₁.coarsen N) =
      ∫ θ, (max (coarseMap L₀ L₁ N θ 0) (coarseMap L₀ L₁ N θ 1) -
        (r * coarseMap L₀ L₁ N θ 0 + (1 - r) * coarseMap L₀ L₁ N θ 1)) ∂prior L₀ L₁ :=
    integral_prior_coarsen L₀ L₁ N hF
  have hint := integrable_prior_coarsen L₀ L₁ N hF
    (integrable_firstBest r (L₀.coarsen N) (L₁.coarsen N))
  have e' : firstBest r L₀ L₁ =
      ∫ θ, (max (θ 0) (θ 1) - (r * θ 0 + (1 - r) * θ 1)) ∂prior L₀ L₁ := rfl
  rw [e, e']
  calc ∫ θ, (max (θ 0) (θ 1) - (r * θ 0 + (1 - r) * θ 1)) ∂prior L₀ L₁
      ≤ ∫ θ, (max (coarseMap L₀ L₁ N θ 0) (coarseMap L₀ L₁ N θ 1) -
          (r * coarseMap L₀ L₁ N θ 0 + (1 - r) * coarseMap L₀ L₁ N θ 1) +
          1 / ((N : ℝ) + 1)) ∂prior L₀ L₁ :=
        integral_mono (integrable_firstBest r L₀ L₁) (hint.add (integrable_const _))
          fun θ => firstBest_integrand_le_coarseMap_add L₀ L₁ N hr θ
    _ = _ := by
        rw [integral_add hint (integrable_const _), integral_const, probReal_univ, one_smul]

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
