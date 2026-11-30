/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.Benchmarks

/-!
# Dissolving a two-person partnership with different value distributions

Two partners own shares `r` and `1 - r` of one asset.  Partner `0`'s valuation has the law of
`D₀ : ValueDistribution` on `[D₀.lo, D₀.hi]`, partner `1`'s the law of `D₁` on
`[D₁.lo, D₁.hi]`, independently.  A dissolution mechanism chooses final shares `(x, 1 - x)` with
`x ∈ [0, 1]` and transfers.  A partner of valuation `t` values the final shares, net of the
initial ones, at `(x - r) * t` (partner `0`) and `((1 - x) - (1 - r)) * t = (r - x) * t`
(partner `1`).

## Relation to the library's partnerships

`Partnership.env` (in `Auctions.Partnership.Basic`) has the same values `(xᵢ - shareᵢ) * t`, but
all partners there share one distribution, and an alternative is a whole share vector.  Here the
two partners have distributions `D₀` and `D₁` that may differ, and an alternative is the final
share `x : unitInterval` of partner `0` (partner `1` keeps `1 - x`).  So `TwoPartner.env r D₀ D₁`
is the two-partner case of `Partnership.env` with the share vector `(x, 1 - x)` encoded by `x`
and with a distribution per partner.  The type laws are those of `BilateralTrade.env D₀ D₁`
(coordinate `0` has law `D₀`, coordinate `1` has law `D₁`), so the two environments have the same
prior and the same type box (`prior_eq`, `typeBox_eq`).

## Main definitions

* `TwoPartner.env r D₀ D₁`: the environment.
* `TwoPartner.gains r D₀ D₁ x = E[(x - r) * v₀ + ((1 - x) - (1 - r)) * v₁]`: the expected gains
  of reallocating the asset by the rule `x`.
* `TwoPartner.firstBest r D₀ D₁ = E[max v₀ v₁ - (r * v₀ + (1 - r) * v₁)]`: the gains of giving
  the whole asset to the partner who values it most.
* `TwoPartner.feasibleGains`, `TwoPartner.secondBest`: the gains of Bayesian incentive compatible,
  interim individually rational, ex post budget balanced mechanisms, and their supremum.
* `TwoPartner.swapProfile`: exchanging the two coordinates of a profile.

## Main statements

* `TwoPartner.firstBest_eq`: `firstBest r D₀ D₁ = r * BilateralTrade.firstBest D₀ D₁ +
  (1 - r) * BilateralTrade.firstBest D₁ D₀`.
* `TwoPartner.secondBest_le_firstBest`: `secondBest ≤ firstBest` for `r ∈ [0, 1]`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace TwoPartner

variable (r : ℝ) (D₀ D₁ : ValueDistribution)

/-- The sign of a partner's stake in partner `0`'s final share: `1` for partner `0`, `-1` for
partner `1`. -/
def side : Fin 2 → ℝ :=
  ![1, -1]

/-- The environment of dissolving a two-person partnership with initial shares `r` and `1 - r`:
partner `0`'s valuation has law `D₀`, partner `1`'s law `D₁`, an alternative is partner `0`'s
final share `x`, and a partner of valuation `t` values it at `(x - r) * t` (partner `0`) and
`(r - x) * t` (partner `1`). -/
noncomputable def env : Environment (Fin 2) unitInterval where
  lo i := (BilateralTrade.dist D₀ D₁ i).lo
  hi i := (BilateralTrade.dist D₀ D₁ i).hi
  μ i := (BilateralTrade.dist D₀ D₁ i).law
  isProbabilityMeasure_μ i := (BilateralTrade.dist D₀ D₁ i).isProbabilityMeasure_law
  μ_Icc i := (BilateralTrade.dist D₀ D₁ i).law_Icc
  q i x := side i * ((x : ℝ) - r)
  c _ _ := 0
  measurable_q _ := measurable_const.mul (measurable_subtype_coe.sub_const _)
  measurable_c _ := measurable_const
  bounded_q i := ⟨1 + |r|, fun x => by
    have h : |(x : ℝ) - r| ≤ 1 + |r| :=
      (abs_sub _ _).trans (by rw [abs_of_nonneg x.2.1]; linarith [x.2.2])
    have hs : |side i| = 1 := by fin_cases i <;> simp [side]
    rw [abs_mul, hs, one_mul]
    exact h⟩
  bounded_c _ := ⟨0, fun _ => by simp⟩

@[simp] theorem env_q_zero (x : unitInterval) : (env r D₀ D₁).q 0 x = (x : ℝ) - r := by
  show side 0 * ((x : ℝ) - r) = (x : ℝ) - r
  rw [show side 0 = 1 from rfl]
  ring

@[simp] theorem env_q_one (x : unitInterval) : (env r D₀ D₁).q 1 x = r - (x : ℝ) := by
  show side 1 * ((x : ℝ) - r) = r - (x : ℝ)
  rw [show side 1 = -1 from rfl]
  ring

@[simp] theorem env_c (i : Fin 2) (x : unitInterval) : (env r D₀ D₁).c i x = 0 := rfl

/-- The dissolution environment has the prior of the bilateral trade environment with seller
`D₀` and buyer `D₁`. -/
theorem prior_eq : (env r D₀ D₁).prior = (BilateralTrade.env D₀ D₁).prior :=
  rfl

theorem typeSet_eq (i : Fin 2) : (env r D₀ D₁).typeSet i = (BilateralTrade.env D₀ D₁).typeSet i :=
  rfl

theorem typeBox_eq : (env r D₀ D₁).typeBox = (BilateralTrade.env D₀ D₁).typeBox :=
  rfl

/-- The expected gains of the reallocation rule `x` (partner `0`'s final share):
`E[(x - r) * v₀ + ((1 - x) - (1 - r)) * v₁]`. -/
noncomputable def gains (x : (Fin 2 → ℝ) → unitInterval) : ℝ :=
  ∫ θ, (((x θ : ℝ) - r) * θ 0 + ((1 - (x θ : ℝ)) - (1 - r)) * θ 1) ∂(env r D₀ D₁).prior

/-- The first-best gains `E[max v₀ v₁ - (r * v₀ + (1 - r) * v₁)]`: the whole asset goes to the
partner with the higher valuation. -/
noncomputable def firstBest : ℝ :=
  ∫ θ, (max (θ 0) (θ 1) - (r * θ 0 + (1 - r) * θ 1)) ∂(env r D₀ D₁).prior

/-- The expected gains of Bayesian incentive compatible, interim individually rational, ex post
budget balanced dissolution mechanisms. -/
def feasibleGains : Set ℝ :=
  {g | ∃ M : Mechanism (env r D₀ D₁),
    M.IsBIC ∧ M.IsIR ∧ M.IsBudgetBalanced ∧ gains r D₀ D₁ M.alloc = g}

/-- The second-best gains: the supremum of the gains of Bayesian incentive compatible, interim
individually rational, ex post budget balanced dissolution mechanisms. -/
noncomputable def secondBest : ℝ :=
  sSup (feasibleGains r D₀ D₁)

/-! ### Exchanging the two coordinates -/

/-- Exchanging the two coordinates of a profile: `swapProfile θ = ![θ 1, θ 0]`. -/
noncomputable def swapProfile : (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) :=
  MeasurableEquiv.arrowCongr' (Equiv.swap 0 1) (MeasurableEquiv.refl ℝ)

@[simp] theorem swapProfile_zero (θ : Fin 2 → ℝ) : swapProfile θ 0 = θ 1 := rfl

@[simp] theorem swapProfile_one (θ : Fin 2 → ℝ) : swapProfile θ 1 = θ 0 := rfl

theorem swapProfile_update_zero (θ : Fin 2 → ℝ) (s : ℝ) :
    swapProfile (update θ 0 s) = update (swapProfile θ) 1 s := by
  ext j; fin_cases j <;> simp

theorem swapProfile_update_one (θ : Fin 2 → ℝ) (s : ℝ) :
    swapProfile (update θ 1 s) = update (swapProfile θ) 0 s := by
  ext j; fin_cases j <;> simp

/-- Exchanging the coordinates maps the prior with laws `(D₀, D₁)` to the prior with laws
`(D₁, D₀)`. -/
theorem measurePreserving_swapProfile :
    MeasurePreserving swapProfile (BilateralTrade.env D₀ D₁).prior
      (BilateralTrade.env D₁ D₀).prior :=
  measurePreserving_arrowCongr' _ _ _ _ fun i => by
    fin_cases i <;> exact MeasurePreserving.id _

/-- A profile is in the type box for `(D₀, D₁)` exactly when its swap is in the type box for
`(D₁, D₀)`. -/
theorem swapProfile_mem_typeBox_iff {θ : Fin 2 → ℝ} :
    swapProfile θ ∈ (BilateralTrade.env D₁ D₀).typeBox ↔ θ ∈ (BilateralTrade.env D₀ D₁).typeBox := by
  rw [BilateralTrade.mem_typeBox_iff, BilateralTrade.mem_typeBox_iff, swapProfile_zero,
    swapProfile_one, and_comm]

/-- Integrating a function of the swapped profile for `(D₀, D₁)` is integrating the function for
`(D₁, D₀)`. -/
theorem integral_swapProfile (f : (Fin 2 → ℝ) → ℝ) :
    ∫ θ, f (swapProfile θ) ∂(BilateralTrade.env D₀ D₁).prior =
      ∫ θ, f θ ∂(BilateralTrade.env D₁ D₀).prior :=
  (measurePreserving_swapProfile D₀ D₁).integral_comp' f

/-- A function integrable for `(D₁, D₀)`, composed with the swap, is integrable for
`(D₀, D₁)`. -/
theorem integrable_comp_swapProfile {f : (Fin 2 → ℝ) → ℝ}
    (hf : Integrable f (BilateralTrade.env D₁ D₀).prior) :
    Integrable (fun θ => f (swapProfile θ)) (BilateralTrade.env D₀ D₁).prior :=
  (measurePreserving_swapProfile D₀ D₁).integrable_comp_of_integrable hf

/-! ### The first best -/

/-- The first-best gains from trade with the roles exchanged, as an integral for `(D₀, D₁)`:
`BilateralTrade.firstBest D₁ D₀ = E[max (v₀ - v₁) 0]`. -/
theorem firstBest_swap :
    BilateralTrade.firstBest D₁ D₀ =
      ∫ θ, max (θ 0 - θ 1) 0 ∂(BilateralTrade.env D₀ D₁).prior := by
  rw [BilateralTrade.firstBest, ← integral_swapProfile D₀ D₁]
  simp

theorem integrable_max_sub_swap :
    Integrable (fun θ : Fin 2 → ℝ => max (θ 0 - θ 1) 0) (BilateralTrade.env D₀ D₁).prior := by
  simpa using integrable_comp_swapProfile D₀ D₁ (BilateralTrade.integrable_max_sub D₁ D₀)

/-- The first-best integrand splits into the two lots: giving partner `0`'s lot to partner `1`
when `v₁ ≥ v₀`, and partner `1`'s lot to partner `0` when `v₀ ≥ v₁`. -/
theorem firstBest_integrand_eq (a b : ℝ) :
    max a b - (r * a + (1 - r) * b) = r * max (b - a) 0 + (1 - r) * max (a - b) 0 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h)]
    ring
  · rw [max_eq_left h, max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]
    ring

/-- **Headline.**  For every `r`, the first-best gains of dissolving the partnership are the
share-weighted sum of two bilateral first bests: partner `0` selling the lot `r` to partner `1`
(seller `D₀`, buyer `D₁`) and partner `1` selling the lot `1 - r` to partner `0` (seller `D₁`,
buyer `D₀`):
`firstBest r D₀ D₁ = r * BilateralTrade.firstBest D₀ D₁ +
  (1 - r) * BilateralTrade.firstBest D₁ D₀`. -/
theorem firstBest_eq :
    firstBest r D₀ D₁ =
      r * BilateralTrade.firstBest D₀ D₁ + (1 - r) * BilateralTrade.firstBest D₁ D₀ := by
  have h01 : BilateralTrade.firstBest D₀ D₁ =
      ∫ θ, max (θ 1 - θ 0) 0 ∂(BilateralTrade.env D₀ D₁).prior := rfl
  rw [firstBest_swap D₀ D₁, h01, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((BilateralTrade.integrable_max_sub D₀ D₁).const_mul r)
      ((integrable_max_sub_swap D₀ D₁).const_mul (1 - r))]
  simp only [firstBest, firstBest_integrand_eq]
  rfl

theorem integrable_firstBest :
    Integrable (fun θ : Fin 2 → ℝ => max (θ 0) (θ 1) - (r * θ 0 + (1 - r) * θ 1))
      (env r D₀ D₁).prior := by
  simp only [firstBest_integrand_eq]
  exact ((BilateralTrade.integrable_max_sub D₀ D₁).const_mul r).add
    ((integrable_max_sub_swap D₀ D₁).const_mul (1 - r))

variable {r}

/-- For `r ∈ [0, 1]` the first best is nonnegative. -/
theorem firstBest_nonneg (hr : r ∈ Icc (0 : ℝ) 1) : 0 ≤ firstBest r D₀ D₁ := by
  rw [firstBest_eq]
  exact add_nonneg (mul_nonneg hr.1 (BilateralTrade.firstBest_nonneg D₀ D₁))
    (mul_nonneg (sub_nonneg.2 hr.2) (BilateralTrade.firstBest_nonneg D₁ D₀))

/-- For `r ∈ [0, 1]`, no reallocation rule has larger gains than the first best.  (No
measurability is assumed: the gains of a non-integrable rule are `0`.) -/
theorem gains_le_firstBest (hr : r ∈ Icc (0 : ℝ) 1) (x : (Fin 2 → ℝ) → unitInterval) :
    gains r D₀ D₁ x ≤ firstBest r D₀ D₁ := by
  by_cases hi : Integrable
      (fun θ : Fin 2 → ℝ => ((x θ : ℝ) - r) * θ 0 + ((1 - (x θ : ℝ)) - (1 - r)) * θ 1)
      (env r D₀ D₁).prior
  · refine integral_mono hi (integrable_firstBest r D₀ D₁) fun θ => ?_
    have h0 := mul_le_mul_of_nonneg_left (le_max_left (θ 0) (θ 1)) (x θ).2.1
    have h1 := mul_le_mul_of_nonneg_left (le_max_right (θ 0) (θ 1)) (sub_nonneg.2 (x θ).2.2)
    simp only
    nlinarith
  · rw [gains, integral_undef hi]
    exact firstBest_nonneg D₀ D₁ hr

/-- For `r ∈ [0, 1]` the mechanism that keeps the initial shares and makes no transfers. -/
noncomputable def noTrade (hr : r ∈ Icc (0 : ℝ) 1) : Mechanism (env r D₀ D₁) where
  alloc _ := ⟨r, hr⟩
  payment _ _ := 0
  measurable_alloc := measurable_const
  measurable_payment _ := measurable_const
  integrable_payment _ := integrable_zero _ _ _
  integrable_payment_update _ _ _ := integrable_zero _ _ _

theorem interimUtility_noTrade (hr : r ∈ Icc (0 : ℝ) 1) (i : Fin 2) (t s : ℝ) :
    (noTrade D₀ D₁ hr).interimUtility i t s = 0 := by
  fin_cases i <;> simp [Mechanism.interimUtility_def, Environment.value_def, noTrade]

/-- For `r ∈ [0, 1]`, keeping the initial shares is feasible and has zero gains. -/
theorem zero_mem_feasibleGains (hr : r ∈ Icc (0 : ℝ) 1) : (0 : ℝ) ∈ feasibleGains r D₀ D₁ := by
  refine ⟨noTrade D₀ D₁ hr, fun i t _ s _ => ?_, fun i t _ => ?_, fun θ _ => ?_, ?_⟩
  · simp [Mechanism.truthfulUtility, interimUtility_noTrade]
  · simp [Mechanism.truthfulUtility, interimUtility_noTrade]
  · simp [noTrade]
  · simp [gains, noTrade]

theorem feasibleGains_nonempty (hr : r ∈ Icc (0 : ℝ) 1) : (feasibleGains r D₀ D₁).Nonempty :=
  ⟨0, zero_mem_feasibleGains D₀ D₁ hr⟩

theorem bddAbove_feasibleGains (hr : r ∈ Icc (0 : ℝ) 1) : BddAbove (feasibleGains r D₀ D₁) :=
  ⟨firstBest r D₀ D₁, fun _ ⟨M, _, _, _, hg⟩ => hg ▸ gains_le_firstBest D₀ D₁ hr M.alloc⟩

/-- The gains of a feasible mechanism are at most the second best. -/
theorem gains_le_secondBest (hr : r ∈ Icc (0 : ℝ) 1) {M : Mechanism (env r D₀ D₁)}
    (hBIC : M.IsBIC) (hIR : M.IsIR) (hBB : M.IsBudgetBalanced) :
    gains r D₀ D₁ M.alloc ≤ secondBest r D₀ D₁ :=
  le_csSup (bddAbove_feasibleGains D₀ D₁ hr) ⟨M, hBIC, hIR, hBB, rfl⟩

/-- For `r ∈ [0, 1]` the second best is nonnegative. -/
theorem secondBest_nonneg (hr : r ∈ Icc (0 : ℝ) 1) : 0 ≤ secondBest r D₀ D₁ :=
  le_csSup (bddAbove_feasibleGains D₀ D₁ hr) (zero_mem_feasibleGains D₀ D₁ hr)

/-- **Headline.**  For `r ∈ [0, 1]`, the second-best gains of dissolving the partnership are at
most the first-best gains. -/
theorem secondBest_le_firstBest (hr : r ∈ Icc (0 : ℝ) 1) :
    secondBest r D₀ D₁ ≤ firstBest r D₀ D₁ :=
  csSup_le (feasibleGains_nonempty D₀ D₁ hr) fun _ ⟨M, _, _, _, hg⟩ =>
    hg ▸ gains_le_firstBest D₀ D₁ hr M.alloc

end TwoPartner

end Auctions
