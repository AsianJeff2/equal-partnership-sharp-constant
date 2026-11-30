/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Main

/-!
# Example: two partners with uniform valuations

Two partners own the shares `r` and `1 - r` of an asset, and their valuations are independent
and uniform on `[0, 1]`.  Then `G u = u`, `g u = 1`, the worst-off valuation of a partner is the
partner's share, and the Cramton–Gibbons–Klemperer sum is

`1 / 3 - (r ^ 2 + (1 - r) ^ 2) / 2`.

It equals `1 / 12` for equal shares and `-1 / 6` when one partner owns everything: the equal
partnership can be dissolved efficiently, the one-owner partnership (bilateral trade, as in
Myerson and Satterthwaite) cannot.

This instance shows that the hypotheses of `Partnership.isDissolvable_iff` are satisfiable.
-/

open MeasureTheory Set

namespace Auctions

/-- Two partners with shares `r` and `1 - r` and valuations uniform on `[0, 1]`. -/
noncomputable def uniformPartnership (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) : Partnership (Fin 2) where
  share := ![r, 1 - r]
  share_nonneg i := by fin_cases i <;> simp [h0, h1]
  sum_share := by simp
  dist := ValueDistribution.uniform 0 1 one_pos

namespace uniformPartnership

variable (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1)

example : (uniformPartnership r h0 h1).share 0 = r := rfl

example : (uniformPartnership r h0 h1).share 1 = 1 - r := rfl

/-- The distribution function of the single rival's valuation is the identity on `[0, 1]`. -/
theorem rivalCdf_eq {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (uniformPartnership r h0 h1).rivalCdf u = u := by
  have h : (uniformPartnership r h0 h1).rivalCdf u
      = (ValueDistribution.uniform 0 1 one_pos).cdf u ^ 1 := rfl
  rw [h, ValueDistribution.cdf_uniform one_pos hu]
  simp

/-- The density of the single rival's valuation is `1`. -/
theorem rivalPdf_eq (u : ℝ) : (uniformPartnership r h0 h1).rivalPdf u = 1 := by
  have h : (uniformPartnership r h0 h1).rivalPdf u
      = ((1 : ℕ) : ℝ) * (ValueDistribution.uniform 0 1 one_pos).cdf u ^ 0 * (1 - 0)⁻¹ := rfl
  rw [h]
  simp

/-- The distribution function is the identity on `[0, 1]`. -/
theorem cdf_eq {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : (uniformPartnership r h0 h1).dist.cdf u = u := by
  have h : (uniformPartnership r h0 h1).dist = ValueDistribution.uniform 0 1 one_pos := rfl
  rw [h, ValueDistribution.cdf_uniform one_pos hu]
  simp

/-- The worst-off valuation of a partner equals the partner's share.

Proof sketch. `(Partnership.eq_worstOffValue _ _ _).symm`: the share lies in `[0, 1]`
(`Partnership.share_mem_Icc`), which is the interval of the uniform distribution, and
`rivalCdf_eq` at the share. -/
theorem worstOffValue_eq (i : Fin 2) :
    (uniformPartnership r h0 h1).worstOffValue i = (uniformPartnership r h0 h1).share i := by
  have hmem := (uniformPartnership r h0 h1).share_mem_Icc i
  exact ((uniformPartnership r h0 h1).eq_worstOffValue hmem (rivalCdf_eq r h0 h1 hmem)).symm

/-- The term of the Cramton–Gibbons–Klemperer sum for a worst-off valuation `ρ ∈ [0, 1]`. -/
theorem surplusTerm_eq {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    ((∫ u in ρ..1, (1 - (uniformPartnership r h0 h1).dist.cdf u) * u
        * (uniformPartnership r h0 h1).rivalPdf u)
      - ∫ u in (0 : ℝ)..ρ, (uniformPartnership r h0 h1).dist.cdf u * u
        * (uniformPartnership r h0 h1).rivalPdf u) = 1 / 6 - ρ ^ 2 / 2 := by
  have e1 : (∫ u in ρ..1, (1 - (uniformPartnership r h0 h1).dist.cdf u) * u
      * (uniformPartnership r h0 h1).rivalPdf u) = ∫ u in ρ..1, (u - u ^ 2) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hρ.2] at hu
    simp only [rivalPdf_eq, cdf_eq r h0 h1 ⟨hρ.1.trans hu.1, hu.2⟩]
    ring
  have e2 : (∫ u in (0 : ℝ)..ρ, (uniformPartnership r h0 h1).dist.cdf u * u
      * (uniformPartnership r h0 h1).rivalPdf u) = ∫ u in (0 : ℝ)..ρ, u ^ 2 := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hρ.1] at hu
    simp only [rivalPdf_eq, cdf_eq r h0 h1 ⟨hu.1, hu.2.trans hρ.2⟩]
    ring
  rw [e1, e2, intervalIntegral.integral_sub (f := fun u : ℝ => u) (g := fun u : ℝ => u ^ 2)
    (continuous_id.intervalIntegrable _ _)
    ((continuous_pow 2).intervalIntegrable _ _), integral_id, integral_pow, integral_pow]
  ring

/-- The Cramton–Gibbons–Klemperer sum of the uniform two-partner partnership.

Proof sketch. Unfold `Partnership.dissolutionSurplus` with `Fin.sum_univ_two`, rewrite the
worst-off valuations with `worstOffValue_eq` and the integrands with `rivalPdf_eq` and `cdf_eq`
(`intervalIntegral.integral_congr`; the integration intervals lie in `[0, 1]`).  For a share
`ρ ∈ [0, 1]` the term is
`∫ u in ρ..1, (1 - u) * u - ∫ u in 0..ρ, u * u = 1 / 6 - ρ ^ 2 / 2`
(`integral_id`, `integral_pow`, `intervalIntegral.integral_sub`, or the fundamental theorem of
calculus with the antiderivatives `u ^ 2 / 2 - u ^ 3 / 3` and `u ^ 3 / 3`).  Add the terms for
`ρ = r` and `ρ = 1 - r`. -/
theorem dissolutionSurplus_eq :
    (uniformPartnership r h0 h1).dissolutionSurplus = 1 / 3 - (r ^ 2 + (1 - r) ^ 2) / 2 := by
  have hr : r ∈ Icc (0 : ℝ) 1 := ⟨h0, h1⟩
  have hr' : 1 - r ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h := surplusTerm_eq r h0 h1 hr
  have h' := surplusTerm_eq r h0 h1 hr'
  simp only [Partnership.dissolutionSurplus, Fin.sum_univ_two, worstOffValue_eq]
  rw [show (uniformPartnership r h0 h1).share 0 = r from rfl,
    show (uniformPartnership r h0 h1).share 1 = 1 - r from rfl,
    show (uniformPartnership r h0 h1).dist.lo = 0 from rfl,
    show (uniformPartnership r h0 h1).dist.hi = 1 from rfl, h, h']
  ring

end uniformPartnership

/-- With equal shares the Cramton–Gibbons–Klemperer sum is `1 / 12`. -/
theorem dissolutionSurplus_uniformPartnership_half :
    (uniformPartnership (1 / 2) (by norm_num) (by norm_num)).dissolutionSurplus = 1 / 12 := by
  rw [uniformPartnership.dissolutionSurplus_eq]
  norm_num

/-- With a single owner the Cramton–Gibbons–Klemperer sum is `-1 / 6`. -/
theorem dissolutionSurplus_uniformPartnership_one :
    (uniformPartnership 1 zero_le_one le_rfl).dissolutionSurplus = -1 / 6 := by
  rw [uniformPartnership.dissolutionSurplus_eq]
  norm_num

/-- The equal partnership with uniform valuations can be dissolved efficiently. -/
theorem isDissolvable_uniformPartnership_half :
    (uniformPartnership (1 / 2) (by norm_num) (by norm_num)).IsDissolvable := by
  rw [Partnership.isDissolvable_iff, dissolutionSurplus_uniformPartnership_half]
  norm_num

/-- Bilateral trade with uniform valuations: the one-owner partnership cannot be dissolved
efficiently. -/
theorem not_isDissolvable_uniformPartnership_one :
    ¬(uniformPartnership 1 zero_le_one le_rfl).IsDissolvable := by
  rw [Partnership.isDissolvable_iff, dissolutionSurplus_uniformPartnership_one]
  norm_num

end Auctions
