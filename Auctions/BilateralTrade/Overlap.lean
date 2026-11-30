/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.BilateralTrade.Existence

/-!
# Overlapping supports: the multiplier is interior

When the open intervals of costs and values overlap (`B.lo < S.hi` and `S.lo < B.hi`), the
efficient trade rule has strictly negative virtual surplus and `tradeRule S B 1` has strictly
positive virtual surplus.  So the `α` of Myerson and Satterthwaite's Theorem 2 lies in the open
interval `(0, 1)`: the second-best mechanism is neither ex post efficient nor the rule
`tradeRule S B 1` (`exists_secondBest_of_overlap`).

Both strict inequalities come from a rectangle of positive probability at the corner
`(S.lo, B.hi)` of the type box.
-/

open MeasureTheory Function Set

namespace Auctions

namespace BilateralTrade

variable (S B : ValueDistribution)

/-- Low costs together with high values have positive probability.

Proof sketch. The set is `Set.univ.pi ![Iio x, Ioi y]`-shaped: write it as
`Set.univ.pi fun i => ![Iio x, Ioi y] i` (`ext θ`, `Fin.forall_fin_two`), apply `Measure.pi_pi`
(`prior` is `Measure.pi (env S B).μ`), `Fin.prod_univ_two`, and multiply
`S.law_Iio_pos hx` and `B.law_Ioi_pos hy` (`ENNReal.mul_pos`, `ne_of_gt`). -/
theorem prior_corner_pos {x y : ℝ} (hx : S.lo < x) (hy : y < B.hi) :
    0 < (env S B).prior {θ | θ 0 < x ∧ y < θ 1} := by
  have hset : {θ : Fin 2 → ℝ | θ 0 < x ∧ y < θ 1} = Set.univ.pi fun i => ![Iio x, Ioi y] i := by
    ext θ
    simp [Fin.forall_fin_two]
  rw [hset, Environment.prior, Measure.pi_pi, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, env_μ_zero, env_μ_one]
  exact ENNReal.mul_pos (S.law_Iio_pos hx).ne' (B.law_Ioi_pos hy).ne'

/-- A function that is nonnegative on the type box and positive on a corner rectangle has
positive expectation.

Proof sketch. `integral_pos_iff_support_of_nonneg_ae` (nonnegativity almost everywhere from
`(env S B).ae_mem_typeBox`) reduces the claim to `0 < prior (support f)`.  Otherwise the
support is null, so `f θ = 0` for almost every `θ` (`measure_eq_zero_iff_ae_notMem`); together
with `(env S B).ae_mem_typeBox` and `hpos`, almost no `θ` lies in the corner set, so the corner
set is null (`measure_eq_zero_iff_ae_notMem` again), contradicting `prior_corner_pos`. -/
theorem integral_pos_of_pos_on_corner {f : (Fin 2 → ℝ) → ℝ} (hf : Integrable f (env S B).prior)
    (h0 : ∀ θ ∈ (env S B).typeBox, 0 ≤ f θ) {x y : ℝ} (hx : S.lo < x) (hy : y < B.hi)
    (hpos : ∀ θ ∈ (env S B).typeBox, θ 0 < x → y < θ 1 → 0 < f θ) :
    0 < ∫ θ, f θ ∂(env S B).prior := by
  have hnn : 0 ≤ᵐ[(env S B).prior] f := (env S B).ae_mem_typeBox.mono h0
  rw [integral_pos_iff_support_of_nonneg_ae hnn hf]
  refine lt_of_lt_of_le (prior_corner_pos S B hx hy) (measure_mono_ae ?_)
  filter_upwards [(env S B).ae_mem_typeBox] with θ hθ hc
  exact (hpos θ hθ hc.1 hc.2).ne'

/-- Near the corner `(S.lo, B.hi)` of the type box the virtual gain at `1` is positive: there
the seller's virtual cost is close to `S.lo` and the buyer's virtual value close to `B.hi`. -/
theorem exists_corner_virtualGain_pos (h : S.lo < B.hi) :
    ∃ x y, S.lo < x ∧ y < B.hi ∧
      ∀ θ ∈ (env S B).typeBox, θ 0 < x → y < θ 1 → 0 < virtualGain S B 1 θ := by
  obtain ⟨c, hc₁, hc₂⟩ := exists_between h
  obtain ⟨x, hx, hx'⟩ := S.exists_gt_forall_virtualCost_lt 1 hc₁
  obtain ⟨y, hy, hy'⟩ := B.exists_lt_forall_lt_virtualValue 1 hc₂
  refine ⟨x, y, hx, hy, fun θ hθ h0 h1 => ?_⟩
  rw [mem_typeBox_iff] at hθ
  have h₁ := hx' (θ 0) ⟨hθ.1.1, h0⟩
  have h₂ := hy' (θ 1) ⟨h1, hθ.2.2⟩
  rw [virtualGain]
  linarith

/-- **If some value exceeds some cost, `tradeRule S B 1` has positive virtual surplus.**

Proof sketch. `exists_corner_virtualGain_pos` gives the corner; apply
`integral_pos_of_pos_on_corner` to `f θ = virtualGain S B 1 θ * tradeRule S B 1 θ`
(`integrable_virtualGain_mul`, `virtualGain_mul_tradeRule_nonneg`); where the virtual gain is
positive, `coe_tradeRule` gives `f θ = virtualGain S B 1 θ > 0`. -/
theorem virtualSurplus_tradeRule_one_pos (h : S.lo < B.hi) :
    0 < virtualSurplus S B (tradeRule S B 1) := by
  obtain ⟨x, y, hx, hy, hpos⟩ := exists_corner_virtualGain_pos S B h
  refine integral_pos_of_pos_on_corner S B
    (integrable_virtualGain_mul S B ⟨zero_le_one, le_rfl⟩ (measurable_tradeRule S B 1))
    (fun θ _ => virtualGain_mul_tradeRule_nonneg S B 1 θ) hx hy fun θ hθ h0 h1 => ?_
  have hg := hpos θ hθ h0 h1
  simpa only [coe_tradeRule, hg.le, ↓reduceIte, mul_one] using hg

/-- Strictly between the two reports, the pivot mechanism pays out more than it collects.

Proof sketch. `θ 0 < m < θ 1` gives trade (`coe_tradeRule`, `virtualGain_zero`, `if_pos`); then
`max (θ 0) B.lo < m` (`max_lt`) and `m < min (θ 1) S.hi` (`lt_min`); `linarith` after
`pivotTransfer_zero`, `pivotTransfer_one`. -/
theorem pivotTransfer_add_neg {m : ℝ} (hm : B.lo < m) (hm' : m < S.hi) {θ : Fin 2 → ℝ}
    (h0 : θ 0 < m) (h1 : m < θ 1) : pivotTransfer S B 0 θ + pivotTransfer S B 1 θ < 0 := by
  have hg : 0 ≤ virtualGain S B 0 θ := by rw [virtualGain_zero]; linarith
  simp only [pivotTransfer_zero, pivotTransfer_one, coe_tradeRule, hg, ↓reduceIte, one_mul]
  have : max (θ 0) B.lo < min (θ 1) S.hi := (max_lt h0 hm).trans (lt_min h1 hm')
  linarith

/-- **Under overlap the efficient trade rule has negative virtual surplus.**

Proof sketch. Choose `m` with `max S.lo B.lo < m < min S.hi B.hi` (`exists_between`, the
inequality from `h₁`, `h₂`, `S.lo_lt_hi`, `B.lo_lt_hi` by `max_lt`/`lt_min`).  By
`virtualSurplus_tradeRule_zero_eq` it suffices that the integral of
`f θ = -(pivotTransfer S B 0 θ + pivotTransfer S B 1 θ)` is positive (`integral_neg`):
`integral_pos_of_pos_on_corner` with `x = y = m`, integrability from
`(pivotMechanism S B).integrable_payment`, nonnegativity from
`pivotTransfer_add_nonpos S B h₁.le`, positivity from `pivotTransfer_add_neg`. -/
theorem virtualSurplus_tradeRule_zero_neg (h₁ : B.lo < S.hi) (h₂ : S.lo < B.hi) :
    virtualSurplus S B (tradeRule S B 0) < 0 := by
  obtain ⟨m, hm₁, hm₂⟩ :=
    exists_between (lt_min (max_lt S.lo_lt_hi h₁) (max_lt h₂ B.lo_lt_hi))
  have hpos := integral_pos_of_pos_on_corner S B
    (f := fun θ => -(pivotTransfer S B 0 θ + pivotTransfer S B 1 θ))
    (((pivotMechanism S B).integrable_payment 0).add
      ((pivotMechanism S B).integrable_payment 1)).neg
    (fun θ hθ => neg_nonneg.mpr (pivotTransfer_add_nonpos S B h₁.le hθ))
    ((le_max_left _ _).trans_lt hm₁) (hm₂.trans_le (min_le_right _ _))
    fun θ _ h0 h1 => neg_pos.mpr <| pivotTransfer_add_neg S B
      ((le_max_right _ _).trans_lt hm₁) (hm₂.trans_le (min_le_left _ _)) h0 h1
  rw [integral_neg] at hpos
  rw [virtualSurplus_tradeRule_zero_eq]
  linarith

/-- Under seller regularity and overlap, the multiplier is interior.

Proof sketch. `exists_virtualSurplus_tradeRule_eq_zero S B hS h₁.le` gives `α ∈ Icc 0 1`;
`α ≠ 0` by `virtualSurplus_tradeRule_zero_neg` and `α ≠ 1` by
`virtualSurplus_tradeRule_one_pos` (`lt_of_le_of_ne`). -/
theorem exists_virtualSurplus_tradeRule_eq_zero_of_overlap
    (hS : MonotoneOn (S.virtualCost 1) (Icc S.lo S.hi)) (h₁ : B.lo < S.hi) (h₂ : S.lo < B.hi) :
    ∃ α ∈ Ioo (0 : ℝ) 1, virtualSurplus S B (tradeRule S B α) = 0 := by
  obtain ⟨α, hα, h0⟩ := exists_virtualSurplus_tradeRule_eq_zero S B hS h₁.le
  refine ⟨α, ⟨lt_of_le_of_ne hα.1 ?_, lt_of_le_of_ne hα.2 ?_⟩, h0⟩
  · rintro rfl
    exact (virtualSurplus_tradeRule_zero_neg S B h₁ h₂).ne h0
  · rintro rfl
    exact (virtualSurplus_tradeRule_one_pos S B h₂).ne' h0

/-- **Headline** (Myerson and Satterthwaite 1983, Theorem 2, with overlapping supports).  If the
virtual cost and the virtual value are monotone and the open intervals of costs and values
overlap, there is `α` strictly between `0` and `1` and an incentive compatible, interim
individually rational, ex post budget balanced mechanism that trades if and only if
`c₁(θ 0, α) ≤ c₂(θ 1, α)` and maximizes the expected gains from trade among all such mechanisms.

Proof sketch. As `exists_secondBest`, starting from
`exists_virtualSurplus_tradeRule_eq_zero_of_overlap` and using `Ioo_subset_Icc_self`. -/
theorem exists_secondBest_of_overlap (hS : MonotoneOn (S.virtualCost 1) (Icc S.lo S.hi))
    (hB : MonotoneOn (B.virtualValue 1) (Icc B.lo B.hi)) (h₁ : B.lo < S.hi) (h₂ : S.lo < B.hi) :
    ∃ α ∈ Ioo (0 : ℝ) 1, ∃ M : Mechanism (env S B), M.alloc = tradeRule S B α ∧ M.IsBIC ∧
      M.IsIR ∧ M.IsBudgetBalanced ∧ M.truthfulUtility 0 S.hi = 0 ∧
      M.truthfulUtility 1 B.lo = 0 ∧
      ∀ M' : Mechanism (env S B), M'.IsBIC → M'.IsIR → M'.IsBudgetBalanced →
        gains S B M'.alloc ≤ gains S B M.alloc := by
  obtain ⟨α, hα, h0⟩ := exists_virtualSurplus_tradeRule_eq_zero_of_overlap S B hS h₁ h₂
  obtain ⟨M, hM, hBIC, hIR, hBB, hu0, hu1⟩ :=
    exists_mechanism_alloc_eq_tradeRule S B hS hB (Ioo_subset_Icc_self hα) h0
  refine ⟨α, hα, M, hM, hBIC, hIR, hBB, hu0, hu1, fun M' h₁' h₂' h₃' => ?_⟩
  rw [hM]
  exact gains_le_of_virtualSurplus_eq_zero S B (Ioo_subset_Icc_self hα) h0 h₁' h₂' h₃'

end BilateralTrade

end Auctions
