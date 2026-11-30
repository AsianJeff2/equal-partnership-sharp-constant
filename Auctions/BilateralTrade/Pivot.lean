/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.BilateralTrade.Identity
import Auctions.BilateralTrade.TradeRule

/-!
# The pivot mechanism and the virtual surplus of the efficient trade rule

The *pivot mechanism* trades exactly when the reported cost is at most the reported value
(`tradeRule S B 0`); when it trades, the buyer pays `max (θ 0) B.lo`, the lowest value that
would still have traded, and the seller receives `min (θ 1) S.hi`, the highest cost that would
still have traded.  Truthful reporting is a dominant strategy, the highest-cost seller and the
lowest-value buyer get exactly zero, and when `B.lo ≤ S.hi` the mechanism never collects more
than it pays out.

By the virtual surplus identity, the virtual surplus of the efficient trade rule is therefore
the expected budget surplus of the pivot mechanism, which is nonpositive when `B.lo ≤ S.hi`
(`virtualSurplus_tradeRule_zero_nonpos`).  This replaces the computation
`-∫ (1 - F₂) F₁` in Myerson and Satterthwaite's Theorem 1 and is the impossibility of ex post
efficient trade in disguise.
-/

open MeasureTheory Function Set

namespace Auctions

namespace BilateralTrade

variable (S B : ValueDistribution)

/-- The payments of the pivot mechanism: under trade the seller pays `-(min (θ 1) S.hi)` and the
buyer pays `max (θ 0) B.lo`. -/
noncomputable def pivotTransfer (i : Fin 2) (θ : Fin 2 → ℝ) : ℝ :=
  (tradeRule S B 0 θ : ℝ) * ![-(min (θ 1) S.hi), max (θ 0) B.lo] i

@[simp]
theorem pivotTransfer_zero (θ : Fin 2 → ℝ) :
    pivotTransfer S B 0 θ = (tradeRule S B 0 θ : ℝ) * -(min (θ 1) S.hi) :=
  rfl

@[simp]
theorem pivotTransfer_one (θ : Fin 2 → ℝ) :
    pivotTransfer S B 1 θ = (tradeRule S B 0 θ : ℝ) * max (θ 0) B.lo :=
  rfl

/-- The pivot payments are measurable.

Proof sketch. `Fin.forall_fin_two`-style case split (`fin_cases i`), then
`(measurable_coe_comp (measurable_tradeRule S B 0)).mul` with
`((measurable_pi_apply 1).min measurable_const).neg`, respectively
`(measurable_pi_apply 0).max measurable_const`. -/
theorem measurable_pivotTransfer (i : Fin 2) : Measurable (pivotTransfer S B i) := by
  have ht : Measurable fun θ => (tradeRule S B 0 θ : ℝ) :=
    measurable_subtype_coe.comp (measurable_tradeRule S B 0)
  have h0 : Measurable fun θ : Fin 2 → ℝ => (tradeRule S B 0 θ : ℝ) * -(min (θ 1) S.hi) :=
    ht.mul ((measurable_pi_apply 1).min measurable_const).neg
  have h1 : Measurable fun θ : Fin 2 → ℝ => (tradeRule S B 0 θ : ℝ) * max (θ 0) B.lo :=
    ht.mul ((measurable_pi_apply 0).max measurable_const)
  fin_cases i
  exacts [h0, h1]

/-- The pivot payments are bounded on the type box.

Proof sketch. `fin_cases i`.  On the box (`mem_typeBox_iff`), `|min (θ 1) S.hi| ≤ |B.lo| + |S.hi|`
and `|max (θ 0) B.lo| ≤ |S.hi| + |S.lo| + |B.lo|` (for instance through `abs_le` and
`min_le_right`, `le_min`, `le_max_right`, `max_le`); the trade rule has absolute value at most
`1` (`abs_of_nonneg`, `(tradeRule S B 0 θ).2`), `abs_mul`, `mul_le_of_le_one_left`. -/
theorem exists_abs_pivotTransfer_le (i : Fin 2) :
    ∃ C, ∀ θ ∈ (env S B).typeBox, |pivotTransfer S B i θ| ≤ C := by
  refine ⟨|S.hi| + |B.lo|, fun θ hθ => ?_⟩
  obtain ⟨⟨-, h0h⟩, ⟨h1l, -⟩⟩ := (mem_typeBox_iff (S := S) (B := B)).mp hθ
  have ht : |(tradeRule S B 0 θ : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (tradeRule S B 0 θ).2.1]
    exact (tradeRule S B 0 θ).2.2
  have hmin : |min (θ 1) S.hi| ≤ |S.hi| + |B.lo| := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · refine le_min ?_ ?_ <;> linarith [neg_abs_le B.lo, neg_abs_le S.hi, abs_nonneg B.lo,
        abs_nonneg S.hi]
    · linarith [min_le_right (θ 1) S.hi, le_abs_self S.hi, abs_nonneg B.lo]
  have hmax : |max (θ 0) B.lo| ≤ |S.hi| + |B.lo| := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [le_max_right (θ 0) B.lo, neg_abs_le B.lo, abs_nonneg S.hi]
    · refine max_le ?_ ?_ <;> linarith [le_abs_self B.lo, le_abs_self S.hi, abs_nonneg B.lo,
        abs_nonneg S.hi]
  have h0 : |(tradeRule S B 0 θ : ℝ) * -(min (θ 1) S.hi)| ≤ |S.hi| + |B.lo| := by
    rw [abs_mul, abs_neg]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans hmin
  have h1 : |(tradeRule S B 0 θ : ℝ) * max (θ 0) B.lo| ≤ |S.hi| + |B.lo| := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans hmax
  fin_cases i
  exacts [h0, h1]

/-- The pivot mechanism: efficient trade, the buyer pays `max (θ 0) B.lo`, the seller receives
`min (θ 1) S.hi`. -/
noncomputable def pivotMechanism : Mechanism (env S B) :=
  Mechanism.ofBounded (tradeRule S B 0) (pivotTransfer S B) (measurable_tradeRule S B 0)
    (measurable_pivotTransfer S B) (exists_abs_pivotTransfer_le S B)

@[simp]
theorem alloc_pivotMechanism : (pivotMechanism S B).alloc = tradeRule S B 0 :=
  rfl

@[simp]
theorem payment_pivotMechanism : (pivotMechanism S B).payment = pivotTransfer S B :=
  rfl

/-- The seller's ex post utility in the pivot mechanism.

Proof sketch. Unfold `Mechanism.utility`; `alloc_pivotMechanism`, `payment_pivotMechanism`,
`value_zero`, `pivotTransfer_zero`; `coe_tradeRule` with `virtualGain_zero` and `sub_nonneg`;
`split_ifs <;> simp` (`ring` in the trade case). -/
theorem utility_pivotMechanism_zero (t : ℝ) (θ : Fin 2 → ℝ) :
    (pivotMechanism S B).utility 0 t θ = if θ 0 ≤ θ 1 then min (θ 1) S.hi - t else 0 := by
  simp only [Mechanism.utility, alloc_pivotMechanism, payment_pivotMechanism, value_zero,
    pivotTransfer_zero, coe_tradeRule, virtualGain_zero, sub_nonneg]
  split_ifs <;> ring

/-- The buyer's ex post utility in the pivot mechanism.

Proof sketch. As `utility_pivotMechanism_zero`, with `value_one` and `pivotTransfer_one`. -/
theorem utility_pivotMechanism_one (t : ℝ) (θ : Fin 2 → ℝ) :
    (pivotMechanism S B).utility 1 t θ = if θ 0 ≤ θ 1 then t - max (θ 0) B.lo else 0 := by
  simp only [Mechanism.utility, alloc_pivotMechanism, payment_pivotMechanism, value_one,
    pivotTransfer_one, coe_tradeRule, virtualGain_zero, sub_nonneg]
  split_ifs <;> ring

/-- In the pivot mechanism no report gives the seller more than the true cost does, whatever
the buyer's value.

Proof sketch. `utility_pivotMechanism_zero` on both sides, `update_self` and `update_of_ne` for
the coordinates of `update θ 0 s`; case split on `θ 0 ≤ θ 1` and `s ≤ θ 1` (`split_ifs`).
Under truthful trade the utility `min (θ 1) S.hi - θ 0` is nonnegative (`le_min`, `θ 0 ≤ S.hi`
from the box by `mem_typeBox_iff`); without truthful trade
`min (θ 1) S.hi - θ 0 ≤ θ 1 - θ 0 < 0` (`min_le_left`). -/
theorem utility_pivotMechanism_zero_update_le {θ : Fin 2 → ℝ} (hθ : θ ∈ (env S B).typeBox)
    (s : ℝ) :
    (pivotMechanism S B).utility 0 (θ 0) (update θ 0 s) ≤
      (pivotMechanism S B).utility 0 (θ 0) θ := by
  obtain ⟨⟨-, h0h⟩, -⟩ := (mem_typeBox_iff (S := S) (B := B)).mp hθ
  rw [utility_pivotMechanism_zero, utility_pivotMechanism_zero, update_self,
    update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  have := min_le_left (θ 1) S.hi
  split_ifs with h₁ h₂ h₂
  · exact le_rfl
  · linarith
  · linarith [le_min h₂ h0h]
  · exact le_rfl

/-- In the pivot mechanism no report gives the buyer more than the true value does, whatever
the seller's cost.

Proof sketch. As `utility_pivotMechanism_zero_update_le`, with `utility_pivotMechanism_one`:
under truthful trade `θ 1 - max (θ 0) B.lo` is nonnegative (`max_le`, `B.lo ≤ θ 1` from the
box); without it `θ 1 - max (θ 0) B.lo ≤ θ 1 - θ 0 < 0` (`le_max_left`). -/
theorem utility_pivotMechanism_one_update_le {θ : Fin 2 → ℝ} (hθ : θ ∈ (env S B).typeBox)
    (s : ℝ) :
    (pivotMechanism S B).utility 1 (θ 1) (update θ 1 s) ≤
      (pivotMechanism S B).utility 1 (θ 1) θ := by
  obtain ⟨-, ⟨h1l, -⟩⟩ := (mem_typeBox_iff (S := S) (B := B)).mp hθ
  rw [utility_pivotMechanism_one, utility_pivotMechanism_one, update_self,
    update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  have := le_max_left (θ 0) B.lo
  split_ifs with h₁ h₂ h₂
  · exact le_rfl
  · linarith
  · linarith [max_le h₂ h1l]
  · exact le_rfl

/-- **Truthful reporting is a dominant strategy in the pivot mechanism.** -/
theorem isDSIC_pivotMechanism : (pivotMechanism S B).IsDSIC := by
  rw [Mechanism.IsDSIC, Fin.forall_fin_two]
  exact ⟨fun θ hθ s _ => utility_pivotMechanism_zero_update_le S B hθ s,
    fun θ hθ s _ => utility_pivotMechanism_one_update_le S B hθ s⟩

/-- In the pivot mechanism the highest-cost seller gets zero.

Proof sketch. Unfold `Mechanism.truthfulUtility`, `Mechanism.interimUtility` and `interim`; by
`utility_pivotMechanism_zero` and `update_self` the integrand at `θ` is
`if S.hi ≤ _ then min _ S.hi - S.hi else 0`, which is `0` (`min_eq_right`, `sub_self`);
`integral_zero` (after `simp`/`integral_congr`). -/
theorem truthfulUtility_pivotMechanism_zero_hi :
    (pivotMechanism S B).truthfulUtility 0 S.hi = 0 := by
  have h (θ : Fin 2 → ℝ) : (pivotMechanism S B).utility 0 S.hi (update θ 0 S.hi) = 0 := by
    rw [utility_pivotMechanism_zero, update_self, update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    split_ifs with h
    · rw [min_eq_right h, sub_self]
    · rfl
  simp only [Mechanism.truthfulUtility, Mechanism.interimUtility, interim, h, integral_zero]

/-- In the pivot mechanism the lowest-value buyer gets zero.

Proof sketch. As `truthfulUtility_pivotMechanism_zero_hi`, with `utility_pivotMechanism_one`
and `max_eq_right`. -/
theorem truthfulUtility_pivotMechanism_one_lo :
    (pivotMechanism S B).truthfulUtility 1 B.lo = 0 := by
  have h (θ : Fin 2 → ℝ) : (pivotMechanism S B).utility 1 B.lo (update θ 1 B.lo) = 0 := by
    rw [utility_pivotMechanism_one, update_self, update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    split_ifs with h
    · rw [max_eq_right h, sub_self]
    · rfl
  simp only [Mechanism.truthfulUtility, Mechanism.interimUtility, interim, h, integral_zero]

/-- When `B.lo ≤ S.hi`, the pivot mechanism never collects more than it pays out.

Proof sketch. `pivotTransfer_zero`, `pivotTransfer_one`, `coe_tradeRule`, `virtualGain_zero`,
`sub_nonneg`; `split_ifs`.  In the trade case the claim is `max (θ 0) B.lo ≤ min (θ 1) S.hi`,
which is `max_le (le_min _ _) (le_min _ h)` from `θ 0 ≤ θ 1` and the box. -/
theorem pivotTransfer_add_nonpos (h : B.lo ≤ S.hi) {θ : Fin 2 → ℝ}
    (hθ : θ ∈ (env S B).typeBox) : pivotTransfer S B 0 θ + pivotTransfer S B 1 θ ≤ 0 := by
  obtain ⟨⟨-, h0h⟩, ⟨h1l, -⟩⟩ := (mem_typeBox_iff (S := S) (B := B)).mp hθ
  simp only [pivotTransfer_zero, pivotTransfer_one, coe_tradeRule, virtualGain_zero, sub_nonneg]
  split_ifs with h'
  · linarith [max_le (le_min h' h0h) (le_min h1l h)]
  · simp

/-- **The virtual surplus of the efficient trade rule is the expected budget surplus of the
pivot mechanism.**

Proof sketch. `virtualSurplus_eq S B (isDSIC_pivotMechanism S B).isBIC` with
`truthfulUtility_pivotMechanism_zero_hi`, `truthfulUtility_pivotMechanism_one_lo` and
`alloc_pivotMechanism` gives `expectedPayment 0 + expectedPayment 1`; unfold
`Mechanism.expectedPayment` and combine with `integral_add`
(`(pivotMechanism S B).integrable_payment`). -/
theorem virtualSurplus_tradeRule_zero_eq :
    virtualSurplus S B (tradeRule S B 0) =
      ∫ θ, (pivotTransfer S B 0 θ + pivotTransfer S B 1 θ) ∂(env S B).prior := by
  have h := virtualSurplus_eq S B (isDSIC_pivotMechanism S B).isBIC
  rw [truthfulUtility_pivotMechanism_zero_hi, truthfulUtility_pivotMechanism_one_lo,
    alloc_pivotMechanism] at h
  rw [← h, zero_add, zero_add, Mechanism.expectedPayment, Mechanism.expectedPayment,
    ← integral_add ((pivotMechanism S B).integrable_payment 0)
      ((pivotMechanism S B).integrable_payment 1)]
  rfl

/-- **When `B.lo ≤ S.hi`, the efficient trade rule has nonpositive virtual surplus.**

Proof sketch. `virtualSurplus_tradeRule_zero_eq`, then `integral_nonpos_of_ae` with
`(env S B).ae_mem_typeBox` and `pivotTransfer_add_nonpos`. -/
theorem virtualSurplus_tradeRule_zero_nonpos (h : B.lo ≤ S.hi) :
    virtualSurplus S B (tradeRule S B 0) ≤ 0 := by
  rw [virtualSurplus_tradeRule_zero_eq]
  exact integral_nonpos_of_ae
    ((env S B).ae_mem_typeBox.mono fun θ hθ => pivotTransfer_add_nonpos S B h hθ)

end BilateralTrade

end Auctions
