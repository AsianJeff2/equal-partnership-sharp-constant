/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Law.GapPrice
import Auctions.Partnership.Law.Relabel
import Auctions.Partnership.Law.Surplus

/-!
# A rule with positive budget surplus, and rules that are almost feasible

Fix a share `r ∈ (0, 1)` and two value laws.

* If the first best is positive, some measurable rule with monotone interim slopes has a
  positive budget surplus with the cheapest transfers (`exists_slater`).  The first best is
  `r * E[(v₁ - v₀)⁺] + (1 - r) * E[(v₀ - v₁)⁺]`, so one of the two expectations is positive.  In
  the first case the mechanism of two posted prices with a gap of
  `Auctions.Partnership.Law.GapPrice` is incentive compatible and individually rational with
  expected payments of positive sum; the second case is the first with the partners exchanged.
  The expected payments of such a mechanism sum to at most the surplus of its rule.
* Mixing a rule whose surplus is at least `-δ` with a fixed rule of positive surplus `σ`, with
  weights `σ / (δ + σ)` and `δ / (δ + σ)`, gives a rule of nonnegative surplus, because the
  surplus is concave.  Hence the gains of a measurable rule with monotone interim slopes and
  surplus at least `-δ` exceed the second best by at most a constant times `δ`
  (`exists_const_sub_le_secondBest`).

## Main statements

* `LawTwoPartner.exists_mechanism_of_firstBest_pos`, `LawTwoPartner.exists_slater`.
* `LawTwoPartner.gains_sub_le_secondBest_of_slater`.
* `LawTwoPartner.exists_const_sub_le_secondBest`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace LawTwoPartner

open TwoPartner (σ swapProfile)

variable (r : ℝ) (L₀ L₁ : ValueLaw) (y y' z : (Fin 2 → ℝ) → unitInterval)

/-! ### A rule with positive surplus -/

variable {r L₀ L₁} in
/-- Exchanging the partners does not change the sum of the expected payments.

Proof sketch.  For each `j`, `(relabel N).expectedPayment j = N.expectedPayment (σ j)`: unfold
`Mechanism.expectedPayment`; the payment of `relabel N` is
`fun θ => N.payment (σ j) (swapProfile θ)` by `rfl`, the prior of `env (1 - r) L₁ L₀` is
`prior L₁ L₀` and that of `env r L₀ L₁` is `prior L₀ L₁` (`rfl`), and
`integral_swapProfile L₁ L₀ (N.payment (σ j))` exchanges them.  Then `Fin.sum_univ_two` on both
sides, `σ 0 = 1`, `σ 1 = 0` (`rfl` or `simp [σ]`) and `add_comm`. -/
theorem sum_expectedPayment_relabel (N : Mechanism (env r L₀ L₁)) :
    ∑ j, (relabel N).expectedPayment j = ∑ i, N.expectedPayment i := by
  have h : ∀ j, (relabel N).expectedPayment j = N.expectedPayment (σ j) := fun j =>
    integral_swapProfile L₁ L₀ (N.payment (σ j))
  simp only [Fin.sum_univ_two, h]
  exact add_comm _ _

/-- For `r ∈ (0, 1)`, a positive first best is positive in one of the two directions:
`E[(v₁ - v₀)⁺] > 0` for the laws `(L₀, L₁)`, or the same for the laws `(L₁, L₀)`.

Proof sketch.  `firstBest_eq r L₀ L₁` writes the first best as
`r * firstBest 1 L₀ L₁ + (1 - r) * firstBest 0 L₀ L₁`; both terms are nonnegative
(`firstBest_nonneg` at the shares `1` and `0`), so if `firstBest 1 L₀ L₁ ≤ 0` and
`firstBest 0 L₀ L₁ ≤ 0` both vanish and the first best is `0` (`by_contra`, `nlinarith` or
`le_antisymm`).  Finally `firstBest 1 L₁ L₀ = firstBest 0 L₀ L₁` by
`firstBest_relabel (r := 0)` and `sub_zero`. -/
theorem firstBest_one_pos_or_of_firstBest_pos (hr : r ∈ Ioo (0 : ℝ) 1)
    (hF : 0 < firstBest r L₀ L₁) : 0 < firstBest 1 L₀ L₁ ∨ 0 < firstBest 1 L₁ L₀ := by
  have h1 : 0 ≤ firstBest 1 L₀ L₁ := firstBest_nonneg L₀ L₁ ⟨zero_le_one, le_rfl⟩
  have h0 : 0 ≤ firstBest 0 L₀ L₁ := firstBest_nonneg L₀ L₁ ⟨le_rfl, zero_le_one⟩
  have hrel : firstBest 1 L₁ L₀ = firstBest 0 L₀ L₁ := by
    have h := firstBest_relabel (r := 0) (L₀ := L₀) (L₁ := L₁)
    rwa [sub_zero] at h
  rw [hrel]
  by_contra hc
  simp only [not_or, not_lt] at hc
  have e1 : firstBest 1 L₀ L₁ = 0 := le_antisymm hc.1 h1
  have e0 : firstBest 0 L₀ L₁ = 0 := le_antisymm hc.2 h0
  rw [firstBest_eq, e1, e0] at hF
  simp at hF

/-- For `r ∈ (0, 1)` and a positive first best, some Bayesian incentive compatible, interim
individually rational mechanism has expected payments of positive sum. -/
theorem exists_mechanism_of_firstBest_pos (hr : r ∈ Ioo (0 : ℝ) 1)
    (hF : 0 < firstBest r L₀ L₁) :
    ∃ M : Mechanism (env r L₀ L₁), M.IsBIC ∧ M.IsIR ∧ 0 < ∑ i, M.expectedPayment i := by
  rcases firstBest_one_pos_or_of_firstBest_pos r L₀ L₁ hr hF with h | h
  · exact exists_mechanism_of_firstBest_one_pos L₀ L₁ ⟨hr.1, hr.2.le⟩ h
  · obtain ⟨N, hBIC, hIR, hpos⟩ :=
      exists_mechanism_of_firstBest_one_pos (r := 1 - r) L₁ L₀
        ⟨sub_pos.2 hr.2, by linarith [hr.1]⟩ h
    have key : ∃ M : Mechanism (env (1 - (1 - r)) L₀ L₁),
        M.IsBIC ∧ M.IsIR ∧ 0 < ∑ i, M.expectedPayment i :=
      ⟨relabel N, isBIC_relabel N hBIC, isIR_relabel N hIR, by
        rw [sum_expectedPayment_relabel]; exact hpos⟩
    rwa [sub_sub_cancel] at key

/-- For `r ∈ (0, 1)` and a positive first best, some measurable rule with monotone interim
slopes has a positive budget surplus with the cheapest transfers. -/
theorem exists_slater (hr : r ∈ Ioo (0 : ℝ) 1) (hF : 0 < firstBest r L₀ L₁) :
    ∃ y, Measurable y ∧ IsInterimMonotone r L₀ L₁ y ∧ 0 < surplus r L₀ L₁ y := by
  obtain ⟨M, hBIC, hIR, hpos⟩ := exists_mechanism_of_firstBest_pos r L₀ L₁ hr hF
  exact ⟨M.alloc, M.measurable_alloc, fun i => hBIC.monotoneOn_interimSlope i,
    hpos.trans_le (sum_expectedPayment_le_surplus M hBIC hIR)⟩

/-! ### Mixing with a rule of positive surplus -/

variable {r L₀ L₁ y}

/-- For a rule `y` of surplus at least `-δ` and a rule `ys` of positive surplus `σ`, the mixture
of the gains of the two rules with the weights `σ / (δ + σ)` and `δ / (δ + σ)` is at most the
second best (the rule mixed with the same weights has nonnegative surplus, so its gains are
feasible).

Proof sketch.  Let `σ := surplus r L₀ L₁ ys` and `θ := σ / (δ + σ)`; then `θ ∈ [0, 1]`
(`div_nonneg`, `div_le_one`) and `1 - θ = δ / (δ + σ)` (`field_simp`).  Let
`z := mixRule y ys hθ`, with `coe_mixRule`.  It is measurable (`measurable_mixRule`) with
monotone interim slopes (`isInterimMonotone_of_mix`), and by `surplus_mix_ge`
`surplus z ≥ θ * surplus y + (1 - θ) * σ ≥ θ * (-δ) + (1 - θ) * σ = 0`
(`mul_le_mul_of_nonneg_left hS`, `field_simp`, `ring`).  So
`gains_mem_feasibleGains_of_surplus_nonneg` and `le_secondBest_of_mem hr` give
`gains z ≤ secondBest`, and `gains_of_mix` rewrites `gains z`. -/
theorem mix_gains_le_secondBest (hr : r ∈ Icc (0 : ℝ) 1) {ys : (Fin 2 → ℝ) → unitInterval}
    (hys : Measurable ys) (hms : IsInterimMonotone r L₀ L₁ ys) (hσ : 0 < surplus r L₀ L₁ ys)
    (hy : Measurable y) (hm : IsInterimMonotone r L₀ L₁ y) {δ : ℝ} (hδ : 0 ≤ δ)
    (hS : -δ ≤ surplus r L₀ L₁ y) :
    surplus r L₀ L₁ ys / (δ + surplus r L₀ L₁ ys) * gains r L₀ L₁ y +
      δ / (δ + surplus r L₀ L₁ ys) * gains r L₀ L₁ ys ≤ secondBest r L₀ L₁ := by
  set σs := surplus r L₀ L₁ ys with hσs
  have hpos : 0 < δ + σs := by linarith
  have hθ : σs / (δ + σs) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hσ.le hpos.le, (div_le_one hpos).2 (by linarith)⟩
  have h1θ : 1 - σs / (δ + σs) = δ / (δ + σs) := by
    field_simp
    ring
  have hmix := coe_mixRule y ys hθ
  have hz := measurable_mixRule hy hys hθ
  have hmz := isInterimMonotone_of_mix r L₀ L₁ hy hys hθ hmix hm hms
  have hge := surplus_mix_ge r L₀ L₁ y ys (mixRule y ys hθ) hy hys hθ hmix
  have hS0 : 0 ≤ surplus r L₀ L₁ (mixRule y ys hθ) := by
    refine le_trans ?_ hge
    rw [h1θ]
    have hA : σs / (δ + σs) * (-δ) ≤ σs / (δ + σs) * surplus r L₀ L₁ y :=
      mul_le_mul_of_nonneg_left hS hθ.1
    have hB : σs / (δ + σs) * (-δ) + δ / (δ + σs) * σs = 0 := by
      field_simp
      ring
    linarith
  have hmem := gains_mem_feasibleGains_of_surplus_nonneg r L₀ L₁ (mixRule y ys hθ) hz hmz hS0
  have hle := le_secondBest_of_mem hr hmem
  rw [gains_of_mix r L₀ L₁ hy hys hmix, h1θ] at hle
  exact hle

/-- The gains of a measurable rule with monotone interim slopes and surplus at least `-δ`
exceed the second best by at most `(firstBest - gains ys) / surplus ys * δ`, for every rule `ys`
of positive surplus.

Proof sketch.  Write `σ := surplus r L₀ L₁ ys`, `g := gains r L₀ L₁ y`,
`gs := gains r L₀ L₁ ys`, `F := firstBest r L₀ L₁`.  By `mix_gains_le_secondBest`,
`σ / (δ + σ) * g + δ / (δ + σ) * gs ≤ secondBest`, and
`g = σ / (δ + σ) * g + δ / (δ + σ) * gs + δ / (δ + σ) * (g - gs)` (`field_simp`, `ring`).  Now
`g ≤ F` and `gs ≤ F` (`gains_le_firstBest L₀ L₁ hr`).  The difference `g - gs` may be negative,
so the last term is bounded in two steps: `δ / (δ + σ) * (g - gs) ≤ δ / (δ + σ) * (F - gs)`
because `g ≤ F` and `0 ≤ δ / (δ + σ)` (`mul_le_mul_of_nonneg_left`), and
`δ / (δ + σ) * (F - gs) ≤ δ / σ * (F - gs)` because `0 ≤ F - gs` and `δ / (δ + σ) ≤ δ / σ`
(`mul_le_mul_of_nonneg_right`, `div_le_div_of_nonneg_left`).  Finally
`δ / σ * (F - gs) = (F - gs) / σ * δ` (`ring`) and `linarith`. -/
theorem gains_sub_le_secondBest_of_slater (hr : r ∈ Icc (0 : ℝ) 1)
    {ys : (Fin 2 → ℝ) → unitInterval} (hys : Measurable ys)
    (hms : IsInterimMonotone r L₀ L₁ ys) (hσ : 0 < surplus r L₀ L₁ ys) (hy : Measurable y)
    (hm : IsInterimMonotone r L₀ L₁ y) {δ : ℝ} (hδ : 0 ≤ δ) (hS : -δ ≤ surplus r L₀ L₁ y) :
    gains r L₀ L₁ y - (firstBest r L₀ L₁ - gains r L₀ L₁ ys) / surplus r L₀ L₁ ys * δ ≤
      secondBest r L₀ L₁ := by
  have hmix := mix_gains_le_secondBest hr hys hms hσ hy hm hδ hS
  have hg := gains_le_firstBest L₀ L₁ hr y
  have hgs := gains_le_firstBest L₀ L₁ hr ys
  have hδσ : 0 < δ + surplus r L₀ L₁ ys := add_pos_of_nonneg_of_pos hδ hσ
  have hid : gains r L₀ L₁ y =
      surplus r L₀ L₁ ys / (δ + surplus r L₀ L₁ ys) * gains r L₀ L₁ y +
        δ / (δ + surplus r L₀ L₁ ys) * gains r L₀ L₁ ys +
        δ / (δ + surplus r L₀ L₁ ys) * (gains r L₀ L₁ y - gains r L₀ L₁ ys) := by
    field_simp
    ring
  have h1 : δ / (δ + surplus r L₀ L₁ ys) * (gains r L₀ L₁ y - gains r L₀ L₁ ys) ≤
      δ / (δ + surplus r L₀ L₁ ys) * (firstBest r L₀ L₁ - gains r L₀ L₁ ys) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hg _) (div_nonneg hδ hδσ.le)
  have h2 : δ / (δ + surplus r L₀ L₁ ys) * (firstBest r L₀ L₁ - gains r L₀ L₁ ys) ≤
      δ / surplus r L₀ L₁ ys * (firstBest r L₀ L₁ - gains r L₀ L₁ ys) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hδ hσ (le_add_of_nonneg_left hδ))
      (sub_nonneg.2 hgs)
  have h3 : δ / surplus r L₀ L₁ ys * (firstBest r L₀ L₁ - gains r L₀ L₁ ys) =
      (firstBest r L₀ L₁ - gains r L₀ L₁ ys) / surplus r L₀ L₁ ys * δ := by
    ring
  linarith

variable (r L₀ L₁)

/-- **Headline.**  For `r ∈ (0, 1)` and arbitrary value laws there is a constant `C ≥ 0` such
that every measurable reallocation rule with monotone interim slopes whose budget surplus with
the cheapest transfers is at least `-δ`, `δ ≥ 0`, has gains at most the second best plus
`C * δ`. -/
theorem exists_const_sub_le_secondBest (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, Measurable y → IsInterimMonotone r L₀ L₁ y → ∀ δ : ℝ, 0 ≤ δ →
      -δ ≤ surplus r L₀ L₁ y → gains r L₀ L₁ y - C * δ ≤ secondBest r L₀ L₁ := by
  have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le⟩
  rcases (firstBest_nonneg L₀ L₁ hr').eq_or_lt with h0 | hF
  · refine ⟨0, le_rfl, fun y _ _ δ _ _ => ?_⟩
    have h1 := gains_le_firstBest L₀ L₁ hr' y
    have h2 := secondBest_nonneg L₀ L₁ hr'
    rw [zero_mul, sub_zero]
    linarith
  · obtain ⟨ys, hys, hms, hσ⟩ := exists_slater r L₀ L₁ hr hF
    exact ⟨(firstBest r L₀ L₁ - gains r L₀ L₁ ys) / surplus r L₀ L₁ ys,
      div_nonneg (sub_nonneg.2 (gains_le_firstBest L₀ L₁ hr' ys)) hσ.le,
      fun y hy hm δ hδ hS => gains_sub_le_secondBest_of_slater hr' hys hms hσ hy hm hδ hS⟩

/-- Sanity check: with `δ = 0` the headline says that the gains of a measurable rule with
monotone interim slopes and nonnegative surplus are at most the second best. -/
example (hr : r ∈ Ioo (0 : ℝ) 1) (hy : Measurable y) (hm : IsInterimMonotone r L₀ L₁ y)
    (hS : 0 ≤ surplus r L₀ L₁ y) : gains r L₀ L₁ y ≤ secondBest r L₀ L₁ := by
  obtain ⟨C, -, hC⟩ := exists_const_sub_le_secondBest r L₀ L₁ hr
  have h := hC y hy hm 0 le_rfl (by rwa [neg_zero])
  rwa [mul_zero, sub_zero] at h

end LawTwoPartner

end Auctions
