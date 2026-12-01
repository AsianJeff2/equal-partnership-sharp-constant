/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Sharp.CoarseRule
import Auctions.Partnership.Sharp.MonotoneShift

/-!
# The surplus of a rule for the coarsened laws, as a rule for the laws

Notation of `Auctions.Partnership.Sharp.CoarseRule`: a share `r`, value laws `L₀`, `L₁`, the
coarsened laws `L₀.coarsen N`, `L₁.coarsen N` of width `w = 1 / (N + 1)`, a measurable rule `y`
whose interim slopes are monotone for the coarsened laws, and the rule
`z = coarseRule L₀ L₁ N y` for the laws.

* The envelope of `z` for the laws and the envelope of `y` for the coarsened laws differ by at
  most `w` on the type interval: the interim slope of `z` is the monotone interim slope of `y` at
  the rounded valuation, two interim slopes differ by at most `1`, and
  `abs_integral_comp_sub_integral_le` applies.
* For `r ∈ [0, 1]` the envelope of `y` is `1`-Lipschitz, so on the type interval the envelope of
  `z` at `t` is at most the envelope of `y` at the rounded valuation plus `2 w`, and the expected
  envelope of `z` is at most the expected envelope of `y` for the coarsened law plus `2 w`.
* Hence the least rent of each partner rises by at most `3 w` and, with the bound `w` on the
  gains, the budget surplus with the cheapest transfers falls by at most `7 w`.

## Main statements

* `LawTwoPartner.abs_envelope_coarseRule_sub_le`,
  `LawTwoPartner.envelope_coarseRule_le_envelope_gridFloor_add`,
  `LawTwoPartner.integral_envelope_coarseRule_le`, `LawTwoPartner.minRent_coarseRule_le`,
  `LawTwoPartner.surplus_coarseRule_ge`.
-/

open MeasureTheory Function Set

namespace Auctions

/-- If two functions differ by at most `δ` on a nonempty set on which both are bounded below,
their infima over the set differ by at most `δ`.

Proof sketch.  `abs_le` (after `abs_sub_comm` if convenient).  For
`sInf (g '' T) - δ ≤ sInf (f '' T)` use `le_csInf (hT.image f)`: every `f t` with `t ∈ T` is at
least `g t - δ` (`abs_le.1 (h t ht)`) and `sInf (g '' T) ≤ g t` (`csInf_le hg
(mem_image_of_mem g ht)`).  The other inequality is symmetric. -/
theorem abs_sInf_image_sub_sInf_image_le {f g : ℝ → ℝ} {T : Set ℝ} {δ : ℝ} (hT : T.Nonempty)
    (hf : BddBelow (f '' T)) (hg : BddBelow (g '' T)) (h : ∀ t ∈ T, |f t - g t| ≤ δ) :
    |sInf (f '' T) - sInf (g '' T)| ≤ δ := by
  rw [abs_le]
  constructor
  · have : sInf (g '' T) - δ ≤ sInf (f '' T) := by
      refine le_csInf (hT.image f) ?_
      rintro _ ⟨t, ht, rfl⟩
      have h1 := (abs_le.1 (h t ht)).1
      have h2 := csInf_le hg (mem_image_of_mem g ht)
      linarith
    linarith
  · have : sInf (f '' T) - δ ≤ sInf (g '' T) := by
      refine le_csInf (hT.image g) ?_
      rintro _ ⟨t, ht, rfl⟩
      have h1 := (abs_le.1 (h t ht)).2
      have h2 := csInf_le hf (mem_image_of_mem f ht)
      linarith
    linarith

namespace LawTwoPartner

variable (r : ℝ) (L₀ L₁ : ValueLaw) (N : ℕ) (y : (Fin 2 → ℝ) → unitInterval)

/-! ### Bounds on interim slopes and envelopes -/

variable {y} in
/-- Two interim slopes of a measurable rule differ by at most `1`, for every share.

Proof sketch.  Unfold `Environment.interimSlope` and `interim`.  Both integrands are integrable
(`Environment.integrable_q_comp_update hy i i _`), so `integral_sub` writes the difference as the
integral of `q i (y (update θ i t)) - q i (y (update θ i s))`.  By `env_q_zero` and `env_q_one`
(after `fin_cases i`) this is `± ((y _ : ℝ) - (y _ : ℝ))`, at most `1` because both values lie in
`[0, 1]` (`(y _).2`).  Conclude with `integral_mono` against the constant `1`, `integral_const`
and `probReal_univ`. -/
theorem interimSlope_sub_interimSlope_le_one (hy : Measurable y) (i : Fin 2) (s t : ℝ) :
    (env r L₀ L₁).interimSlope y i t - (env r L₀ L₁).interimSlope y i s ≤ 1 := by
  have h1 := (env r L₀ L₁).integrable_q_comp_update hy i i t
  have h2 := (env r L₀ L₁).integrable_q_comp_update hy i i s
  have hq : ∀ x x' : unitInterval, (env r L₀ L₁).q i x - (env r L₀ L₁).q i x' ≤ 1 := by
    intro x x'
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, env_q_zero, env_q_one] <;>
      linarith [x.2.1, x.2.2, x'.2.1, x'.2.2]
  have hb : ∀ θ : Fin 2 → ℝ, (env r L₀ L₁).q i (y (update θ i t)) -
      (env r L₀ L₁).q i (y (update θ i s)) ≤ 1 := fun θ => hq _ _
  change ∫ θ, (env r L₀ L₁).q i (y (update θ i t)) ∂(env r L₀ L₁).prior -
    ∫ θ, (env r L₀ L₁).q i (y (update θ i s)) ∂(env r L₀ L₁).prior ≤ 1
  rw [← integral_sub h1 h2]
  calc ∫ θ, ((env r L₀ L₁).q i (y (update θ i t)) - (env r L₀ L₁).q i (y (update θ i s)))
        ∂(env r L₀ L₁).prior
      ≤ ∫ _θ, (1 : ℝ) ∂(env r L₀ L₁).prior :=
        integral_mono (h1.sub h2) (integrable_const _) hb
    _ = 1 := by simp

variable {r} in
/-- For `r ∈ [0, 1]` every interim slope has absolute value at most `1`.  No measurability is
needed.

Proof sketch.  As `Environment.exists_abs_interimSlope_le`: unfold `Environment.interimSlope`
and `interim` and apply `norm_integral_le_of_norm_le_const` with the constant `1`
(`probReal_univ`, `Real.norm_eq_abs`).  The integrand is `q i (y _)`, equal to `(y _ : ℝ) - r` or
`r - (y _ : ℝ)` (`env_q_zero`, `env_q_one` after `fin_cases i`), of absolute value at most `1`
by `(y _).2` and `hr` (`abs_le`). -/
theorem abs_interimSlope_le_one (hr : r ∈ Icc (0 : ℝ) 1) (i : Fin 2) (t : ℝ) :
    |(env r L₀ L₁).interimSlope y i t| ≤ 1 := by
  have hq : ∀ x : unitInterval, |(env r L₀ L₁).q i x| ≤ 1 := by
    intro x
    rw [abs_le]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, env_q_zero, env_q_one] <;>
      constructor <;> linarith [x.2.1, x.2.2, hr.1, hr.2]
  unfold Environment.interimSlope interim
  have h := norm_integral_le_of_norm_le_const (μ := Measure.pi (env r L₀ L₁).μ)
    (f := fun θ => (env r L₀ L₁).q i (y (update θ i t))) (C := 1)
    (Filter.Eventually.of_forall fun θ => by rw [Real.norm_eq_abs]; exact hq _)
  simpa [Real.norm_eq_abs] using h

variable {r y} in
/-- For `r ∈ [0, 1]` the envelope of a measurable rule is `1`-Lipschitz.

Proof sketch.  With `hint := (env r L₀ L₁).intervalIntegrable_interimSlope hy i`, the difference
of the two envelopes is `∫ u in s..t, interimSlope y i u`
(`intervalIntegral.integral_interval_sub_left (hint _ _) (hint _ _)` after `unfold envelope`).
Then `intervalIntegral.norm_integral_le_of_norm_le_const` with the constant `1` from
`abs_interimSlope_le_one` (`Real.norm_eq_abs`, `one_mul`). -/
theorem abs_envelope_sub_le (hr : r ∈ Icc (0 : ℝ) 1) (hy : Measurable y) (i : Fin 2) (s t : ℝ) :
    |envelope r L₀ L₁ y i t - envelope r L₀ L₁ y i s| ≤ |t - s| := by
  have hint := (env r L₀ L₁).intervalIntegrable_interimSlope hy i
  unfold envelope
  rw [intervalIntegral.integral_interval_sub_left (hint _ _) (hint _ _)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (C := 1)
    (f := (env r L₀ L₁).interimSlope y i) (fun u _ => by
      rw [Real.norm_eq_abs]; exact abs_interimSlope_le_one L₀ L₁ y hr i u)
  simpa [Real.norm_eq_abs] using h

/-! ### The envelope and the least rent of the rule for the laws -/

variable {y} in
/-- On the type interval, the envelope of `y ∘ coarseMap` for the laws and the envelope of `y`
for the coarsened laws differ by at most the width of a cell.

Proof sketch.  Let `a := (laws L₀ L₁ i).lo`, `b := (laws L₀ L₁ i).hi`,
`Q := (env r (L₀.coarsen N) (L₁.coarsen N)).interimSlope y i` and `m := gridFloor a N`.  The
lowest types of the two environments are both `a` (`rfl` after `fin_cases i`).  After
`unfold envelope` and `interimSlope_coarseRule` (under the integral: `simp_rw` or
`intervalIntegral.integral_congr`) the claim is
`|(∫ u in a..t, Q (m u)) - ∫ u in a..t, Q u| ≤ 1 / (N + 1)`.  Apply
`abs_integral_comp_sub_integral_le` with `δ := 1 / (N + 1)`: `Q` is monotone on `Icc a b` by
`hm i`; the hypotheses on `m` are `le_gridFloor`, `gridFloor_le` and `(sub_lt_gridFloor _ _ _).le`;
`u ↦ Q (m u)` is the interim slope of `coarseRule L₀ L₁ N y` (`interimSlope_coarseRule`,
`funext`), interval integrable by `Environment.intervalIntegrable_interimSlope
(measurable_coarseRule L₀ L₁ N hy) i a b`.  This gives the bound `δ * (Q b - Q a)`, and
`Q b - Q a ≤ 1` by `interimSlope_sub_interimSlope_le_one` (`mul_le_of_le_one_right`). -/
theorem abs_envelope_coarseRule_sub_le (hy : Measurable y)
    (hm : IsInterimMonotone r (L₀.coarsen N) (L₁.coarsen N) y) (i : Fin 2) {t : ℝ}
    (ht : t ∈ (env r L₀ L₁).typeSet i) :
    |envelope r L₀ L₁ (coarseRule L₀ L₁ N y) i t -
        envelope r (L₀.coarsen N) (L₁.coarsen N) y i t| ≤ 1 / ((N : ℝ) + 1) := by
  set a := (laws L₀ L₁ i).lo with ha
  set b := (laws L₀ L₁ i).hi with hb
  have hlo : (env r (L₀.coarsen N) (L₁.coarsen N)).lo i = a := by
    show (laws (L₀.coarsen N) (L₁.coarsen N) i).lo = _
    rw [laws_coarsen]; rfl
  have hhi : (env r (L₀.coarsen N) (L₁.coarsen N)).hi i = b := by
    show (laws (L₀.coarsen N) (L₁.coarsen N) i).hi = _
    rw [laws_coarsen]; rfl
  have hts : (env r (L₀.coarsen N) (L₁.coarsen N)).typeSet i = Icc a b := by
    unfold Environment.typeSet; rw [hlo, hhi]
  have ht' : t ∈ Icc a b := ht
  set Q := (env r (L₀.coarsen N) (L₁.coarsen N)).interimSlope y i with hQdef
  have hQ : MonotoneOn Q (Icc a b) := hts ▸ hm i
  have hz : (env r L₀ L₁).interimSlope (coarseRule L₀ L₁ N y) i =
      fun u => Q (gridFloor a N u) := funext (interimSlope_coarseRule r L₀ L₁ N hy i)
  have hQm : IntervalIntegrable (fun u => Q (gridFloor a N u)) volume a b :=
    hz ▸ (env r L₀ L₁).intervalIntegrable_interimSlope (measurable_coarseRule L₀ L₁ N hy) i a b
  have hδ : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
  have key := abs_integral_comp_sub_integral_le hδ hQ
    (fun u hu => ⟨le_gridFloor hu.1 N, gridFloor_le a N u, (sub_lt_gridFloor a N u).le⟩) hQm ht'
  have hQab : Q b - Q a ≤ 1 :=
    interimSlope_sub_interimSlope_le_one r (L₀.coarsen N) (L₁.coarsen N) hy i a b
  have e1 : envelope r L₀ L₁ (coarseRule L₀ L₁ N y) i t = ∫ u in a..t, Q (gridFloor a N u) := by
    unfold envelope; rw [hz]; rfl
  have e2 : envelope r (L₀.coarsen N) (L₁.coarsen N) y i t = ∫ u in a..t, Q u := by
    unfold envelope; rw [hlo]
  rw [e1, e2]
  exact key.trans (mul_le_of_le_one_right hδ hQab)

variable {r y} in
/-- For `r ∈ [0, 1]` and a valuation `t` of the type interval, the envelope of `y ∘ coarseMap`
for the laws at `t` is at most the envelope of `y` for the coarsened laws at the rounded
valuation plus twice the width of a cell: one width from `abs_envelope_coarseRule_sub_le`, and
one because the envelope of `y` is `1`-Lipschitz (`abs_envelope_sub_le`) and rounding moves `t`
by at most the width (`abs_sub_gridFloor_le`). -/
theorem envelope_coarseRule_le_envelope_gridFloor_add (hr : r ∈ Icc (0 : ℝ) 1)
    (hy : Measurable y) (hm : IsInterimMonotone r (L₀.coarsen N) (L₁.coarsen N) y) (i : Fin 2)
    {t : ℝ} (ht : t ∈ (env r L₀ L₁).typeSet i) :
    envelope r L₀ L₁ (coarseRule L₀ L₁ N y) i t ≤
      envelope r (L₀.coarsen N) (L₁.coarsen N) y i (gridFloor (laws L₀ L₁ i).lo N t) +
        2 / ((N : ℝ) + 1) := by
  have h1 := (abs_le.1 (abs_envelope_coarseRule_sub_le r L₀ L₁ N hy hm i ht)).2
  have h2 := (abs_le.1 (abs_envelope_sub_le (L₀.coarsen N) (L₁.coarsen N) hr hy i
    (gridFloor (laws L₀ L₁ i).lo N t) t)).2
  have h3 := abs_sub_gridFloor_le (laws L₀ L₁ i).lo N t
  have e : (2 : ℝ) / ((N : ℝ) + 1) = 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) := by ring
  linarith

variable {r y} in
/-- For `r ∈ [0, 1]` the expected envelope of `y ∘ coarseMap` for the law of partner `i` is at
most the expected envelope of `y` for the coarsened law plus twice the width of a cell.

The expectation for the coarsened law is the expectation, for the law, of the envelope at the
rounded valuation (`ValueLaw.integral_coarsen`); almost every valuation lies in the type
interval, where `envelope_coarseRule_le_envelope_gridFloor_add` compares the two integrands. -/
theorem integral_envelope_coarseRule_le (hr : r ∈ Icc (0 : ℝ) 1) (hy : Measurable y)
    (hm : IsInterimMonotone r (L₀.coarsen N) (L₁.coarsen N) y) (i : Fin 2) :
    ∫ t, envelope r L₀ L₁ (coarseRule L₀ L₁ N y) i t ∂(laws L₀ L₁ i).law ≤
      ∫ t, envelope r (L₀.coarsen N) (L₁.coarsen N) y i t
          ∂(laws (L₀.coarsen N) (L₁.coarsen N) i).law + 2 / ((N : ℝ) + 1) := by
  have hE : Measurable (envelope r (L₀.coarsen N) (L₁.coarsen N) y i) :=
    (continuous_envelope r (L₀.coarsen N) (L₁.coarsen N) hy i).measurable
  have hE' := integrable_envelope r (L₀.coarsen N) (L₁.coarsen N) hy i
  rw [laws_coarsen] at hE' ⊢
  rw [ValueLaw.integral_coarsen _ N hE]
  have hint := (ValueLaw.integrable_coarsen_iff _ N hE).1 hE'
  calc ∫ t, envelope r L₀ L₁ (coarseRule L₀ L₁ N y) i t ∂(laws L₀ L₁ i).law
      ≤ ∫ t, (envelope r (L₀.coarsen N) (L₁.coarsen N) y i (gridFloor (laws L₀ L₁ i).lo N t) +
          2 / ((N : ℝ) + 1)) ∂(laws L₀ L₁ i).law :=
        integral_mono_ae (integrable_envelope r L₀ L₁ (measurable_coarseRule L₀ L₁ N hy) i)
          (hint.add (integrable_const _))
          (((env r L₀ L₁).ae_mem_typeSet i).mono fun t ht =>
            envelope_coarseRule_le_envelope_gridFloor_add L₀ L₁ N hr hy hm i ht)
    _ = _ := by
        rw [integral_add hint (integrable_const _), integral_const, probReal_univ, one_smul]

variable {r y} in
/-- For `r ∈ [0, 1]` the least rent of partner `i` under `y ∘ coarseMap` for the laws is at most
the least rent under `y` for the coarsened laws plus three times the width of a cell.

Proof sketch.  `unfold minRent`.  The expected envelopes are compared by
`integral_envelope_coarseRule_le`.  The two type intervals are the same set (`rfl` after
`fin_cases i`), it is nonempty (`Environment.typeSet_nonempty`), both images are bounded below
(`bddBelow_envelope_image`), and the envelopes differ by at most `1 / (N + 1)` on it
(`abs_envelope_coarseRule_sub_le`), so `abs_sInf_image_sub_sInf_image_le` bounds the difference
of the two infima by `1 / (N + 1)` (`abs_le`).  Add: `2 / (N + 1) + 1 / (N + 1) = 3 / (N + 1)`
(`ring`), `linarith`. -/
theorem minRent_coarseRule_le (hr : r ∈ Icc (0 : ℝ) 1) (hy : Measurable y)
    (hm : IsInterimMonotone r (L₀.coarsen N) (L₁.coarsen N) y) (i : Fin 2) :
    minRent r L₀ L₁ (coarseRule L₀ L₁ N y) i ≤
      minRent r (L₀.coarsen N) (L₁.coarsen N) y i + 3 / ((N : ℝ) + 1) := by
  have hts : (env r (L₀.coarsen N) (L₁.coarsen N)).typeSet i = (env r L₀ L₁).typeSet i := by
    unfold Environment.typeSet
    show Icc (laws (L₀.coarsen N) (L₁.coarsen N) i).lo (laws (L₀.coarsen N) (L₁.coarsen N) i).hi =
      Icc (laws L₀ L₁ i).lo (laws L₀ L₁ i).hi
    rw [laws_coarsen]; rfl
  have hI := integral_envelope_coarseRule_le L₀ L₁ N hr hy hm i
  have hS := abs_le.1 (abs_sInf_image_sub_sInf_image_le ((env r L₀ L₁).typeSet_nonempty i)
    (bddBelow_envelope_image r L₀ L₁ (coarseRule L₀ L₁ N y) i)
    (hts ▸ bddBelow_envelope_image r (L₀.coarsen N) (L₁.coarsen N) y i)
    (fun t ht => abs_envelope_coarseRule_sub_le r L₀ L₁ N hy hm i ht))
  have e : (3 : ℝ) / ((N : ℝ) + 1) = 2 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) := by ring
  unfold minRent
  rw [hts]
  linarith [hS.1]

variable {r y} in
/-- For `r ∈ [0, 1]`, a measurable rule `y` whose interim slopes are monotone for the coarsened
laws, and the width `w = 1 / (N + 1)`: the budget surplus with the cheapest transfers of
`y ∘ coarseMap` for the laws is at least the surplus of `y` for the coarsened laws minus
`7 w`. -/
theorem surplus_coarseRule_ge (hr : r ∈ Icc (0 : ℝ) 1) (hy : Measurable y)
    (hm : IsInterimMonotone r (L₀.coarsen N) (L₁.coarsen N) y) :
    surplus r (L₀.coarsen N) (L₁.coarsen N) y - 7 / ((N : ℝ) + 1) ≤
      surplus r L₀ L₁ (coarseRule L₀ L₁ N y) := by
  have hg := abs_le.1 (abs_gains_coarseRule_sub_le L₀ L₁ N hr hy)
  have h0 := minRent_coarseRule_le L₀ L₁ N hr hy hm 0
  have h1 := minRent_coarseRule_le L₀ L₁ N hr hy hm 1
  have e : (7 : ℝ) / ((N : ℝ) + 1) =
      1 / ((N : ℝ) + 1) + 3 / ((N : ℝ) + 1) + 3 / ((N : ℝ) + 1) := by ring
  unfold surplus
  linarith [hg.1]

/-! ### Sanity checks -/

/-- Sanity check: the grid map based at `a` satisfies the hypotheses of the shift bound
`abs_integral_comp_sub_integral_le` on `[a, b]` with `δ` the width of a cell. -/
example (a b : ℝ) (u : ℝ) (hu : u ∈ Icc a b) :
    a ≤ gridFloor a N u ∧ gridFloor a N u ≤ u ∧ u - 1 / ((N : ℝ) + 1) ≤ gridFloor a N u :=
  ⟨le_gridFloor hu.1 N, gridFloor_le a N u, (sub_lt_gridFloor a N u).le⟩

/-- Sanity check: the envelopes of the two rules agree at the lowest type, where both
vanish. -/
example (i : Fin 2) :
    envelope r L₀ L₁ (coarseRule L₀ L₁ N y) i ((env r L₀ L₁).lo i) =
      envelope r (L₀.coarsen N) (L₁.coarsen N) y i
        ((env r (L₀.coarsen N) (L₁.coarsen N)).lo i) := by
  rw [envelope_lo, envelope_lo]

end LawTwoPartner

end Auctions
