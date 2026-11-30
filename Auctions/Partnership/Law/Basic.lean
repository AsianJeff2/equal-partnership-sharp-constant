/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.TwoPartner
import Auctions.Probability.ValueLaw

/-!
# Dissolving a two-person partnership: arbitrary value laws

Two partners own shares `r` and `1 - r` of one asset.  Partner `0`'s valuation has the law of
`L₀ : ValueLaw` on `[L₀.lo, L₀.hi]`, partner `1`'s the law of `L₁` on `[L₁.lo, L₁.hi]`,
independently.  A `ValueLaw` is an arbitrary probability law on a compact interval: atoms and
gaps in the support are allowed.  As in `Auctions.Partnership.TwoPartner`, a dissolution
mechanism chooses partner `0`'s final share `x ∈ [0, 1]` and transfers, and a partner of
valuation `t` values the final shares, net of the initial ones, at `(x - r) * t` (partner `0`)
and `(r - x) * t` (partner `1`).

The type set of a partner is the whole interval of the law, as everywhere in the library: the
incentive and participation constraints of a mechanism are required at every valuation of
`[Lᵢ.lo, Lᵢ.hi]`, including valuations outside the support of the law.

`Auctions.Partnership.Law.Density` shows that for two value distributions with densities the
definitions of this file are those of `Auctions.Partnership.TwoPartner`.

## Main definitions

* `LawTwoPartner.env r L₀ L₁`: the environment; `LawTwoPartner.prior L₀ L₁`: its prior.
* `LawTwoPartner.gains r L₀ L₁ x = E[(x - r) * v₀ + ((1 - x) - (1 - r)) * v₁]`.
* `LawTwoPartner.firstBest r L₀ L₁ = E[max v₀ v₁ - (r * v₀ + (1 - r) * v₁)]`.
* `LawTwoPartner.feasibleGains`, `LawTwoPartner.secondBest`: the gains of Bayesian incentive
  compatible, interim individually rational, ex post budget balanced mechanisms, and their
  supremum.

## Main statements

* `LawTwoPartner.feasibleGains_nonempty`, `LawTwoPartner.bddAbove_feasibleGains`: for
  `r ∈ [0, 1]` the set of feasible gains is nonempty and bounded above, so the second best is
  the supremum of a nonempty bounded set of real numbers.
* `LawTwoPartner.secondBest_nonneg`, `LawTwoPartner.secondBest_le_firstBest`:
  `0 ≤ secondBest ≤ firstBest` for `r ∈ [0, 1]`.
* `LawTwoPartner.firstBest_eq`, `LawTwoPartner.firstBest_mix`: the first best is affine in the
  share.
* `LawTwoPartner.integrable_gains_integrand`: the integrand of the gains of a measurable
  reallocation rule is integrable.
-/

open MeasureTheory Function Set

namespace Auctions

namespace LawTwoPartner

variable (r : ℝ) (L₀ L₁ : ValueLaw)

/-- The two laws as a family indexed by the partner. -/
def laws : Fin 2 → ValueLaw :=
  ![L₀, L₁]

@[simp] theorem laws_zero : laws L₀ L₁ 0 = L₀ := rfl

@[simp] theorem laws_one : laws L₀ L₁ 1 = L₁ := rfl

/-- The environment of dissolving a two-person partnership with initial shares `r` and `1 - r`:
partner `0`'s valuation has law `L₀`, partner `1`'s law `L₁`, an alternative is partner `0`'s
final share `x`, and a partner of valuation `t` values it at `(x - r) * t` (partner `0`) and
`(r - x) * t` (partner `1`). -/
noncomputable def env : Environment (Fin 2) unitInterval where
  lo i := (laws L₀ L₁ i).lo
  hi i := (laws L₀ L₁ i).hi
  μ i := (laws L₀ L₁ i).law
  isProbabilityMeasure_μ i := (laws L₀ L₁ i).isProbabilityMeasure_law
  μ_Icc i := (laws L₀ L₁ i).law_Icc
  q i x := TwoPartner.side i * ((x : ℝ) - r)
  c _ _ := 0
  measurable_q _ := measurable_const.mul (measurable_subtype_coe.sub_const _)
  measurable_c _ := measurable_const
  bounded_q i := ⟨1 + |r|, fun x => by
    have h : |(x : ℝ) - r| ≤ 1 + |r| :=
      (abs_sub _ _).trans (by rw [abs_of_nonneg x.2.1]; linarith [x.2.2])
    have hs : |TwoPartner.side i| = 1 := by fin_cases i <;> simp [TwoPartner.side]
    rw [abs_mul, hs, one_mul]
    exact h⟩
  bounded_c _ := ⟨0, fun _ => by simp⟩

@[simp] theorem env_q_zero (x : unitInterval) : (env r L₀ L₁).q 0 x = (x : ℝ) - r := by
  show TwoPartner.side 0 * ((x : ℝ) - r) = (x : ℝ) - r
  rw [show TwoPartner.side 0 = 1 from rfl]
  ring

@[simp] theorem env_q_one (x : unitInterval) : (env r L₀ L₁).q 1 x = r - (x : ℝ) := by
  show TwoPartner.side 1 * ((x : ℝ) - r) = r - (x : ℝ)
  rw [show TwoPartner.side 1 = -1 from rfl]
  ring

@[simp] theorem env_c (i : Fin 2) (x : unitInterval) : (env r L₀ L₁).c i x = 0 := rfl

/-- The prior of the dissolution problem: the two valuations are independent, with laws `L₀`
and `L₁`.  It does not depend on the share. -/
noncomputable def prior : Measure (Fin 2 → ℝ) :=
  Measure.pi fun i => (laws L₀ L₁ i).law

theorem prior_eq : (env r L₀ L₁).prior = prior L₀ L₁ :=
  rfl

instance : IsProbabilityMeasure (prior L₀ L₁) :=
  inferInstanceAs (IsProbabilityMeasure (env 0 L₀ L₁).prior)

/-- The type sets do not depend on the share. -/
theorem typeSet_eq (r' : ℝ) (i : Fin 2) :
    (env r L₀ L₁).typeSet i = (env r' L₀ L₁).typeSet i :=
  rfl

theorem typeBox_eq (r' : ℝ) : (env r L₀ L₁).typeBox = (env r' L₀ L₁).typeBox :=
  rfl

theorem typeSet_zero : (env r L₀ L₁).typeSet 0 = Icc L₀.lo L₀.hi :=
  rfl

theorem typeSet_one : (env r L₀ L₁).typeSet 1 = Icc L₁.lo L₁.hi :=
  rfl

variable {r L₀ L₁} in
/-- A profile is in the type box when each valuation is in the interval of its law. -/
theorem mem_typeBox_iff {θ : Fin 2 → ℝ} :
    θ ∈ (env r L₀ L₁).typeBox ↔ θ 0 ∈ Icc L₀.lo L₀.hi ∧ θ 1 ∈ Icc L₁.lo L₁.hi := by
  rw [Environment.mem_typeBox, Fin.forall_fin_two]
  rfl

/-- The expected gains of the reallocation rule `x` (partner `0`'s final share):
`E[(x - r) * v₀ + ((1 - x) - (1 - r)) * v₁]`. -/
noncomputable def gains (x : (Fin 2 → ℝ) → unitInterval) : ℝ :=
  ∫ θ, (((x θ : ℝ) - r) * θ 0 + ((1 - (x θ : ℝ)) - (1 - r)) * θ 1) ∂(env r L₀ L₁).prior

/-- The first-best gains `E[max v₀ v₁ - (r * v₀ + (1 - r) * v₁)]`: the whole asset goes to the
partner with the higher valuation. -/
noncomputable def firstBest : ℝ :=
  ∫ θ, (max (θ 0) (θ 1) - (r * θ 0 + (1 - r) * θ 1)) ∂(env r L₀ L₁).prior

/-- The expected gains of Bayesian incentive compatible, interim individually rational, ex post
budget balanced dissolution mechanisms. -/
def feasibleGains : Set ℝ :=
  {g | ∃ M : Mechanism (env r L₀ L₁),
    M.IsBIC ∧ M.IsIR ∧ M.IsBudgetBalanced ∧ gains r L₀ L₁ M.alloc = g}

/-- The second-best gains: the supremum of the gains of Bayesian incentive compatible, interim
individually rational, ex post budget balanced dissolution mechanisms.  For `r ∈ [0, 1]` the set
is nonempty and bounded above (`feasibleGains_nonempty`, `bddAbove_feasibleGains`). -/
noncomputable def secondBest : ℝ :=
  sSup (feasibleGains r L₀ L₁)

/-! ### The first best -/

/-- The first-best integrand is integrable.

Proof sketch.  `Environment.integrable_of_abs_le_on_typeBox` for `env r L₀ L₁` (whose prior is
`prior L₀ L₁` by `rfl`): the integrand is measurable (`measurable_pi_apply`, `Measurable.max`,
`Measurable.sub`, `Measurable.add`, `Measurable.const_mul`), and on the type box
(`mem_typeBox_iff`) both coordinates are bounded by
`C := max (|L₀.lo|) (|L₀.hi|) + max (|L₁.lo|) (|L₁.hi|)` (`abs_le_max_abs_abs`), so the
integrand is bounded by `(2 + |r| + |1 - r|) * C` (`abs_sub`, `abs_add_le`, `abs_mul`,
`abs_max_le_max_abs_abs`). -/
theorem integrable_firstBest :
    Integrable (fun θ : Fin 2 → ℝ => max (θ 0) (θ 1) - (r * θ 0 + (1 - r) * θ 1))
      (prior L₀ L₁) := by
  refine (env r L₀ L₁).integrable_of_abs_le_on_typeBox
    (B := (2 + |r| + |1 - r|) * (max |L₀.lo| |L₀.hi| + max |L₁.lo| |L₁.hi|))
    (((measurable_pi_apply 0).max (measurable_pi_apply 1)).sub
      ((measurable_const.mul (measurable_pi_apply 0)).add
        (measurable_const.mul (measurable_pi_apply 1))))
    fun θ hθ => ?_
  obtain ⟨h0, h1⟩ := mem_typeBox_iff.1 hθ
  have a0 : |θ 0| ≤ max |L₀.lo| |L₀.hi| := abs_le_max_abs_abs h0.1 h0.2
  have a1 : |θ 1| ≤ max |L₁.lo| |L₁.hi| := abs_le_max_abs_abs h1.1 h1.2
  have hm : |max (θ 0) (θ 1)| ≤ |θ 0| + |θ 1| :=
    (abs_max_le_max_abs_abs).trans (max_le (le_add_of_nonneg_right (abs_nonneg _))
      (le_add_of_nonneg_left (abs_nonneg _)))
  have hs : |max (θ 0) (θ 1) - (r * θ 0 + (1 - r) * θ 1)| ≤
      |max (θ 0) (θ 1)| + (|r| * |θ 0| + |1 - r| * |θ 1|) := by
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
  have hC0 : 0 ≤ max |L₀.lo| |L₀.hi| := (abs_nonneg _).trans a0
  have hC1 : 0 ≤ max |L₁.lo| |L₁.hi| := (abs_nonneg _).trans a1
  have e1 := mul_le_mul_of_nonneg_left a0 (abs_nonneg r)
  have e2 := mul_le_mul_of_nonneg_left a1 (abs_nonneg (1 - r))
  have e3 : |r| * max |L₀.lo| |L₀.hi| ≤ |r| * (max |L₀.lo| |L₀.hi| + max |L₁.lo| |L₁.hi|) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hC1) (abs_nonneg r)
  have e4 : |1 - r| * max |L₁.lo| |L₁.hi| ≤
      |1 - r| * (max |L₀.lo| |L₀.hi| + max |L₁.lo| |L₁.hi|) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hC0) (abs_nonneg _)
  nlinarith

/-- The integrand of the gains of a measurable reallocation rule is integrable, for every real
share: it is `-(x - r) * (v₁ - v₀)` with `|x - r| ≤ 1 + |r|`, and the valuations are bounded on
the type box. -/
theorem integrable_gains_integrand {x : (Fin 2 → ℝ) → unitInterval} (hx : Measurable x) :
    Integrable
      (fun θ : Fin 2 → ℝ => ((x θ : ℝ) - r) * θ 0 + ((1 - (x θ : ℝ)) - (1 - r)) * θ 1)
      (prior L₀ L₁) := by
  have hc : Measurable fun θ => ((x θ : unitInterval) : ℝ) := measurable_subtype_coe.comp hx
  refine (env r L₀ L₁).integrable_of_abs_le_on_typeBox
    (B := (1 + |r|) * (max |L₁.lo| |L₁.hi| + max |L₀.lo| |L₀.hi|))
    (((hc.sub_const r).mul (measurable_pi_apply 0)).add
      (((measurable_const.sub hc).sub measurable_const).mul (measurable_pi_apply 1)))
    fun θ hθ => ?_
  obtain ⟨h0, h1⟩ := mem_typeBox_iff.1 hθ
  have e : ((x θ : ℝ) - r) * θ 0 + ((1 - (x θ : ℝ)) - (1 - r)) * θ 1 =
      -((x θ : ℝ) - r) * (θ 1 - θ 0) := by ring
  have hxr : |(x θ : ℝ) - r| ≤ 1 + |r| :=
    (abs_sub _ _).trans (by rw [abs_of_nonneg (x θ).2.1]; linarith [(x θ).2.2])
  have hC : |θ 1 - θ 0| ≤ max |L₁.lo| |L₁.hi| + max |L₀.lo| |L₀.hi| :=
    (abs_sub _ _).trans
      (add_le_add (abs_le_max_abs_abs h1.1 h1.2) (abs_le_max_abs_abs h0.1 h0.2))
  rw [e, abs_mul, abs_neg]
  exact mul_le_mul hxr hC (abs_nonneg _) (by positivity)

/-- At the share `1` (partner `0` owns everything) the first best is `E[(v₁ - v₀)⁺]`.

Proof sketch.  Unfold `firstBest`; the two integrands agree pointwise
(`integral_congr_ae` with `Filter.Eventually.of_forall`):
`max a b - (1 * a + (1 - 1) * b) = max (b - a) 0`, by `le_total a b`, `max_eq_left`,
`max_eq_right` and `ring` (or `TwoPartner.firstBest_integrand_eq 1 a b` and `simp`). -/
theorem firstBest_one :
    firstBest 1 L₀ L₁ = ∫ θ, max (θ 1 - θ 0) 0 ∂prior L₀ L₁ := by
  unfold firstBest
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  simp only
  rcases le_total (θ 0) (θ 1) with h | h
  · rw [max_eq_right h, max_eq_left (sub_nonneg.2 h)]; ring
  · rw [max_eq_left h, max_eq_right (sub_nonpos.2 h)]; ring

/-- At the share `0` (partner `1` owns everything) the first best is `E[(v₀ - v₁)⁺]`.

Proof sketch.  As `firstBest_one`:
`max a b - (0 * a + (1 - 0) * b) = max (a - b) 0`. -/
theorem firstBest_zero :
    firstBest 0 L₀ L₁ = ∫ θ, max (θ 0 - θ 1) 0 ∂prior L₀ L₁ := by
  unfold firstBest
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  simp only
  rcases le_total (θ 0) (θ 1) with h | h
  · rw [max_eq_right h, max_eq_right (sub_nonpos.2 h)]; ring
  · rw [max_eq_left h, max_eq_left (sub_nonneg.2 h)]; ring

/-- The first best is affine in the share, for every real `r`:
`firstBest r = r * firstBest 1 + (1 - r) * firstBest 0`.

Proof sketch.  Pointwise
`max a b - (r * a + (1 - r) * b) =
  r * (max a b - (1 * a + (1 - 1) * b)) + (1 - r) * (max a b - (0 * a + (1 - 0) * b))` (`ring`).
Unfold `firstBest`, rewrite the integrand, and split the integral with
`MeasureTheory.integral_add` and `MeasureTheory.integral_const_mul`, using
`integrable_firstBest 1 L₀ L₁` and `integrable_firstBest 0 L₀ L₁` (with `.const_mul`). -/
theorem firstBest_eq :
    firstBest r L₀ L₁ = r * firstBest 1 L₀ L₁ + (1 - r) * firstBest 0 L₀ L₁ := by
  unfold firstBest
  simp only [prior_eq]
  have h1 := (integrable_firstBest 1 L₀ L₁).const_mul r
  have h0 := (integrable_firstBest 0 L₀ L₁).const_mul (1 - r)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add h1 h0]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  simp only
  ring

/-- **Headline.**  For arbitrary value laws the first-best gains of dissolving the partnership
are affine in the share: for all real `a`, `r'`, `r''`,
`firstBest (a * r' + (1 - a) * r'') = a * firstBest r' + (1 - a) * firstBest r''`. -/
theorem firstBest_mix (a r' r'' : ℝ) :
    firstBest (a * r' + (1 - a) * r'') L₀ L₁ =
      a * firstBest r' L₀ L₁ + (1 - a) * firstBest r'' L₀ L₁ := by
  rw [firstBest_eq (a * r' + (1 - a) * r''), firstBest_eq r', firstBest_eq r'']
  ring

variable {r}

/-- For `r ∈ [0, 1]` the first best is nonnegative. -/
theorem firstBest_nonneg (hr : r ∈ Icc (0 : ℝ) 1) : 0 ≤ firstBest r L₀ L₁ := by
  rw [firstBest_eq, firstBest_one, firstBest_zero]
  exact add_nonneg (mul_nonneg hr.1 (integral_nonneg fun _ => le_max_right _ _))
    (mul_nonneg (sub_nonneg.2 hr.2) (integral_nonneg fun _ => le_max_right _ _))

/-- For `r ∈ [0, 1]`, no reallocation rule has larger gains than the first best.  (No
measurability is assumed: the gains of a non-integrable rule are `0`.) -/
theorem gains_le_firstBest (hr : r ∈ Icc (0 : ℝ) 1) (x : (Fin 2 → ℝ) → unitInterval) :
    gains r L₀ L₁ x ≤ firstBest r L₀ L₁ := by
  by_cases hi : Integrable
      (fun θ : Fin 2 → ℝ => ((x θ : ℝ) - r) * θ 0 + ((1 - (x θ : ℝ)) - (1 - r)) * θ 1)
      (env r L₀ L₁).prior
  · refine integral_mono hi (integrable_firstBest r L₀ L₁) fun θ => ?_
    have h0 := mul_le_mul_of_nonneg_left (le_max_left (θ 0) (θ 1)) (x θ).2.1
    have h1 := mul_le_mul_of_nonneg_left (le_max_right (θ 0) (θ 1)) (sub_nonneg.2 (x θ).2.2)
    simp only
    nlinarith
  · rw [gains, integral_undef hi]
    exact firstBest_nonneg L₀ L₁ hr

/-! ### The status quo and the second best -/

/-- For `r ∈ [0, 1]` the mechanism that keeps the initial shares and makes no transfers. -/
noncomputable def noTrade (hr : r ∈ Icc (0 : ℝ) 1) : Mechanism (env r L₀ L₁) where
  alloc _ := ⟨r, hr⟩
  payment _ _ := 0
  measurable_alloc := measurable_const
  measurable_payment _ := measurable_const
  integrable_payment _ := integrable_zero _ _ _
  integrable_payment_update _ _ _ := integrable_zero _ _ _

theorem interimUtility_noTrade (hr : r ∈ Icc (0 : ℝ) 1) (i : Fin 2) (t s : ℝ) :
    (noTrade L₀ L₁ hr).interimUtility i t s = 0 := by
  fin_cases i <;> simp [Mechanism.interimUtility_def, Environment.value_def, noTrade]

/-- For `r ∈ [0, 1]`, keeping the initial shares is feasible and has zero gains. -/
theorem zero_mem_feasibleGains (hr : r ∈ Icc (0 : ℝ) 1) : (0 : ℝ) ∈ feasibleGains r L₀ L₁ := by
  refine ⟨noTrade L₀ L₁ hr, fun i t _ s _ => ?_, fun i t _ => ?_, fun θ _ => ?_, ?_⟩
  · simp [Mechanism.truthfulUtility, interimUtility_noTrade]
  · simp [Mechanism.truthfulUtility, interimUtility_noTrade]
  · simp [noTrade]
  · simp [gains, noTrade]

/-- For `r ∈ [0, 1]` the set of feasible gains is nonempty. -/
theorem feasibleGains_nonempty (hr : r ∈ Icc (0 : ℝ) 1) : (feasibleGains r L₀ L₁).Nonempty :=
  ⟨0, zero_mem_feasibleGains L₀ L₁ hr⟩

/-- For `r ∈ [0, 1]` the set of feasible gains is bounded above, by the first best. -/
theorem bddAbove_feasibleGains (hr : r ∈ Icc (0 : ℝ) 1) : BddAbove (feasibleGains r L₀ L₁) :=
  ⟨firstBest r L₀ L₁, fun _ ⟨M, _, _, _, hg⟩ => hg ▸ gains_le_firstBest L₀ L₁ hr M.alloc⟩

variable {L₀ L₁} in
/-- The gains of a feasible mechanism are at most the second best. -/
theorem gains_le_secondBest (hr : r ∈ Icc (0 : ℝ) 1) {M : Mechanism (env r L₀ L₁)}
    (hBIC : M.IsBIC) (hIR : M.IsIR) (hBB : M.IsBudgetBalanced) :
    gains r L₀ L₁ M.alloc ≤ secondBest r L₀ L₁ :=
  le_csSup (bddAbove_feasibleGains L₀ L₁ hr) ⟨M, hBIC, hIR, hBB, rfl⟩

variable {L₀ L₁} in
/-- A feasible gain is at most the second best. -/
theorem le_secondBest_of_mem (hr : r ∈ Icc (0 : ℝ) 1) {g : ℝ} (hg : g ∈ feasibleGains r L₀ L₁) :
    g ≤ secondBest r L₀ L₁ :=
  le_csSup (bddAbove_feasibleGains L₀ L₁ hr) hg

/-- For `r ∈ [0, 1]` the second best is nonnegative. -/
theorem secondBest_nonneg (hr : r ∈ Icc (0 : ℝ) 1) : 0 ≤ secondBest r L₀ L₁ :=
  le_csSup (bddAbove_feasibleGains L₀ L₁ hr) (zero_mem_feasibleGains L₀ L₁ hr)

/-- **Headline.**  For `r ∈ [0, 1]` and arbitrary value laws, the second-best gains of dissolving
the partnership are at most the first-best gains. -/
theorem secondBest_le_firstBest (hr : r ∈ Icc (0 : ℝ) 1) :
    secondBest r L₀ L₁ ≤ firstBest r L₀ L₁ :=
  csSup_le (feasibleGains_nonempty L₀ L₁ hr) fun _ ⟨M, _, _, _, hg⟩ =>
    hg ▸ gains_le_firstBest L₀ L₁ hr M.alloc

/-- Sanity check: the status quo keeps partner `0`'s share. -/
example (hr : r ∈ Icc (0 : ℝ) 1) (θ : Fin 2 → ℝ) : ((noTrade L₀ L₁ hr).alloc θ : ℝ) = r :=
  rfl

/-- Sanity check: partner `0` values the final share `x` at `(x - r) * t` and partner `1` at
`(r - x) * t`. -/
example (x : unitInterval) (t : ℝ) :
    (env r L₀ L₁).value 0 x t = ((x : ℝ) - r) * t ∧
      (env r L₀ L₁).value 1 x t = (r - (x : ℝ)) * t := by
  simp [Environment.value_def]

end LawTwoPartner

end Auctions
