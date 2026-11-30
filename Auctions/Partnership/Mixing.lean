/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.TwoPartner

/-!
# Mixing dissolution mechanisms; the second best is concave in the share

Fix the two value distributions `D₀`, `D₁`.  Let `M'` be a dissolution mechanism for the shares
`r'`, `1 - r'` (`TwoPartner.env r' D₀ D₁`) and `M''` one for the shares `r''`, `1 - r''`, and
let `a ∈ [0, 1]`.  The *mixture* `TwoPartner.mix` has final share `a * x' + (1 - a) * x''` and
payments `a * t' + (1 - a) * t''`, and is a mechanism for the shares `r = a * r' + (1 - a) * r''`
and `1 - r`.  A partner's value `(x - r) * t` (partner `0`) or `(r - x) * t` (partner `1`) is
linear in the pair `(x, r)`, so every ex post utility of the mixture is the same convex
combination of the utilities in `M'` and `M''`, and so is every interim utility.  Incentive
compatibility, interim individual rationality and budget balance carry over, and the gains are
`a * gains(M') + (1 - a) * gains(M'')`.

Taking suprema, the second best is a concave function of `r` on `[0, 1]`; the first best is
affine in `r` by `TwoPartner.firstBest_eq`.

## Main definitions

* `TwoPartner.mix`: the mixture of two dissolution mechanisms.

## Main statements

* `TwoPartner.mix_mem_feasibleGains`: the mixture of feasible gains at the shares `r'` and `r''`
  is feasible at the mixed share.
* `TwoPartner.concaveOn_secondBest`: `r ↦ secondBest r D₀ D₁` is concave on `[0, 1]`.
* `TwoPartner.firstBest_mix`: `r ↦ firstBest r D₀ D₁` is affine.
* `TwoPartner.secondBest_interp`: the three-point form of concavity used for interpolation.
-/

open MeasureTheory Function Set

namespace Auctions

namespace TwoPartner

variable {a r r' r'' : ℝ} {D₀ D₁ : ValueDistribution}

theorem mix_mem_Icc (ha : a ∈ Icc (0 : ℝ) 1) (x y : unitInterval) :
    a * (x : ℝ) + (1 - a) * (y : ℝ) ∈ Icc (0 : ℝ) 1 := by
  have h1 := sub_nonneg.2 ha.2
  constructor
  · have := mul_nonneg ha.1 x.2.1
    have := mul_nonneg h1 y.2.1
    linarith
  · have := mul_le_mul_of_nonneg_left x.2.2 ha.1
    have := mul_le_mul_of_nonneg_left y.2.2 h1
    linarith

section Mix

variable (ha : a ∈ Icc (0 : ℝ) 1) (M' : Mechanism (env r' D₀ D₁))
  (M'' : Mechanism (env r'' D₀ D₁))

/-- The mixture of a dissolution mechanism `M'` for the shares `r'`, `1 - r'` and a dissolution
mechanism `M''` for the shares `r''`, `1 - r''`, with weights `a` and `1 - a`: partner `0`'s final
share is `a * x' θ + (1 - a) * x'' θ` and partner `i` pays
`a * M'.payment i θ + (1 - a) * M''.payment i θ`.  It is a mechanism for the shares
`a * r' + (1 - a) * r''` and its complement. -/
noncomputable def mix : Mechanism (env (a * r' + (1 - a) * r'') D₀ D₁) where
  alloc θ := ⟨a * (M'.alloc θ : ℝ) + (1 - a) * (M''.alloc θ : ℝ), mix_mem_Icc ha _ _⟩
  payment i θ := a * M'.payment i θ + (1 - a) * M''.payment i θ
  measurable_alloc := by
    have h1 : Measurable fun θ => ((M'.alloc θ : unitInterval) : ℝ) :=
      measurable_subtype_coe.comp M'.measurable_alloc
    have h2 : Measurable fun θ => ((M''.alloc θ : unitInterval) : ℝ) :=
      measurable_subtype_coe.comp M''.measurable_alloc
    exact ((measurable_const.mul h1).add (measurable_const.mul h2)).subtype_mk
  measurable_payment i :=
    (measurable_const.mul (M'.measurable_payment i)).add
      (measurable_const.mul (M''.measurable_payment i))
  integrable_payment i :=
    ((M'.integrable_payment i).const_mul a).add ((M''.integrable_payment i).const_mul (1 - a))
  integrable_payment_update i s hs :=
    ((M'.integrable_payment_update i s hs).const_mul a).add
      ((M''.integrable_payment_update i s hs).const_mul (1 - a))

theorem coe_mix_alloc (θ : Fin 2 → ℝ) :
    ((mix ha M' M'').alloc θ : ℝ) = a * (M'.alloc θ : ℝ) + (1 - a) * (M''.alloc θ : ℝ) :=
  rfl

theorem mix_payment (i : Fin 2) (θ : Fin 2 → ℝ) :
    (mix ha M' M'').payment i θ = a * M'.payment i θ + (1 - a) * M''.payment i θ :=
  rfl

/-- Each partner's ex post utility in the mixture is `a` times the utility in `M'` plus `1 - a`
times the utility in `M''`.

Proof sketch.  `fin_cases i`; unfold `Mechanism.utility`, `Environment.value_def`, `mix`
(`env_q_zero`, `env_q_one`, `env_c`, `coe_mix_alloc`, `mix_payment`); both sides are polynomial
identities closed by `ring`, as in `utility_twoLot` of `Auctions.Partnership.TwoLot`. -/
theorem utility_mix (i : Fin 2) (t : ℝ) (θ : Fin 2 → ℝ) :
    (mix ha M' M'').utility i t θ = a * M'.utility i t θ + (1 - a) * M''.utility i t θ := by
  fin_cases i <;> simp [Mechanism.utility, Environment.value_def, mix] <;> ring

/-- Interim utilities in the mixture are the same convex combination of the interim utilities in
`M'` and `M''`, at every report `s` of the type interval.  (The type intervals of the three
environments are the same set, `(BilateralTrade.env D₀ D₁).typeSet i`.)

Proof sketch.  The three priors are the same measure by `rfl` (`prior_eq`).  Unfold
`Mechanism.interimUtility`, `interim_def`, rewrite the integrand with `utility_mix`, then
`MeasureTheory.integral_add`, `MeasureTheory.integral_const_mul` twice; integrability of the two
summands is `Mechanism.integrable_utility_update` for `M'` and `M''` (with `hs`) and
`Integrable.const_mul`.  Follow `interimUtility_twoLot`. -/
theorem interimUtility_mix (i : Fin 2) (t : ℝ) {s : ℝ}
    (hs : s ∈ (BilateralTrade.env D₀ D₁).typeSet i) :
    (mix ha M' M'').interimUtility i t s =
      a * M'.interimUtility i t s + (1 - a) * M''.interimUtility i t s := by
  have h1 : Integrable (fun θ => a * M'.utility i t (update θ i s))
      (BilateralTrade.env D₀ D₁).prior :=
    (M'.integrable_utility_update i t hs).const_mul a
  have h2 : Integrable (fun θ => (1 - a) * M''.utility i t (update θ i s))
      (BilateralTrade.env D₀ D₁).prior :=
    (M''.integrable_utility_update i t hs).const_mul (1 - a)
  have key : (mix ha M' M'').interimUtility i t s =
      ∫ θ, (a * M'.utility i t (update θ i s) + (1 - a) * M''.utility i t (update θ i s))
        ∂(BilateralTrade.env D₀ D₁).prior := by
    simp only [Mechanism.interimUtility, interim_def, utility_mix]
    rfl
  rw [key, integral_add h1 h2, integral_const_mul, integral_const_mul]
  rfl

/-- A mixture of Bayesian incentive compatible mechanisms is Bayesian incentive compatible.

Proof sketch.  `intro i t ht s hs`; `Mechanism.truthfulUtility` is `interimUtility i t t`;
rewrite both sides with `interimUtility_mix` (the membership hypotheses `ht`, `hs` are
definitionally memberships in `(BilateralTrade.env D₀ D₁).typeSet i`); then
`mul_le_mul_of_nonneg_left (hM' i t ht s hs) ha.1`, the same for `M''` with
`sub_nonneg.2 ha.2`, and `add_le_add`. -/
theorem isBIC_mix (hM' : M'.IsBIC) (hM'' : M''.IsBIC) : (mix ha M' M'').IsBIC := by
  intro i t ht s hs
  rw [Mechanism.truthfulUtility, interimUtility_mix ha M' M'' i t hs,
    interimUtility_mix ha M' M'' i t ht]
  exact add_le_add (mul_le_mul_of_nonneg_left (hM' i t ht s hs) ha.1)
    (mul_le_mul_of_nonneg_left (hM'' i t ht s hs) (sub_nonneg.2 ha.2))

/-- A mixture of interim individually rational mechanisms is interim individually rational.

Proof sketch.  `intro i t ht`; rewrite `truthfulUtility` with `interimUtility_mix`; `add_nonneg`
of `mul_nonneg ha.1 (hM' i t ht)` and `mul_nonneg (sub_nonneg.2 ha.2) (hM'' i t ht)`. -/
theorem isIR_mix (hM' : M'.IsIR) (hM'' : M''.IsIR) : (mix ha M' M'').IsIR := by
  intro i t ht
  rw [Mechanism.truthfulUtility, interimUtility_mix ha M' M'' i t ht]
  exact add_nonneg (mul_nonneg ha.1 (hM' i t ht)) (mul_nonneg (sub_nonneg.2 ha.2) (hM'' i t ht))

/-- A mixture of ex post budget balanced mechanisms is ex post budget balanced.

Proof sketch.  `intro θ hθ`; the type boxes are the same set (`typeBox_eq`), so `hM' θ hθ` and
`hM'' θ hθ` apply; `simp only [Fin.sum_univ_two, mix_payment]` and
`linear_combination a * h' + (1 - a) * h''`. -/
theorem isBudgetBalanced_mix (hM' : M'.IsBudgetBalanced) (hM'' : M''.IsBudgetBalanced) :
    (mix ha M' M'').IsBudgetBalanced := by
  intro θ hθ
  have h' := hM' θ hθ
  have h'' := hM'' θ hθ
  simp only [Fin.sum_univ_two] at h' h'' ⊢
  rw [mix_payment, mix_payment]
  linear_combination a * h' + (1 - a) * h''

/-- The gains of the mixture, at the mixed share, are `a` times the gains of `M'` at `r'` plus
`1 - a` times the gains of `M''` at `r''`.

Proof sketch.  With `x = a * x' + (1 - a) * x''` and `r = a * r' + (1 - a) * r''` the integrand
`(x - r) * θ 0 + ((1 - x) - (1 - r)) * θ 1` is `a` times the integrand for `(x', r')` plus
`1 - a` times the one for `(x'', r'')` (`coe_mix_alloc`, `ring`).  Both are integrable for the
common prior: they are measurable (`M'.measurable_alloc`, `measurable_pi_apply`) and bounded on
the type box (`Environment.integrable_of_abs_le_on_typeBox`; `|x - r'| ≤ 1 + |r'|` and
`BilateralTrade.mem_typeBox_iff` bound `θ 0`, `θ 1`).  Then `integral_add`,
`integral_const_mul`.  Compare `gains_twoLot`. -/
theorem gains_mix :
    gains (a * r' + (1 - a) * r'') D₀ D₁ (mix ha M' M'').alloc =
      a * gains r' D₀ D₁ M'.alloc + (1 - a) * gains r'' D₀ D₁ M''.alloc := by
  obtain ⟨C, hC⟩ := BilateralTrade.exists_abs_sub_le D₀ D₁
  have hint : ∀ (q : ℝ) (x : (Fin 2 → ℝ) → unitInterval), Measurable x →
      Integrable
        (fun θ : Fin 2 → ℝ => ((x θ : ℝ) - q) * θ 0 + ((1 - (x θ : ℝ)) - (1 - q)) * θ 1)
        (BilateralTrade.env D₀ D₁).prior := by
    intro q x hx
    have hc : Measurable fun θ => ((x θ : unitInterval) : ℝ) := measurable_subtype_coe.comp hx
    refine (BilateralTrade.env D₀ D₁).integrable_of_abs_le_on_typeBox (B := (1 + |q|) * C)
      (((hc.sub_const q).mul (measurable_pi_apply 0)).add
        (((measurable_const.sub hc).sub measurable_const).mul (measurable_pi_apply 1)))
      fun θ hθ => ?_
    have e : ((x θ : ℝ) - q) * θ 0 + ((1 - (x θ : ℝ)) - (1 - q)) * θ 1 =
        -((x θ : ℝ) - q) * (θ 1 - θ 0) := by ring
    have hxq : |(x θ : ℝ) - q| ≤ 1 + |q| :=
      (abs_sub _ _).trans (by rw [abs_of_nonneg (x θ).2.1]; linarith [(x θ).2.2])
    rw [e, abs_mul, abs_neg]
    exact mul_le_mul hxq (hC θ hθ) (abs_nonneg _) (by positivity)
  have h1 : Integrable (fun θ : Fin 2 → ℝ => a * (((M'.alloc θ : ℝ) - r') * θ 0 +
      ((1 - (M'.alloc θ : ℝ)) - (1 - r')) * θ 1)) (BilateralTrade.env D₀ D₁).prior :=
    (hint r' _ M'.measurable_alloc).const_mul a
  have h2 : Integrable (fun θ : Fin 2 → ℝ => (1 - a) * (((M''.alloc θ : ℝ) - r'') * θ 0 +
      ((1 - (M''.alloc θ : ℝ)) - (1 - r'')) * θ 1)) (BilateralTrade.env D₀ D₁).prior :=
    (hint r'' _ M''.measurable_alloc).const_mul (1 - a)
  have key : gains (a * r' + (1 - a) * r'') D₀ D₁ (mix ha M' M'').alloc =
      ∫ θ, (a * (((M'.alloc θ : ℝ) - r') * θ 0 + ((1 - (M'.alloc θ : ℝ)) - (1 - r')) * θ 1) +
        (1 - a) * (((M''.alloc θ : ℝ) - r'') * θ 0 +
          ((1 - (M''.alloc θ : ℝ)) - (1 - r'')) * θ 1))
        ∂(BilateralTrade.env D₀ D₁).prior := by
    unfold gains
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    simp only [coe_mix_alloc]
    ring
  rw [key, integral_add h1 h2, integral_const_mul, integral_const_mul]
  rfl

end Mix

/-- **The mixing lemma.**  For `a ∈ [0, 1]`, the convex combination of a feasible gain at the
shares `r'`, `1 - r'` and a feasible gain at the shares `r''`, `1 - r''` is a feasible gain at the
shares `a * r' + (1 - a) * r''` and its complement. -/
theorem mix_mem_feasibleGains (ha : a ∈ Icc (0 : ℝ) 1) {g' g'' : ℝ}
    (hg' : g' ∈ feasibleGains r' D₀ D₁) (hg'' : g'' ∈ feasibleGains r'' D₀ D₁) :
    a * g' + (1 - a) * g'' ∈ feasibleGains (a * r' + (1 - a) * r'') D₀ D₁ := by
  obtain ⟨M', hBIC', hIR', hBB', rfl⟩ := hg'
  obtain ⟨M'', hBIC'', hIR'', hBB'', rfl⟩ := hg''
  exact ⟨mix ha M' M'', isBIC_mix ha M' M'' hBIC' hBIC'', isIR_mix ha M' M'' hIR' hIR'',
    isBudgetBalanced_mix ha M' M'' hBB' hBB'', gains_mix ha M' M''⟩

variable (D₀ D₁)

/-- The first best is affine in the share. -/
theorem firstBest_mix (a r' r'' : ℝ) :
    firstBest (a * r' + (1 - a) * r'') D₀ D₁ =
      a * firstBest r' D₀ D₁ + (1 - a) * firstBest r'' D₀ D₁ := by
  simp only [firstBest_eq]
  ring

/-- The second best at a mixed share is at least the mixture of the second bests.

Proof sketch.  `le_of_forall_pos_le_add`: for `ε > 0` pick feasible gains `g' > secondBest r' - ε`
and `g'' > secondBest r'' - ε` (`exists_lt_of_lt_csSup` with `feasibleGains_nonempty`).  By
`mix_mem_feasibleGains` and `le_csSup` (`bddAbove_feasibleGains` at the mixed share, which lies
in `[0, 1]` by convexity: `nlinarith` or `Convex` of `Icc`), `a * g' + (1 - a) * g''` is at most
the second best at the mixed share; `nlinarith` with `ha.1`, `sub_nonneg.2 ha.2` finishes.
Compare `secondBest_ge` in `Auctions.Partnership.TwoLot`. -/
theorem secondBest_mix_le (ha : a ∈ Icc (0 : ℝ) 1) (hr' : r' ∈ Icc (0 : ℝ) 1)
    (hr'' : r'' ∈ Icc (0 : ℝ) 1) :
    a * secondBest r' D₀ D₁ + (1 - a) * secondBest r'' D₀ D₁ ≤
      secondBest (a * r' + (1 - a) * r'') D₀ D₁ := by
  have hr : a * r' + (1 - a) * r'' ∈ Icc (0 : ℝ) 1 := mix_mem_Icc ha ⟨r', hr'⟩ ⟨r'', hr''⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g', hg', hlt'⟩ := exists_lt_of_lt_csSup (feasibleGains_nonempty D₀ D₁ hr')
    (sub_lt_self (secondBest r' D₀ D₁) hε)
  obtain ⟨g'', hg'', hlt''⟩ := exists_lt_of_lt_csSup (feasibleGains_nonempty D₀ D₁ hr'')
    (sub_lt_self (secondBest r'' D₀ D₁) hε)
  have hle : a * g' + (1 - a) * g'' ≤ secondBest (a * r' + (1 - a) * r'') D₀ D₁ :=
    le_csSup (bddAbove_feasibleGains D₀ D₁ hr) (mix_mem_feasibleGains ha hg' hg'')
  have h1 := mul_le_mul_of_nonneg_left hlt'.le ha.1
  have h2 := mul_le_mul_of_nonneg_left hlt''.le (sub_nonneg.2 ha.2)
  linarith

/-- **Headline.**  For every pair of value distributions `D₀`, `D₁`, the second-best gains of
dissolving the partnership with shares `r` and `1 - r` are a concave function of `r` on
`[0, 1]`.

Proof sketch.  `refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩`; substitute
`b = 1 - a` (`eq_sub_of_add_eq'`), rewrite `smul_eq_mul`, and apply `secondBest_mix_le` with
`⟨ha, by linarith⟩`. -/
theorem concaveOn_secondBest : ConcaveOn ℝ (Icc (0 : ℝ) 1) fun r => secondBest r D₀ D₁ := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  simpa only [smul_eq_mul] using secondBest_mix_le D₀ D₁ ⟨ha, by linarith⟩ hx hy

/-- The three-point form of concavity: for shares `r' ≤ r ≤ r''` in `[0, 1]`,
`(r'' - r) * secondBest r' + (r - r') * secondBest r'' ≤ (r'' - r') * secondBest r`.

Proof sketch.  If `r' = r''` then `r = r'` and both sides are `0`.  Otherwise put
`a = (r'' - r) / (r'' - r')`, which lies in `[0, 1]` (`div_nonneg`, `div_le_one`), and check
`a * r' + (1 - a) * r'' = r` (`field_simp`, `ring`).  `secondBest_mix_le` at `a` gives
`a * secondBest r' + (1 - a) * secondBest r'' ≤ secondBest r`; multiply by `r'' - r' > 0`
(`mul_le_mul_of_nonneg_left`) and simplify with `field_simp`. -/
theorem secondBest_interp (hr' : r' ∈ Icc (0 : ℝ) 1) (hr'' : r'' ∈ Icc (0 : ℝ) 1)
    (h₁ : r' ≤ r) (h₂ : r ≤ r'') :
    (r'' - r) * secondBest r' D₀ D₁ + (r - r') * secondBest r'' D₀ D₁ ≤
      (r'' - r') * secondBest r D₀ D₁ := by
  rcases eq_or_lt_of_le (h₁.trans h₂) with h | h
  · rw [show r'' - r = 0 by linarith, show r - r' = 0 by linarith, show r'' - r' = 0 by linarith]
    simp
  · have hpos : 0 < r'' - r' := sub_pos.2 h
    have ha : (r'' - r) / (r'' - r') ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).2 (by linarith)⟩
    have hmix : (r'' - r) / (r'' - r') * r' + (1 - (r'' - r) / (r'' - r')) * r'' = r := by
      field_simp
      ring
    have key := secondBest_mix_le D₀ D₁ ha hr' hr''
    rw [hmix] at key
    have e : (r'' - r) * secondBest r' D₀ D₁ + (r - r') * secondBest r'' D₀ D₁ =
        (r'' - r') * ((r'' - r) / (r'' - r') * secondBest r' D₀ D₁ +
          (1 - (r'' - r) / (r'' - r')) * secondBest r'' D₀ D₁) := by
      field_simp
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left key hpos.le

/-- Sanity check: the mixture's allocation and payments unfold as intended. -/
example (ha : a ∈ Icc (0 : ℝ) 1) (M' : Mechanism (env r' D₀ D₁))
    (M'' : Mechanism (env r'' D₀ D₁)) (i : Fin 2) (θ : Fin 2 → ℝ) :
    ((mix ha M' M'').alloc θ : ℝ) = a * (M'.alloc θ : ℝ) + (1 - a) * (M''.alloc θ : ℝ) ∧
      (mix ha M' M'').payment i θ = a * M'.payment i θ + (1 - a) * M''.payment i θ :=
  ⟨rfl, rfl⟩

/-- Sanity check: with weight `a = r` on a mechanism for `r' = 1` and weight `1 - r` on a
mechanism for `r'' = 0`, the mixture is a mechanism for the shares `r`, `1 - r` (up to the
identity `r * 1 + (1 - r) * 0 = r`). -/
example (r : ℝ) : r * 1 + (1 - r) * 0 = r := by ring

end TwoPartner

end Auctions
