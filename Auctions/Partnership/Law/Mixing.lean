/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Law.Basic
import Auctions.Partnership.Mixing

/-!
# Mixtures of dissolution mechanisms for arbitrary value laws

For two value laws `L₀`, `L₁`, a mechanism `M'` for the shares `r'`, `1 - r'` and a mechanism
`M''` for the shares `r''`, `1 - r''`, the mixture with weights `a` and `1 - a` is a mechanism
for the shares `a * r' + (1 - a) * r''` and its complement.  Because a partner's status quo
payoff is linear in the share, interim utilities and gains are the same convex combinations, so
feasibility is preserved (the mixing lemma) and the second best is concave in the share.  The
construction and the proofs are those of `Auctions.Partnership.Mixing`; no property of the laws
is used beyond the fact that the prior does not depend on the share.

## Main definitions

* `LawTwoPartner.mix ha M' M''`: the mixture.

## Main statements

* `LawTwoPartner.mix_mem_feasibleGains`: the mixing lemma.
* `LawTwoPartner.concaveOn_secondBest`: the second best is concave in the share on `[0, 1]`.
* `LawTwoPartner.secondBest_interp`: the three-point form of concavity.
-/

open MeasureTheory Function Set

namespace Auctions

namespace LawTwoPartner

variable {a r r' r'' : ℝ} {L₀ L₁ : ValueLaw}

section Mix

variable (ha : a ∈ Icc (0 : ℝ) 1) (M' : Mechanism (env r' L₀ L₁))
  (M'' : Mechanism (env r'' L₀ L₁))

/-- The mixture of a dissolution mechanism `M'` for the shares `r'`, `1 - r'` and a dissolution
mechanism `M''` for the shares `r''`, `1 - r''`, with weights `a` and `1 - a`: partner `0`'s final
share is `a * x' θ + (1 - a) * x'' θ` and partner `i` pays
`a * M'.payment i θ + (1 - a) * M''.payment i θ`.  It is a mechanism for the shares
`a * r' + (1 - a) * r''` and its complement. -/
noncomputable def mix : Mechanism (env (a * r' + (1 - a) * r'') L₀ L₁) where
  alloc θ := ⟨a * (M'.alloc θ : ℝ) + (1 - a) * (M''.alloc θ : ℝ), TwoPartner.mix_mem_Icc ha _ _⟩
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

@[simp]
theorem coe_mix_alloc (θ : Fin 2 → ℝ) :
    ((mix ha M' M'').alloc θ : ℝ) = a * (M'.alloc θ : ℝ) + (1 - a) * (M''.alloc θ : ℝ) :=
  rfl

@[simp]
theorem mix_payment (i : Fin 2) (θ : Fin 2 → ℝ) :
    (mix ha M' M'').payment i θ = a * M'.payment i θ + (1 - a) * M''.payment i θ :=
  rfl

/-- The ex post utility of the mixture is the convex combination of the ex post utilities, each
at its own share.

Proof sketch.  Port of `TwoPartner.utility_mix`.  `fin_cases i`; unfold `Mechanism.utility` and
`Environment.value_def`, use `env_q_zero`, `env_q_one`, `env_c`, `coe_mix_alloc`, `mix_payment`
(`simp only`), and close with `ring`: `(x - r) * t` and `(r - x) * t` are linear in the pair
`(x, r)`. -/
theorem utility_mix (i : Fin 2) (t : ℝ) (θ : Fin 2 → ℝ) :
    (mix ha M' M'').utility i t θ = a * M'.utility i t θ + (1 - a) * M''.utility i t θ := by
  fin_cases i <;> simp [Mechanism.utility, Environment.value_def, mix] <;> ring

/-- The interim utility of the mixture is the convex combination of the interim utilities, at
every report in the type interval.

Proof sketch.  Port of `TwoPartner.interimUtility_mix`.  The three environments have the same
prior (`prior_eq`) and the same type sets (`typeSet_eq`), by `rfl`.  Unfold with
`Mechanism.interimUtility_def` (or `Mechanism.interimUtility`, `interim_def`), rewrite the
integrand with `utility_mix`, and split with `MeasureTheory.integral_add` and
`MeasureTheory.integral_const_mul`; the two summands are integrable by
`Mechanism.integrable_utility_update` for `M'` and `M''` at `hs` (`.const_mul`). -/
theorem interimUtility_mix (i : Fin 2) (t : ℝ) {s : ℝ}
    (hs : s ∈ (env (a * r' + (1 - a) * r'') L₀ L₁).typeSet i) :
    (mix ha M' M'').interimUtility i t s =
      a * M'.interimUtility i t s + (1 - a) * M''.interimUtility i t s := by
  have h1 : Integrable (fun θ => a * M'.utility i t (update θ i s)) (prior L₀ L₁) :=
    (M'.integrable_utility_update i t hs).const_mul a
  have h2 : Integrable (fun θ => (1 - a) * M''.utility i t (update θ i s)) (prior L₀ L₁) :=
    (M''.integrable_utility_update i t hs).const_mul (1 - a)
  have key : (mix ha M' M'').interimUtility i t s =
      ∫ θ, (a * M'.utility i t (update θ i s) + (1 - a) * M''.utility i t (update θ i s))
        ∂(prior L₀ L₁) := by
    simp only [Mechanism.interimUtility, interim_def, utility_mix]
    rfl
  rw [key, integral_add h1 h2, integral_const_mul, integral_const_mul]
  rfl

/-- A mixture of Bayesian incentive compatible mechanisms is Bayesian incentive compatible.

Proof sketch.  Port of `TwoPartner.isBIC_mix`.  `intro i t ht s hs`; rewrite both sides with
`interimUtility_mix` (`Mechanism.truthfulUtility` is `interimUtility i t t`); the memberships
`ht`, `hs` are memberships in the type sets of `env r' L₀ L₁` and `env r'' L₀ L₁` by `rfl`.
Then `add_le_add (mul_le_mul_of_nonneg_left (hM' i t ht s hs) ha.1)
(mul_le_mul_of_nonneg_left (hM'' i t ht s hs) (sub_nonneg.2 ha.2))`. -/
theorem isBIC_mix (hM' : M'.IsBIC) (hM'' : M''.IsBIC) : (mix ha M' M'').IsBIC := by
  intro i t ht s hs
  rw [Mechanism.truthfulUtility, interimUtility_mix ha M' M'' i t hs,
    interimUtility_mix ha M' M'' i t ht]
  exact add_le_add (mul_le_mul_of_nonneg_left (hM' i t ht s hs) ha.1)
    (mul_le_mul_of_nonneg_left (hM'' i t ht s hs) (sub_nonneg.2 ha.2))

/-- A mixture of interim individually rational mechanisms is interim individually rational.

Proof sketch.  Port of `TwoPartner.isIR_mix`.  `intro i t ht`; rewrite with
`interimUtility_mix`; `add_nonneg (mul_nonneg ha.1 (hM' i t ht))
(mul_nonneg (sub_nonneg.2 ha.2) (hM'' i t ht))`. -/
theorem isIR_mix (hM' : M'.IsIR) (hM'' : M''.IsIR) : (mix ha M' M'').IsIR := by
  intro i t ht
  rw [Mechanism.truthfulUtility, interimUtility_mix ha M' M'' i t ht]
  exact add_nonneg (mul_nonneg ha.1 (hM' i t ht)) (mul_nonneg (sub_nonneg.2 ha.2) (hM'' i t ht))

/-- A mixture of ex post budget balanced mechanisms is ex post budget balanced.

Proof sketch.  Port of `TwoPartner.isBudgetBalanced_mix`.  `intro θ hθ`; the type boxes agree
(`typeBox_eq`, `rfl`); with `Fin.sum_univ_two` and `mix_payment` the sum is
`a * (M'.payment 0 θ + M'.payment 1 θ) + (1 - a) * (M''.payment 0 θ + M''.payment 1 θ)`, which
is `0` by `hM' θ hθ` and `hM'' θ hθ` (`linear_combination`). -/
theorem isBudgetBalanced_mix (hM' : M'.IsBudgetBalanced) (hM'' : M''.IsBudgetBalanced) :
    (mix ha M' M'').IsBudgetBalanced := by
  intro θ hθ
  have h' := hM' θ hθ
  have h'' := hM'' θ hθ
  simp only [Fin.sum_univ_two] at h' h'' ⊢
  rw [mix_payment, mix_payment]
  linear_combination a * h' + (1 - a) * h''

/-- The gains of the mixture are the convex combination of the gains, each at its own share:
pointwise the integrand of the mixture is the same combination of the two integrands, which are
integrable by `integrable_gains_integrand`. -/
theorem gains_mix :
    gains (a * r' + (1 - a) * r'') L₀ L₁ (mix ha M' M'').alloc =
      a * gains r' L₀ L₁ M'.alloc + (1 - a) * gains r'' L₀ L₁ M''.alloc := by
  have h1 : Integrable (fun θ : Fin 2 → ℝ => a * (((M'.alloc θ : ℝ) - r') * θ 0 +
      ((1 - (M'.alloc θ : ℝ)) - (1 - r')) * θ 1)) (prior L₀ L₁) :=
    (integrable_gains_integrand r' L₀ L₁ M'.measurable_alloc).const_mul a
  have h2 : Integrable (fun θ : Fin 2 → ℝ => (1 - a) * (((M''.alloc θ : ℝ) - r'') * θ 0 +
      ((1 - (M''.alloc θ : ℝ)) - (1 - r'')) * θ 1)) (prior L₀ L₁) :=
    (integrable_gains_integrand r'' L₀ L₁ M''.measurable_alloc).const_mul (1 - a)
  have key : gains (a * r' + (1 - a) * r'') L₀ L₁ (mix ha M' M'').alloc =
      ∫ θ, (a * (((M'.alloc θ : ℝ) - r') * θ 0 + ((1 - (M'.alloc θ : ℝ)) - (1 - r')) * θ 1) +
        (1 - a) * (((M''.alloc θ : ℝ) - r'') * θ 0 +
          ((1 - (M''.alloc θ : ℝ)) - (1 - r'')) * θ 1)) ∂prior L₀ L₁ := by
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
    (hg' : g' ∈ feasibleGains r' L₀ L₁) (hg'' : g'' ∈ feasibleGains r'' L₀ L₁) :
    a * g' + (1 - a) * g'' ∈ feasibleGains (a * r' + (1 - a) * r'') L₀ L₁ := by
  obtain ⟨M', hBIC', hIR', hBB', rfl⟩ := hg'
  obtain ⟨M'', hBIC'', hIR'', hBB'', rfl⟩ := hg''
  exact ⟨mix ha M' M'', isBIC_mix ha M' M'' hBIC' hBIC'', isIR_mix ha M' M'' hIR' hIR'',
    isBudgetBalanced_mix ha M' M'' hBB' hBB'', gains_mix ha M' M''⟩

variable (L₀ L₁)

/-- The second best at a mixed share is at least the mixture of the second bests.

Proof sketch.  Port of `TwoPartner.secondBest_mix_le`.  The mixed share lies in `[0, 1]`
(`TwoPartner.mix_mem_Icc ha ⟨r', hr'⟩ ⟨r'', hr''⟩`).  For `ε > 0` take `g' ∈ feasibleGains r'`
with `secondBest r' - ε < g'` and `g''` likewise (`exists_lt_of_lt_csSup` with
`feasibleGains_nonempty`); by `mix_mem_feasibleGains` and `le_secondBest_of_mem`,
`a * g' + (1 - a) * g'' ≤ secondBest (a * r' + (1 - a) * r'')`.  Hence the left side minus `ε`
is below the right side for every `ε > 0` (`le_of_forall_pos_lt_add` or
`le_of_forall_sub_le`). -/
theorem secondBest_mix_le (ha : a ∈ Icc (0 : ℝ) 1) (hr' : r' ∈ Icc (0 : ℝ) 1)
    (hr'' : r'' ∈ Icc (0 : ℝ) 1) :
    a * secondBest r' L₀ L₁ + (1 - a) * secondBest r'' L₀ L₁ ≤
      secondBest (a * r' + (1 - a) * r'') L₀ L₁ := by
  have hr : a * r' + (1 - a) * r'' ∈ Icc (0 : ℝ) 1 :=
    TwoPartner.mix_mem_Icc ha ⟨r', hr'⟩ ⟨r'', hr''⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g', hg', hlt'⟩ := exists_lt_of_lt_csSup (feasibleGains_nonempty L₀ L₁ hr')
    (sub_lt_self (secondBest r' L₀ L₁) hε)
  obtain ⟨g'', hg'', hlt''⟩ := exists_lt_of_lt_csSup (feasibleGains_nonempty L₀ L₁ hr'')
    (sub_lt_self (secondBest r'' L₀ L₁) hε)
  have hle : a * g' + (1 - a) * g'' ≤ secondBest (a * r' + (1 - a) * r'') L₀ L₁ :=
    le_secondBest_of_mem hr (mix_mem_feasibleGains ha hg' hg'')
  have h1 := mul_le_mul_of_nonneg_left hlt'.le ha.1
  have h2 := mul_le_mul_of_nonneg_left hlt''.le (sub_nonneg.2 ha.2)
  linarith

/-- **Headline.**  For arbitrary value laws `L₀` and `L₁`, the second-best gains of dissolving
the partnership are a concave function of partner `0`'s share `r` on `[0, 1]`. -/
theorem concaveOn_secondBest : ConcaveOn ℝ (Icc (0 : ℝ) 1) fun r => secondBest r L₀ L₁ := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  simpa only [smul_eq_mul] using secondBest_mix_le L₀ L₁ ⟨ha, by linarith⟩ hx hy

/-- The three-point form of concavity: for shares `r' ≤ r ≤ r''` in `[0, 1]`,
`(r'' - r) * secondBest r' + (r - r') * secondBest r'' ≤ (r'' - r') * secondBest r`.

Proof sketch.  Port of `TwoPartner.secondBest_interp`.  If `r' = r''` then `r = r'` and both
sides are `0`.  Otherwise put `a = (r'' - r) / (r'' - r')`, which lies in `[0, 1]`
(`div_nonneg`, `div_le_one`), and check `a * r' + (1 - a) * r'' = r` (`field_simp`, `ring`).
`secondBest_mix_le` at `a` gives `a * secondBest r' + (1 - a) * secondBest r'' ≤ secondBest r`;
multiply by `r'' - r' > 0` and simplify (`field_simp` in the hypothesis, `linarith`). -/
theorem secondBest_interp (hr' : r' ∈ Icc (0 : ℝ) 1) (hr'' : r'' ∈ Icc (0 : ℝ) 1)
    (h₁ : r' ≤ r) (h₂ : r ≤ r'') :
    (r'' - r) * secondBest r' L₀ L₁ + (r - r') * secondBest r'' L₀ L₁ ≤
      (r'' - r') * secondBest r L₀ L₁ := by
  rcases eq_or_lt_of_le (h₁.trans h₂) with h | h
  · rw [show r'' - r = 0 by linarith, show r - r' = 0 by linarith, show r'' - r' = 0 by linarith]
    simp
  · have hpos : 0 < r'' - r' := sub_pos.2 h
    have ha : (r'' - r) / (r'' - r') ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).2 (by linarith)⟩
    have hmix : (r'' - r) / (r'' - r') * r' + (1 - (r'' - r) / (r'' - r')) * r'' = r := by
      field_simp
      ring
    have key := secondBest_mix_le L₀ L₁ ha hr' hr''
    rw [hmix] at key
    have e : (r'' - r) * secondBest r' L₀ L₁ + (r - r') * secondBest r'' L₀ L₁ =
        (r'' - r') * ((r'' - r) / (r'' - r') * secondBest r' L₀ L₁ +
          (1 - (r'' - r) / (r'' - r')) * secondBest r'' L₀ L₁) := by
      field_simp
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left key hpos.le

/-- Sanity check: the mixture of two status quo mechanisms keeps the mixed share. -/
example (ha : a ∈ Icc (0 : ℝ) 1) (hr' : r' ∈ Icc (0 : ℝ) 1) (hr'' : r'' ∈ Icc (0 : ℝ) 1)
    (θ : Fin 2 → ℝ) :
    ((mix ha (noTrade L₀ L₁ hr') (noTrade L₀ L₁ hr'')).alloc θ : ℝ) = a * r' + (1 - a) * r'' :=
  rfl

end LawTwoPartner

end Auctions
