/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.Duality.InterimMonotone

/-!
# Mixtures of trade rules and convexity of the attainable set

The pointwise mixture `mix t p q = t * p + (1 - t) * q` of two trade rules is a trade rule
(randomized trade is allowed).  Gains, virtual surplus and both interim probabilities of trade
are affine in the rule, so mixtures of measurable interim-monotone rules are measurable and
interim monotone, and the set `attainable S B` of pairs `(gains p, virtualSurplus p)` over such
rules is convex (`convex_attainable`).
-/

open MeasureTheory Function Set

namespace Auctions

namespace BilateralTrade

variable (S B : ValueDistribution)

/-- The pointwise mixture of two trade rules, with weight `t` on the first. -/
def mix (t : unitInterval) (p q : (Fin 2 → ℝ) → unitInterval) (θ : Fin 2 → ℝ) : unitInterval :=
  ⟨t * p θ + (1 - t) * q θ,
    add_nonneg (mul_nonneg t.2.1 (p θ).2.1) (mul_nonneg (sub_nonneg.2 t.2.2) (q θ).2.1), by
      nlinarith [mul_le_mul_of_nonneg_left (p θ).2.2 t.2.1,
        mul_le_mul_of_nonneg_left (q θ).2.2 (sub_nonneg.2 t.2.2)]⟩

/-- The pairs `(gains, virtual surplus)` of the measurable interim-monotone trade rules. -/
def attainable : Set (ℝ × ℝ) :=
  {z | ∃ p : (Fin 2 → ℝ) → unitInterval, Measurable p ∧ IsInterimMonotone S B p ∧
    (gains S B p, virtualSurplus S B p) = z}

variable {S B} {t : unitInterval} {p q : (Fin 2 → ℝ) → unitInterval}

@[simp] theorem coe_mix (t : unitInterval) (p q : (Fin 2 → ℝ) → unitInterval) (θ : Fin 2 → ℝ) :
    (mix t p q θ : ℝ) = t * p θ + (1 - t) * q θ :=
  rfl

/-- Mixing with weight one returns the first rule. -/
example (p q : (Fin 2 → ℝ) → unitInterval) (θ : Fin 2 → ℝ) : mix 1 p q θ = p θ := by
  ext
  simp

/-- A mixture of measurable trade rules is measurable.

Proof sketch. `Measurable.subtype_mk` applied to the measurable real function
`θ ↦ t * p θ + (1 - t) * q θ` (`measurable_coe_comp hp`, `measurable_coe_comp hq`,
`Measurable.const_mul`, `Measurable.add`). -/
theorem measurable_mix (t : unitInterval) (hp : Measurable p) (hq : Measurable q) :
    Measurable (mix t p q) :=
  (((measurable_coe_comp hp).const_mul _).add
    ((measurable_coe_comp hq).const_mul _)).subtype_mk

variable (S B)

/-- Gains are affine in the trade rule.

Proof sketch. Unfold `gains`; by `coe_mix` the integrand is
`t * ((θ 1 - θ 0) * p θ) + (1 - t) * ((θ 1 - θ 0) * q θ)` (`ring` under `integral_congr_ae`);
`MeasureTheory.integral_add` and `MeasureTheory.integral_const_mul`, with integrability from
`integrable_sub_mul S B hp`, `integrable_sub_mul S B hq` and `Integrable.const_mul`. -/
theorem gains_mix (t : unitInterval) (hp : Measurable p) (hq : Measurable q) :
    gains S B (mix t p q) = t * gains S B p + (1 - t) * gains S B q := by
  unfold gains
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_sub_mul S B hp).const_mul _)
      ((integrable_sub_mul S B hq).const_mul _)]
  congr 1
  ext θ
  simp only [coe_mix]
  ring

/-- The virtual surplus is affine in the trade rule.

Proof sketch. As `gains_mix`, with `integrable_virtualGain_mul S B ⟨zero_le_one, le_rfl⟩ hp`
(the multiplier `1` lies in `Icc 0 1`) in place of `integrable_sub_mul`. -/
theorem virtualSurplus_mix (t : unitInterval) (hp : Measurable p) (hq : Measurable q) :
    virtualSurplus S B (mix t p q)
      = t * virtualSurplus S B p + (1 - t) * virtualSurplus S B q := by
  unfold virtualSurplus
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_virtualGain_mul S B ⟨zero_le_one, le_rfl⟩ hp).const_mul _)
      ((integrable_virtualGain_mul S B ⟨zero_le_one, le_rfl⟩ hq).const_mul _)]
  congr 1
  ext θ
  simp only [coe_mix]
  ring

/-- The seller's interim probability of trade is affine in the trade rule.

Proof sketch. Rewrite the three terms with `sellerTradeProb_eq_integral S B`
(`measurable_mix t hp hq`, `hp`, `hq`); `coe_mix`, `MeasureTheory.integral_add`,
`MeasureTheory.integral_const_mul`, with `integrable_coe_cons_left B hp s` and
`integrable_coe_cons_left B hq s`. -/
theorem sellerTradeProb_mix (t : unitInterval) (hp : Measurable p) (hq : Measurable q) (s : ℝ) :
    sellerTradeProb S B (mix t p q) s
      = t * sellerTradeProb S B p s + (1 - t) * sellerTradeProb S B q s := by
  rw [sellerTradeProb_eq_integral S B (measurable_mix t hp hq),
    sellerTradeProb_eq_integral S B hp, sellerTradeProb_eq_integral S B hq,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_coe_cons_left B hp s).const_mul _)
      ((integrable_coe_cons_left B hq s).const_mul _)]
  rfl

/-- The buyer's interim probability of trade is affine in the trade rule.

Proof sketch. As `sellerTradeProb_mix`, with `buyerTradeProb_eq_integral` and
`integrable_coe_cons_right`. -/
theorem buyerTradeProb_mix (t : unitInterval) (hp : Measurable p) (hq : Measurable q) (s : ℝ) :
    buyerTradeProb S B (mix t p q) s
      = t * buyerTradeProb S B p s + (1 - t) * buyerTradeProb S B q s := by
  rw [buyerTradeProb_eq_integral S B (measurable_mix t hp hq),
    buyerTradeProb_eq_integral S B hp, buyerTradeProb_eq_integral S B hq,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_coe_cons_right S hp s).const_mul _)
      ((integrable_coe_cons_right S hq s).const_mul _)]
  rfl

variable {S B}

/-- A mixture of measurable interim-monotone trade rules is interim monotone.

Proof sketch. Seller: for `s ≤ s'` in the interval rewrite with `sellerTradeProb_mix` and add
the two inequalities `h.1 hs hs' hss'`, `h'.1 hs hs' hss'` multiplied by `t ≥ 0` and
`1 - t ≥ 0` (`mul_le_mul_of_nonneg_left`, `add_le_add`).  Buyer: the same with
`buyerTradeProb_mix` and `h.2`, `h'.2`. -/
theorem IsInterimMonotone.mix (t : unitInterval) (hp : Measurable p) (hq : Measurable q)
    (h : IsInterimMonotone S B p) (h' : IsInterimMonotone S B q) :
    IsInterimMonotone S B (mix t p q) := by
  have ht : (0 : ℝ) ≤ t := t.2.1
  have ht' : (0 : ℝ) ≤ 1 - t := sub_nonneg.2 t.2.2
  refine ⟨fun s hs s' hs' hss' => ?_, fun s hs s' hs' hss' => ?_⟩
  · rw [sellerTradeProb_mix S B t hp hq, sellerTradeProb_mix S B t hp hq]
    exact add_le_add (mul_le_mul_of_nonneg_left (h.1 hs hs' hss') ht)
      (mul_le_mul_of_nonneg_left (h'.1 hs hs' hss') ht')
  · rw [buyerTradeProb_mix S B t hp hq, buyerTradeProb_mix S B t hp hq]
    exact add_le_add (mul_le_mul_of_nonneg_left (h.2 hs hs' hss') ht)
      (mul_le_mul_of_nonneg_left (h'.2 hs hs' hss') ht')

variable (S B)

/-- The attainable set is convex.

Proof sketch. Take `z = (gains p, virtualSurplus p)`, `z' = (gains q, virtualSurplus q)` in the
set and `a b ≥ 0` with `a + b = 1`; put `t = ⟨a, ha, by linarith⟩`, so `1 - t = b`.  The rule
`mix t p q` is measurable (`measurable_mix`) and interim monotone (`IsInterimMonotone.mix`),
and its pair is `a • z + b • z'` by `gains_mix`, `virtualSurplus_mix` (`Prod.ext`, `smul_eq_mul`,
`Prod.smul_mk`, `Prod.mk_add_mk`). -/
theorem convex_attainable : Convex ℝ (attainable S B) := by
  rintro _ ⟨p, hp, hpm, rfl⟩ _ ⟨q, hq, hqm, rfl⟩ a b ha hb hab
  have hb' : b = 1 - a := by linarith
  subst hb'
  let t : unitInterval := ⟨a, ha, by linarith⟩
  refine ⟨mix t p q, measurable_mix t hp hq, hpm.mix t hp hq hqm, ?_⟩
  rw [gains_mix S B t hp hq, virtualSurplus_mix S B t hp hq]
  rfl

end BilateralTrade

end Auctions
