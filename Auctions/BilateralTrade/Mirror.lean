/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.Benchmarks
import Auctions.Probability.ReflectLaw

/-!
# The mirror symmetry of bilateral trade

For `c : ℝ` the *mirror* of the pair `(S, B)` (seller's cost distribution `S`, buyer's value
distribution `B`) is the pair `(B.reflect c, S.reflect c)`: the new seller's cost is `c` minus
the old buyer's value and the new buyer's value is `c` minus the old seller's cost.  The gains
from trade `θ 1 - θ 0` are unchanged by the profile map
`mirrorMap c θ = ![c - θ 1, c - θ 0]`, which carries the prior of the mirrored pair to the prior
of the original pair and back.  Composing a trade rule with `mirrorMap c` exchanges the seller's
and the buyer's interim probabilities of trade (up to reflection of the report) and preserves the
virtual surplus, so it preserves the three conditions of Myerson and Satterthwaite's
characterization (`BilateralTrade.feasibleGains_eq`).

## Main definitions

* `BilateralTrade.mirrorMap`, `BilateralTrade.mirrorEquiv`.

## Main statements

* `ValueDistribution.reflect_reflect`: reflecting twice at the same point gives the original
  distribution.
* `BilateralTrade.prior_mirror`: the prior of the mirrored pair is the image of the prior under
  `mirrorMap c`.
* `BilateralTrade.feasibleGains_mirror`, `BilateralTrade.secondBest_mirror`,
  `BilateralTrade.firstBest_mirror`: the attainable gains, the second best and the first best of
  the mirrored pair are those of the original pair.
-/

open MeasureTheory Set

namespace Auctions

namespace ValueDistribution

/-- Reflecting twice at the same point gives the original distribution.

Proof sketch.  `cases F`; the fields `lo`, `hi` and `pdf` of the double reflection are
`c - (c - x)`, equal to the original ones by `sub_sub_cancel`; the proof fields agree by proof
irrelevance. -/
theorem reflect_reflect (F : ValueDistribution) (c : ℝ) : (F.reflect c).reflect c = F := by
  cases F
  simp only [reflect, sub_sub_cancel]

end ValueDistribution

namespace BilateralTrade

/-- The mirror map on profiles: `θ ↦ (c - θ 1, c - θ 0)`. -/
def mirrorMap (c : ℝ) (θ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![c - θ 1, c - θ 0]

@[simp] theorem mirrorMap_zero (c : ℝ) (θ : Fin 2 → ℝ) : mirrorMap c θ 0 = c - θ 1 := rfl
@[simp] theorem mirrorMap_one (c : ℝ) (θ : Fin 2 → ℝ) : mirrorMap c θ 1 = c - θ 0 := rfl

/-- The mirror map is an involution. -/
@[simp] theorem mirrorMap_mirrorMap (c : ℝ) (θ : Fin 2 → ℝ) :
    mirrorMap c (mirrorMap c θ) = θ := by
  funext i
  fin_cases i <;> simp [mirrorMap]

theorem mirrorMap_vec (c s v : ℝ) : mirrorMap c ![s, v] = ![c - v, c - s] := rfl

theorem measurable_mirrorMap (c : ℝ) : Measurable (mirrorMap c) :=
  measurable_pi_iff.2 (Fin.forall_fin_two.2
    ⟨measurable_const.sub (measurable_pi_apply 1), measurable_const.sub (measurable_pi_apply 0)⟩)

/-- The mirror map as a measurable equivalence (it is its own inverse). -/
def mirrorEquiv (c : ℝ) : (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) where
  toFun := mirrorMap c
  invFun := mirrorMap c
  left_inv := mirrorMap_mirrorMap c
  right_inv := mirrorMap_mirrorMap c
  measurable_toFun := measurable_mirrorMap c
  measurable_invFun := measurable_mirrorMap c

@[simp] theorem coe_mirrorEquiv (c : ℝ) : ⇑(mirrorEquiv c) = mirrorMap c := rfl

variable (S B : ValueDistribution) (c : ℝ)

/-- The prior of the mirrored pair `(B.reflect c, S.reflect c)` is the image of the prior of
`(S, B)` under the mirror map.

Proof sketch.  `Measure.pi_eq`: the preimage of a box `univ.pi s` under `mirrorMap c` is the box
with sides `(c - ·)⁻¹' s 1` and `(c - ·)⁻¹' s 0` (`Set.ext`, `Fin.forall_fin_two`); its measure is
a product (`Measure.pi_pi`), and each factor is a measure of a reflected law
(`ValueDistribution.law_reflect`, `Measure.map_apply`). -/
theorem prior_mirror :
    (env (B.reflect c) (S.reflect c)).prior = (env S B).prior.map (mirrorMap c) := by
  have hg : Measurable fun v : ℝ => c - v := measurable_const.sub measurable_id
  show Measure.pi (env (B.reflect c) (S.reflect c)).μ = _
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_mirrorMap c) (MeasurableSet.univ_pi hs)]
  have hpre : mirrorMap c ⁻¹' univ.pi s =
      univ.pi ![(fun v : ℝ => c - v) ⁻¹' s 1, (fun v : ℝ => c - v) ⁻¹' s 0] := by
    ext θ
    simp only [mem_preimage, mem_univ_pi, Fin.forall_fin_two, mirrorMap_zero, mirrorMap_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact and_comm
  rw [hpre, Environment.prior, Measure.pi_pi, Fin.prod_univ_two, Fin.prod_univ_two]
  change S.law _ * B.law _ = (B.reflect c).law (s 0) * (S.reflect c).law (s 1)
  rw [ValueDistribution.law_reflect, ValueDistribution.law_reflect,
    Measure.map_apply hg (hs 0), Measure.map_apply hg (hs 1), mul_comm]
  rfl

/-- Expectations for the mirrored prior: `E'[f] = E[f ∘ mirrorMap c]`; no measurability of `f`
is needed. -/
theorem integral_prior_mirror (f : (Fin 2 → ℝ) → ℝ) :
    ∫ θ, f θ ∂(env (B.reflect c) (S.reflect c)).prior =
      ∫ θ, f (mirrorMap c θ) ∂(env S B).prior := by
  rw [prior_mirror, ← coe_mirrorEquiv]
  exact integral_map_equiv (mirrorEquiv c) f

/-- The first best of the mirrored pair is the first best of the original pair. -/
theorem firstBest_mirror : firstBest (B.reflect c) (S.reflect c) = firstBest S B := by
  rw [firstBest, integral_prior_mirror]
  simp only [mirrorMap_zero, mirrorMap_one, sub_sub_sub_cancel_left]
  rfl

/-- The gains of a trade rule composed with the mirror map, for the mirrored pair, are the
gains of the trade rule for the original pair. -/
theorem gains_mirror (p : (Fin 2 → ℝ) → unitInterval) :
    gains (B.reflect c) (S.reflect c) (p ∘ mirrorMap c) = gains S B p := by
  rw [gains, integral_prior_mirror]
  simp only [Function.comp_apply, mirrorMap_zero, mirrorMap_one, sub_sub_sub_cancel_left,
    mirrorMap_mirrorMap]
  rfl

/-- The virtual surplus of a trade rule composed with the mirror map, for the mirrored pair, is
the virtual surplus of the trade rule for the original pair.

Proof sketch.  `integral_prior_mirror`, then `integral_congr_ae` on the type box: there the
mirrored virtual gain at `mirrorMap c θ` is `(c - S.virtualCost 1 (θ 0)) -
(c - B.virtualValue 1 (θ 1))` by `ValueDistribution.virtualValue_reflect` and
`ValueDistribution.virtualCost_reflect`. -/
theorem virtualSurplus_mirror (p : (Fin 2 → ℝ) → unitInterval) :
    virtualSurplus (B.reflect c) (S.reflect c) (p ∘ mirrorMap c) = virtualSurplus S B p := by
  rw [virtualSurplus, integral_prior_mirror]
  refine integral_congr_ae ((env S B).ae_mem_typeBox.mono fun θ hθ => ?_)
  obtain ⟨h0, h1⟩ := (mem_typeBox_iff S B).1 hθ
  have h0' : c - θ 0 ∈ Icc (S.reflect c).lo (S.reflect c).hi :=
    ValueDistribution.mem_Icc_reflect_iff.2 (by rwa [sub_sub_cancel])
  have h1' : c - θ 1 ∈ Icc (B.reflect c).lo (B.reflect c).hi :=
    ValueDistribution.mem_Icc_reflect_iff.2 (by rwa [sub_sub_cancel])
  simp only [virtualGain, Function.comp_apply, mirrorMap_mirrorMap, mirrorMap_zero, mirrorMap_one,
    ValueDistribution.virtualValue_reflect 1 h0', ValueDistribution.virtualCost_reflect 1 h1',
    sub_sub_cancel]
  ring

variable {S B c}

/-- The seller's interim probability of trade in the mirrored pair is the buyer's interim
probability of trade in the original pair at the reflected report. -/
theorem sellerTradeProb_mirror {p : (Fin 2 → ℝ) → unitInterval} (hp : Measurable p) (s : ℝ) :
    sellerTradeProb (B.reflect c) (S.reflect c) (p ∘ mirrorMap c) s =
      buyerTradeProb S B p (c - s) := by
  have hf : Measurable fun θ => ((p ∘ mirrorMap c) θ : ℝ) :=
    measurable_subtype_coe.comp (hp.comp (measurable_mirrorMap c))
  have hf' : Measurable fun θ => (p θ : ℝ) := measurable_subtype_coe.comp hp
  rw [sellerTradeProb, interim_zero _ _ hf, buyerTradeProb, interim_one _ _ hf',
    ValueDistribution.integral_law_reflect]
  simp only [Function.comp_apply, mirrorMap_vec, sub_sub_cancel]

/-- The buyer's interim probability of trade in the mirrored pair is the seller's interim
probability of trade in the original pair at the reflected report. -/
theorem buyerTradeProb_mirror {p : (Fin 2 → ℝ) → unitInterval} (hp : Measurable p) (s : ℝ) :
    buyerTradeProb (B.reflect c) (S.reflect c) (p ∘ mirrorMap c) s =
      sellerTradeProb S B p (c - s) := by
  have hf : Measurable fun θ => ((p ∘ mirrorMap c) θ : ℝ) :=
    measurable_subtype_coe.comp (hp.comp (measurable_mirrorMap c))
  have hf' : Measurable fun θ => (p θ : ℝ) := measurable_subtype_coe.comp hp
  rw [buyerTradeProb, interim_one _ _ hf, sellerTradeProb, interim_zero _ _ hf',
    ValueDistribution.integral_law_reflect]
  simp only [Function.comp_apply, mirrorMap_vec, sub_sub_cancel]

variable (S B c)

/-- Every gain attainable for `(S, B)` by an incentive compatible, individually rational, budget
balanced mechanism is attainable for the mirrored pair `(B.reflect c, S.reflect c)`.

Proof sketch.  By `feasibleGains_eq` it is enough to transport a measurable trade rule `p` with
the three conditions: take `p ∘ mirrorMap c`.  The interim probabilities of trade are exchanged
and reflected (`sellerTradeProb_mirror`, `buyerTradeProb_mirror`), which turns monotone into
antitone and conversely; the virtual surplus and the gains are unchanged
(`virtualSurplus_mirror`, `gains_mirror`). -/
theorem feasibleGains_subset_mirror :
    feasibleGains S B ⊆ feasibleGains (B.reflect c) (S.reflect c) := by
  rw [feasibleGains_eq, feasibleGains_eq]
  rintro g ⟨p, hp, hS, hB, h0, rfl⟩
  refine ⟨p ∘ mirrorMap c, hp.comp (measurable_mirrorMap c), ?_, ?_, ?_, gains_mirror S B c p⟩
  · intro s hs t ht hst
    have hs' := ValueDistribution.mem_Icc_reflect_iff.1 hs
    have ht' := ValueDistribution.mem_Icc_reflect_iff.1 ht
    rw [sellerTradeProb_mirror hp, sellerTradeProb_mirror hp]
    exact hB ht' hs' (by linarith)
  · intro s hs t ht hst
    have hs' := ValueDistribution.mem_Icc_reflect_iff.1 hs
    have ht' := ValueDistribution.mem_Icc_reflect_iff.1 ht
    rw [buyerTradeProb_mirror hp, buyerTradeProb_mirror hp]
    exact hS ht' hs' (by linarith)
  · rw [virtualSurplus_mirror]
    exact h0

/-- The gains attainable by incentive compatible, individually rational, budget balanced
mechanisms are the same for `(S, B)` and for the mirrored pair `(B.reflect c, S.reflect c)`.

Proof sketch.  `feasibleGains_subset_mirror` in both directions; for the converse apply it to
the mirrored pair and use `ValueDistribution.reflect_reflect`. -/
theorem feasibleGains_mirror :
    feasibleGains (B.reflect c) (S.reflect c) = feasibleGains S B := by
  refine (Subset.antisymm ?_ (feasibleGains_subset_mirror S B c))
  have h := feasibleGains_subset_mirror (B.reflect c) (S.reflect c) c
  rwa [ValueDistribution.reflect_reflect, ValueDistribution.reflect_reflect] at h

/-- **Headline.**  The second best is invariant under the mirror map: for every `c : ℝ`, the
second-best gains from trade of the pair with seller `B.reflect c` (cost `c` minus the buyer's
value) and buyer `S.reflect c` (value `c` minus the seller's cost) equal those of `(S, B)`.  No
regularity is assumed. -/
theorem secondBest_mirror : secondBest (B.reflect c) (S.reflect c) = secondBest S B := by
  rw [secondBest, secondBest, feasibleGains_mirror]

end BilateralTrade

end Auctions
