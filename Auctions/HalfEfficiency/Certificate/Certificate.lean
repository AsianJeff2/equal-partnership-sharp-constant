/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.Certificate.Splice
import Auctions.HalfEfficiency.Certificate.CoreInequality

/-!
# The discrete certificate

This file proves `Discrete.HasCertificate`: every weakly regular, finitely supported seller
with positive mass at the lowest type admits a discrete trade rule, monotone in both
arguments, whose row functions at `β = 1 / 2` are nonnegative.

The rule consists of threshold rows.  Its sequence of served masses is built by induction on
the size of the support (`exists_isMassSolution`).  If the virtual sequence never exceeds the
mass of the lowest seller, it is the solution.  Otherwise, at the first row where it does, the
two lowest seller types are merged, a solution of the merged seller is taken from the
induction hypothesis, and it is spliced in; the splice is valid by the core inequality
`spliceGap_nonneg`.

## Main results

* `Discrete.exists_isMassSolution`: for `α > 0`, a mass solution exists.
* `Discrete.hasCertificate`: the certificate property.
-/

open Finset

namespace Auctions

namespace BilateralTrade

namespace Discrete

variable {f : ℕ → ℝ} {α : ℝ}

/-- If only the lowest seller has mass, the cumulative masses are at most `f 0`. -/
theorem cum_le_of_support (hf : ∀ s, 0 ≤ f s) (h : ∀ s, 0 < s → f s = 0) (b : ℕ) :
    cum f b ≤ f 0 := by
  induction b with
  | zero => simpa using hf 0
  | succ b ih =>
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · rw [cum_succ, h b hb, add_zero]
      exact ih

/-- The first row at which the virtual sequence exceeds the mass of the lowest seller, if
there is one, is a row `k + 1` with `k ≥ 1`: the virtual sequence is `0` at row `0` and
`(1 + α)⁻¹ * f 0 / 2 ≤ f 0` at row `1`. -/
theorem exists_first_exceeding (hα : 0 ≤ α) (hf0 : 0 < f 0)
    (h : ¬ ∀ b, atomSeq α f b ≤ f 0) :
    ∃ k, 1 ≤ k ∧ (∀ b ≤ k, atomSeq α f b ≤ f 0) ∧ f 0 < atomSeq α f (k + 1) := by
  classical
  have hex : ∃ b, f 0 < atomSeq α f b := by
    simpa only [not_forall, not_le] using h
  have hspec := Nat.find_spec hex
  have h0 : Nat.find hex ≠ 0 := fun e => by
    rw [e, atomSeq_zero] at hspec
    exact lt_asymm hf0 hspec
  have h1 : Nat.find hex ≠ 1 := fun e => by
    rw [e, atomSeq_one] at hspec
    have := mul_le_mul_of_nonneg_right (inv_one_add_mem_Ioc hα).2 hf0.le
    linarith
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := Nat.exists_eq_succ_of_ne_zero h0
  refine ⟨k, by omega, fun b hb => not_lt.1 fun hlt => Nat.find_min hex (by omega) hlt, ?_⟩
  rw [← hk]
  exact hspec

/-- **Existence of a mass solution.**  For `α > 0`, every weakly regular seller with
nonnegative masses, `0 < f 0` and support in `{0, …, N}` has a mass solution.  Induction on
`N`, for all such sellers at once. -/
theorem exists_isMassSolution (hα : 0 < α) :
    ∀ (N : ℕ) (f : ℕ → ℝ), (∀ s, 0 ≤ f s) → 0 < f 0 → IsWeaklyRegular α f →
      (∀ s, N < s → f s = 0) → ∃ m, IsMassSolution α f m := by
  intro N
  induction N with
  | zero =>
    intro f hf _ _ hN
    exact ⟨_, isMassSolution_atomSeq hα.le hf fun b => by
      linarith [atomSeq_le_half hα.le hf b, cum_le_of_support hf hN b, cum_nonneg hf b]⟩
  | succ N ih =>
    intro f hf hf0 hreg hN
    by_cases h : ∀ b, atomSeq α f b ≤ f 0
    · exact ⟨_, isMassSolution_atomSeq hα.le hf h⟩
    · obtain ⟨k, hk, ha, hb⟩ := exists_first_exceeding hα.le hf0 h
      obtain ⟨μ, hμ⟩ := ih (mergeLow f) (mergeLow_nonneg hf) (mergeLow_zero_pos hf hf0)
        (hreg.mergeLow hα.le hf) (mergeLow_eq_zero hN)
      exact ⟨_, isMassSolution_spliceSeq hα.le hf hf0 hk ha hb
        (spliceGap_nonneg hα hf hf0 hreg hk hb) hμ⟩

/-- **Headline.**  The certificate property holds: for every multiplier `α ≥ 0` and all
nonnegative, finitely supported seller masses `f` with `0 < f 0` that are weakly regular at
`α`, there is a discrete trade rule with values in `[0, 1]`, nondecreasing in the buyer's
index, nonincreasing in the seller's index, with no trade when `b ≤ s`, for which every
buyer's contribution to the Lagrangian at `β = 1 / 2` is nonnegative.

At `α = 0` the rule trades whenever `s < b`.  For `α > 0` it is the threshold rule of a mass
solution. -/
theorem hasCertificate : HasCertificate := by
  intro α f hα hf hf0 hfin hreg
  rcases hα.eq_or_lt with rfl | hα'
  · exact exists_rule_zero hf
  · obtain ⟨N, hN⟩ := hfin.bddAbove
    have hsupp : ∀ s, N < s → f s = 0 := fun s hs => by
      by_contra h
      exact absurd (hN (Function.mem_support.2 h)) (not_le.2 hs)
    obtain ⟨m, hm⟩ := exists_isMassSolution hα' N f hf hf0 hreg hsupp
    exact exists_rule_of_isMassSolution hf (pos_of_pos_succ hα' hf hf0 hreg) hm

end Discrete

end BilateralTrade

end Auctions
