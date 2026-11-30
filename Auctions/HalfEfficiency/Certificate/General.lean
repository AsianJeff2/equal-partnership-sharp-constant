/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.Certificate.Certificate
import Auctions.HalfEfficiency.Discrete.General

/-!
# The general certificate: consistency with the certificate for weakly regular sellers

`Discrete.HasGeneralCertificate` (in `Auctions.HalfEfficiency.Discrete.General`) asks, for every
seller with nonnegative masses, for a rule with `0 ≤ HFull f α (1 / 2) N b x` at every buyer
index `b`.  This file checks that the notion is consistent with `Discrete.HasCertificate`: for
weakly regular masses supported below `N`, the rule given by `Discrete.hasCertificate`
satisfies the general inequality at every `b`
(`Discrete.exists_HFull_nonneg_of_isWeaklyRegular`).  For `b ≤ N` the two functions agree
(`Discrete.HFull_eq_H`); for `b > N`, `HFull f α β N b x ≥ HFull f α β b b x = H f α β b x`
(`Discrete.HFull_le_HFull`).

Conversely, a general certificate can always be cut to the triangle `s < b` without
decreasing `HFull`, so `Discrete.HasGeneralCertificate` is equivalent to the certificate
property `Discrete.HasCertificate` with its weak regularity hypothesis removed
(`Discrete.hasGeneralCertificate_iff`).

The general certificate property itself, for masses that are not weakly regular, is proved in
`Auctions.HalfEfficiency.Certificate.CertificateAll` (`Discrete.hasGeneralCertificate`).
-/

open Finset

namespace Auctions

namespace BilateralTrade

namespace Discrete

variable {N : ℕ} {f : ℕ → ℝ} {x : ℕ → ℕ → ℝ} {α β : ℝ}

/-- Masses that vanish from the index `N` on have finite support. -/
theorem finite_support_of_vanish (hfN : ∀ s, N ≤ s → f s = 0) : (Function.support f).Finite := by
  refine (Finset.range N).finite_toSet.subset fun s hs => ?_
  simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hs ⊢
  by_contra h
  exact hs (hfN s (not_lt.1 h))

/-- Masses with finite support vanish from some index `N` on. -/
theorem exists_vanish_of_finite_support (hfin : (Function.support f).Finite) :
    ∃ N : ℕ, ∀ s, N ≤ s → f s = 0 := by
  obtain ⟨M, hM⟩ := hfin.bddAbove
  refine ⟨M + 1, fun s hs => ?_⟩
  by_contra h
  have := hM (Function.mem_support.2 h)
  omega

/-- For a rule with nonnegative values and no trade when `b ≤ s`, nonnegative masses supported
below `N` and `α ≥ 0`, if every `H f α β b x` is nonnegative then so is every
`HFull f α β N b x`, at every buyer index `b`. -/
theorem HFull_nonneg_of_H_nonneg (hf : ∀ s, 0 ≤ f s) (hfN : ∀ s, N ≤ s → f s = 0)
    (hx : ∀ s b, 0 ≤ x s b) (hxd : ∀ s b, b ≤ s → x s b = 0) (hα : 0 ≤ α)
    (hH : ∀ b, 0 ≤ H f α β b x) (b : ℕ) : 0 ≤ HFull f α β N b x := by
  rcases le_total b N with hb | hb
  · rw [HFull_eq_H hxd hb]
    exact hH b
  · have h1 := HFull_le_HFull (β := β) hb hf hfN hx hα b
    rw [HFull_eq_H hxd le_rfl] at h1
    exact (hH b).trans h1

/-- For every `α ≥ 0`, every `N`, and nonnegative masses `f` with `0 < f 0`, `f s = 0` for
`s ≥ N`, that are weakly regular at `α`, there is a discrete trade rule with values in
`[0, 1]`, nondecreasing in the buyer's index, nonincreasing in the seller's index, with no trade
when `b ≤ s` (in particular none with the buyer of index `0`), and with
`0 ≤ HFull f α (1 / 2) N b x` for every buyer index `b`.  That is, the conclusion of
`Discrete.HasGeneralCertificate` holds for weakly regular masses; the rule is the one given by
`Discrete.hasCertificate`. -/
theorem exists_HFull_nonneg_of_isWeaklyRegular (hα : 0 ≤ α) (hf : ∀ s, 0 ≤ f s)
    (hf0 : 0 < f 0) (hfN : ∀ s, N ≤ s → f s = 0) (hreg : IsWeaklyRegular α f) :
    ∃ x : ℕ → ℕ → ℝ, (∀ s b, x s b ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ s, Monotone (x s)) ∧
      (∀ b, Antitone fun s => x s b) ∧ (∀ s b, b ≤ s → x s b = 0) ∧
      ∀ b, 0 ≤ HFull f α (1 / 2) N b x := by
  obtain ⟨x, hx, hb, hs, hxd, hH⟩ := hasCertificate α f hα hf hf0 (finite_support_of_vanish hfN) hreg
  exact ⟨x, hx, hb, hs, hxd,
    HFull_nonneg_of_H_nonneg hf hfN (fun s b => (hx s b).1) hxd hα hH⟩

/-- At `α = 0` the conclusion of `Discrete.HasGeneralCertificate` holds for all nonnegative
masses `f` with `0 < f 0` and `f s = 0` for `s ≥ N`, with no regularity assumption: weak
regularity at `0` is automatic (`Discrete.isWeaklyRegular_zero`). -/
theorem exists_HFull_nonneg_zero (hf : ∀ s, 0 ≤ f s) (hf0 : 0 < f 0)
    (hfN : ∀ s, N ≤ s → f s = 0) :
    ∃ x : ℕ → ℕ → ℝ, (∀ s b, x s b ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ s, Monotone (x s)) ∧
      (∀ b, Antitone fun s => x s b) ∧ (∀ s b, b ≤ s → x s b = 0) ∧
      ∀ b, 0 ≤ HFull f 0 (1 / 2) N b x :=
  exists_HFull_nonneg_of_isWeaklyRegular le_rfl hf hf0 hfN (isWeaklyRegular_zero hf)

/-- `Discrete.HasGeneralCertificate` is equivalent to the certificate property
`Discrete.HasCertificate` with the weak regularity hypothesis removed: for every `α ≥ 0` and all
nonnegative, finitely supported masses `f` with `0 < f 0`, a discrete trade rule with values in
`[0, 1]`, nondecreasing in the buyer's index, nonincreasing in the seller's index, with no
trade when `b ≤ s`, and `0 ≤ H f α (1 / 2) b x` for every buyer index `b`.

From left to right, the rule of the general certificate is cut to the triangle `s < b` and to
`s < N` (`Discrete.cutRule`), which does not decrease `HFull`
(`Discrete.HFull_le_HFull_cutRule`), and on the cut rule `HFull` equals `H`
(`Discrete.HFull_cutRule_eq_H`).  From right to left, `Discrete.HFull_nonneg_of_H_nonneg`. -/
theorem hasGeneralCertificate_iff : HasGeneralCertificate ↔
    ∀ (α : ℝ) (f : ℕ → ℝ), 0 ≤ α → (∀ s, 0 ≤ f s) → 0 < f 0 → (Function.support f).Finite →
      ∃ x : ℕ → ℕ → ℝ, (∀ s b, x s b ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ s, Monotone (x s)) ∧
        (∀ b, Antitone fun s => x s b) ∧ (∀ s b, b ≤ s → x s b = 0) ∧
        ∀ b, 0 ≤ H f α (1 / 2) b x := by
  constructor
  · intro hC α f hα hf hf0 hfin
    obtain ⟨N, hN⟩ := exists_vanish_of_finite_support hfin
    obtain ⟨x, hx, hb, hs, -, hH⟩ := hC α N f hα hf hf0 hN
    have hx' : ∀ s b, 0 ≤ x s b := fun s b => (hx s b).1
    refine ⟨cutRule N x, cutRule_mem_Icc hx, monotone_cutRule hx' hb, antitone_cutRule hx' hs,
      fun s b h => cutRule_of_le h, fun b => ?_⟩
    rw [← HFull_cutRule_eq_H f α (1 / 2) N b x]
    exact (hH b).trans (HFull_le_HFull_cutRule hf hx' hα b)
  · intro h α N f hα hf hf0 hfN
    obtain ⟨x, hx, hb, hs, hxd, hH⟩ := h α f hα hf hf0 (finite_support_of_vanish hfN)
    exact ⟨x, hx, hb, hs, fun s => hxd s 0 (Nat.zero_le s),
      HFull_nonneg_of_H_nonneg hf hfN (fun s b => (hx s b).1) hxd hα hH⟩

end Discrete

end BilateralTrade

end Auctions
