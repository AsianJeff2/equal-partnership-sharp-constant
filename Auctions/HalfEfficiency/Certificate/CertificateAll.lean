/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.Certificate.IronedRow
import Auctions.HalfEfficiency.Certificate.ConvexMinorant
import Auctions.HalfEfficiency.Certificate.General

/-!
# The discrete certificate without regularity

This file proves the general certificate property `Discrete.HasGeneralCertificate`, and with
it the certificate property of `Discrete.HasCertificate` for all nonnegative, finitely
supported seller masses `f` with `0 < f 0`, without weak regularity
(`Discrete.hasCertificate_of_nonneg`).

For `α > 0` the rule is built from three ingredients.  The lower hull polygon `envCost α f N` of
the seller's cumulative virtual cost
(`Auctions.HalfEfficiency.Certificate.Envelope`) satisfies the hypotheses of
`Discrete.exists_masses_of_convex_minorant`, which gives a nondecreasing sequence of masses
`m` whose row inequalities hold with the cost `envCost α f N`.  The rule serves buyer `b` with
the ironed row of mass `m b` (`Auctions.HalfEfficiency.Certificate.IronedRow`).  Such a row may
trade with sellers at or above the buyer; its row function in the sense of
`Discrete.HFull` is exactly the row inequality of `m` (`Discrete.HFull_ironedRule`), because
the ironed row of mass `m b` serves the mass `m b` at the virtual cost `envCost α f N (m b)`.
Cutting the rule to the triangle below the diagonal (`Discrete.hasGeneralCertificate_iff`)
gives the certificate in the original form.  At `α = 0` the rule that trades whenever `s < b`
works (`Discrete.exists_HFull_nonneg_zero`).

## Main results

* `Discrete.hasGeneralCertificate`: the general certificate property.
* `Discrete.hasCertificate_of_nonneg`: the certificate for all nonnegative, finitely supported
  masses with `0 < f 0`.
-/

open Finset

namespace Auctions

namespace BilateralTrade

namespace Discrete

variable {f : ℕ → ℝ} {α : ℝ} {N : ℕ}

/-- The rule whose row at buyer `b` is the ironed row of mass `m b`. -/
noncomputable def ironedRule (α : ℝ) (f : ℕ → ℝ) (N : ℕ) (m : ℕ → ℝ) (s b : ℕ) : ℝ :=
  ironedRow α f N (m b) s

/-- The row of buyer `b` of the ironed rule is the ironed row of mass `m b`. -/
example (α : ℝ) (f : ℕ → ℝ) (N : ℕ) (m : ℕ → ℝ) (s b : ℕ) :
    ironedRule α f N m s b = ironedRow α f N (m b) s :=
  rfl

/-- **The row identity for ironed rules.**  For masses `m b ∈ [0, cum f N]`, the contribution
of buyer `b` under the ironed rule is the served mass valued at `(1 + α) * b`, minus the
cost `envCost α f N (m b)` of the row, minus `α` times the masses served to the lower buyers,
minus the first-best term.  No monotonicity of `m` and no regularity of `f` is needed. -/
theorem HFull_ironedRule (hf : ∀ s, 0 ≤ f s) (h1 : 1 ≤ N) {m : ℕ → ℝ}
    (hm : ∀ b, m b ∈ Set.Icc 0 (cum f N)) (β : ℝ) (b : ℕ) :
    HFull f α β N b (ironedRule α f N m)
      = (1 + α) * b * m b - envCost α f N (m b) - α * ∑ j ∈ range b, m j
        - β * cumArea f b := by
  have e1 : ∀ b', tradedMass N f (ironedRule α f N m) b' = m b' := fun b' =>
    sum_mul_ironedRow hf h1 (hm b').1 (hm b').2
  have e2 : tradedVirtualCost α N f (ironedRule α f N m) b = envCost α f N (m b) :=
    sum_ironedRow_mul_costMass hf h1 (hm b).2
  rw [HFull, e1, e2, sum_congr rfl fun b' _ => e1 b', sum_mul_sub_eq_cumArea]
  ring

/-- For `α > 0`, nonnegative masses with `0 < f 0` that vanish from `N` on have a rule with
the properties asked by `Discrete.HasGeneralCertificate`: the ironed rule of the masses given
by `Discrete.exists_masses_of_convex_minorant` for the polygon `envCost α f N`. -/
theorem exists_HFull_nonneg (hα : 0 < α) (hf : ∀ s, 0 ≤ f s) (hf0 : 0 < f 0)
    (hN : ∀ s, N ≤ s → f s = 0) :
    ∃ x : ℕ → ℕ → ℝ, (∀ s b, x s b ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ s, Monotone (x s)) ∧
      (∀ b, Antitone fun s => x s b) ∧ (∀ s, x s 0 = 0) ∧
      ∀ b, 0 ≤ HFull f α (1 / 2) N b x := by
  have h1 := one_le_of_vanish hf0 hN
  obtain ⟨m, hmono, hm0, hmem, hE⟩ := exists_masses_of_convex_minorant hα hf hf0 hN
    ((convexOn_envCost hα.le hf h1).subset (Set.subset_univ _) (convex_Icc _ _))
    (continuous_envCost α f N).continuousOn (fun q _ => envCost_nonneg hα.le hf h1 q)
    (fun q hq => envCost_eq_zero hf hq.2) (fun i hi => envCost_le hf hN hi)
  refine ⟨ironedRule α f N m, fun s b => ironedRow_mem_Icc α f N (m b) s,
    fun s a b hab => ironedRow_mono hf s (hmono hab),
    fun b => ironedRow_antitone hf hf0 h1 (m b), fun s => ?_, fun b => ?_⟩
  · change ironedRow α f N (m 0) s = 0
    rw [hm0]
    exact ironedRow_zero hf s
  · rw [HFull_ironedRule hf h1 hmem]
    have := hE b
    linarith

/-- **Headline.**  The general certificate property holds: for every multiplier `α ≥ 0`, every
`N` and all nonnegative seller masses `f` with `0 < f 0` and `f s = 0` for `s ≥ N`, with no
regularity assumption, there is a discrete trade rule with values in `[0, 1]`, nondecreasing
in the buyer's index, nonincreasing in the seller's index, with no trade with the buyer of
index `0`, for which every buyer's contribution `HFull f α (1 / 2) N b x` to the Lagrangian at
`β = 1 / 2` is nonnegative. -/
theorem hasGeneralCertificate : HasGeneralCertificate := by
  intro α N f hα hf hf0 hfN
  rcases hα.eq_or_lt with rfl | hα'
  · obtain ⟨x, hx, hb, hs, hxd, hH⟩ := exists_HFull_nonneg_zero hf hf0 hfN
    exact ⟨x, hx, hb, hs, fun s => hxd s 0 (Nat.zero_le s), hH⟩
  · exact exists_HFull_nonneg hα' hf hf0 hfN

/-- **Headline.**  The certificate without regularity: for every multiplier `α ≥ 0` and all
nonnegative, finitely supported seller masses `f` with `0 < f 0`, there is a discrete trade
rule with values in `[0, 1]`, nondecreasing in the buyer's index, nonincreasing in the
seller's index, with no trade when `b ≤ s`, for which every buyer's contribution
`H f α (1 / 2) b x` to the Lagrangian at `β = 1 / 2` is nonnegative.  This is the conclusion of
`Discrete.HasCertificate` without the hypothesis `IsWeaklyRegular α f`. -/
theorem hasCertificate_of_nonneg (hα : 0 ≤ α) (hf : ∀ s, 0 ≤ f s) (hf0 : 0 < f 0)
    (hfin : (Function.support f).Finite) :
    ∃ x : ℕ → ℕ → ℝ, (∀ s b, x s b ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ s, Monotone (x s)) ∧
      (∀ b, Antitone fun s => x s b) ∧ (∀ s b, b ≤ s → x s b = 0) ∧
      ∀ b, 0 ≤ H f α (1 / 2) b x :=
  hasGeneralCertificate_iff.1 hasGeneralCertificate α f hα hf hf0 hfin

end Discrete

end BilateralTrade

end Auctions
