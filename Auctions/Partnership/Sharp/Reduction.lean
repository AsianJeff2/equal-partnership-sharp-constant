/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Sharp.Coarsening
import Auctions.Partnership.Sharp.FiniteBridge

/-!
# From finite instances to the worst-case ratio at equal shares

Two models of the dissolution problem at equal shares are compared.

* A finite instance `I` (`Auctions.FinPartnership.Instance`): finitely many types on each side,
  incentive compatibility and individual rationality at the types of the instance only, and an
  ex ante budget.  Its first best is `I.fb` and its second best `I.secondBest`.
* A pair of value laws (`Auctions.LawTwoPartner`): arbitrary probability laws on bounded
  intervals, which are part of the data, with Bayesian incentive compatibility and interim
  individual rationality at every value of the two intervals and ex post budget balance.  The
  worst-case ratio `rho (1 / 2)` is the infimum of
  `secondBest (1 / 2) L₀ L₁ / firstBest (1 / 2) L₀ L₁` over the pairs of laws with positive
  first best.

The main statement, `LawTwoPartner.le_rho_half_of_forall_instance`: a constant `c ∈ [0, 1]` with
`c * I.fb ≤ I.secondBest` for every finite instance `I` satisfies `c ≤ rho (1 / 2)`.

The steps:

* `LawTwoPartner.mul_firstBest_le_secondBest_of_forall_instance_of_hasFiniteSupport`: the bound
  passes from finite instances to pairs of laws with finite support, because such a pair is the
  pair of laws of the two sides of a finite instance with the same first best, whose second best
  is at most that of the laws (`Auctions.Partnership.Sharp.FiniteBridge`);
* the bound passes from pairs of laws with finite support to all pairs of laws
  (`Auctions.Partnership.Sharp.Coarsening`).  The main statement uses
  `LawTwoPartner.mul_firstBest_le_secondBest_of_forall_finiteSupport`, stated for `c ∈ [0, 1]`;
  `LawTwoPartner.mul_firstBest_le_secondBest_of_forall_instance` is this step for every real
  `c`, and the ratio form uses it;
* `LawTwoPartner.le_rho`: a bound for all pairs of laws is a lower bound for `rho (1 / 2)`.

The hypothesis is in product form.  For an instance with `I.fb = 0` it reads `0 ≤ I.secondBest`,
which always holds, and pairs of laws with first best `0` do not enter `rho`; so no quotient with
denominator `0` occurs.  `FinPartnership.Instance.mul_fb_le_secondBest_iff` restates the product
form as a bound on the ratio `I.secondBest / I.fb` of the instances with `0 < I.fb`, and
`LawTwoPartner.le_rho_half_of_forall_instance_ratio` and
`LawTwoPartner.exists_instance_ratio_lt_of_rho_half_lt` are the main statement in that form, for
every real `c`.

This file does not prove the hypothesis `c * I.fb ≤ I.secondBest` for all finite instances `I`
for any `c > 0`: the checks at the end apply the main statement with `c = 0`, and show that for
one instance with positive first best the hypothesis holds exactly when `c ≤ 1`.
-/

open Set

namespace Auctions

namespace FinPartnership

namespace Instance

variable {n m : ℕ} (I : Instance n m)

/-- The first best of a finite instance is nonnegative. -/
theorem fb_nonneg : 0 ≤ I.fb :=
  I.secondBest_nonneg.trans I.secondBest_le_fb

/-- For a finite instance, the bound `c * I.fb ≤ I.secondBest` says that `c` is at most the ratio
`I.secondBest / I.fb` when the first best is positive, and says nothing when the first best is
`0` (then it reads `0 ≤ I.secondBest`, which always holds). -/
theorem mul_fb_le_secondBest_iff {c : ℝ} :
    c * I.fb ≤ I.secondBest ↔ (0 < I.fb → c ≤ I.secondBest / I.fb) := by
  refine ⟨fun h hF => (le_div_iff₀ hF).2 h, fun h => ?_⟩
  rcases I.fb_nonneg.eq_or_lt with h0 | hF
  · rw [← h0, mul_zero]
    exact I.secondBest_nonneg
  · exact (le_div_iff₀ hF).1 (h hF)

end Instance

end FinPartnership

namespace LawTwoPartner

/-- From finite instances to pairs of laws with finite support, at equal shares.  Let `c` be a
real number with `c * I.fb ≤ I.secondBest` for every finite instance `I`.  Then
`c * firstBest (1 / 2) L₀ L₁ ≤ secondBest (1 / 2) L₀ L₁` for every pair of value laws with finite
support.

Proof.  The two laws are the laws of the two sides of a finite instance `I`
(`ValueLaw.exists_instance_of_hasFiniteSupport`); the first best of the laws is `I.fb` and
`I.secondBest` is at most the second best of the laws
(`FinPartnership.Instance.secondBest_le_of_law`). -/
theorem mul_firstBest_le_secondBest_of_forall_instance_of_hasFiniteSupport {c : ℝ}
    (h : ∀ (n m : ℕ) (I : FinPartnership.Instance n m), c * I.fb ≤ I.secondBest)
    (L₀ L₁ : ValueLaw) (h₀ : L₀.HasFiniteSupport) (h₁ : L₁.HasFiniteSupport) :
    c * firstBest (1 / 2) L₀ L₁ ≤ secondBest (1 / 2) L₀ L₁ := by
  obtain ⟨n, m, I, e₀, e₁⟩ := ValueLaw.exists_instance_of_hasFiniteSupport L₀ L₁ h₀ h₁
  obtain ⟨hsb, hfb⟩ := I.secondBest_le_of_law L₀ L₁ e₀ e₁
  rw [hfb]
  exact (h n m I).trans hsb

/-- From finite instances to all pairs of value laws, at equal shares.  Let `c` be a real number
with `c * I.fb ≤ I.secondBest` for every finite instance `I`.  Then
`c * firstBest (1 / 2) L₀ L₁ ≤ secondBest (1 / 2) L₀ L₁` for every pair of value laws.

Proof.  For `c ≥ 0`, the bound holds for the pairs of laws with finite support
(`mul_firstBest_le_secondBest_of_forall_instance_of_hasFiniteSupport`), hence for all pairs
(`mul_firstBest_le_secondBest_of_forall_finiteSupport_of_mem_Ioo` at `r = 1 / 2`).  For `c ≤ 0`,
`c * firstBest ≤ 0 ≤ secondBest` (`firstBest_nonneg`, `secondBest_nonneg`). -/
theorem mul_firstBest_le_secondBest_of_forall_instance {c : ℝ}
    (h : ∀ (n m : ℕ) (I : FinPartnership.Instance n m), c * I.fb ≤ I.secondBest)
    (L₀ L₁ : ValueLaw) :
    c * firstBest (1 / 2) L₀ L₁ ≤ secondBest (1 / 2) L₀ L₁ := by
  have hr : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rcases le_total 0 c with hc | hc
  · exact mul_firstBest_le_secondBest_of_forall_finiteSupport_of_mem_Ioo
      ⟨by norm_num, by norm_num⟩ hc
      (mul_firstBest_le_secondBest_of_forall_instance_of_hasFiniteSupport h) L₀ L₁
  · exact (mul_nonpos_of_nonpos_of_nonneg hc (firstBest_nonneg L₀ L₁ hr)).trans
      (secondBest_nonneg L₀ L₁ hr)

/-- **Headline.**  The reduction to finite instances at equal shares.  Let `c ∈ [0, 1]`.  If
`c * I.fb ≤ I.secondBest` for every finite instance `I` (every number of types on each side),
then `c ≤ rho (1 / 2)`.

In a finite instance, incentive compatibility and individual rationality are imposed at the
types of the instance only, and the budget is ex ante.  `rho (1 / 2)` is the infimum of
`secondBest (1 / 2) L₀ L₁ / firstBest (1 / 2) L₀ L₁` over the pairs of value laws with positive
first best; a value law is a probability law on `ℝ` that gives mass one to a bounded interval,
which is part of the data, and the mechanisms behind `secondBest` are Bayesian incentive
compatible and interim individually rational at every value of the two intervals and ex post
budget balanced.  By `le_rho_iff`, the conclusion is equivalent to
`c * firstBest (1 / 2) L₀ L₁ ≤ secondBest (1 / 2) L₀ L₁` for all pairs of value laws
(`mul_firstBest_le_secondBest_of_forall_instance`).

For an instance with `I.fb = 0` the hypothesis reads `0 ≤ I.secondBest`, which always holds, and
pairs of laws with first best `0` do not enter `rho`.  The hypothesis `c ∈ [0, 1]` is not needed
for the conclusion: `mul_firstBest_le_secondBest_of_forall_instance` and
`le_rho_half_of_forall_instance_ratio` are stated for every real `c`. -/
theorem le_rho_half_of_forall_instance {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (h : ∀ (n m : ℕ) (I : FinPartnership.Instance n m), c * I.fb ≤ I.secondBest) :
    c ≤ rho (1 / 2) :=
  le_rho (mul_firstBest_le_secondBest_of_forall_finiteSupport hc
    (mul_firstBest_le_secondBest_of_forall_instance_of_hasFiniteSupport h))

/-- The reduction to finite instances at equal shares, in ratio form and for every real `c`.  If
`c ≤ I.secondBest / I.fb` for every finite instance `I` with positive first best, then
`c ≤ rho (1 / 2)`: the worst-case ratio over all pairs of value laws, with the constraints at
every value of the two intervals, is at least every lower bound of the ratios of the finite
instances, with the constraints at the types only. -/
theorem le_rho_half_of_forall_instance_ratio {c : ℝ}
    (h : ∀ (n m : ℕ) (I : FinPartnership.Instance n m), 0 < I.fb → c ≤ I.secondBest / I.fb) :
    c ≤ rho (1 / 2) :=
  le_rho (mul_firstBest_le_secondBest_of_forall_instance fun n m I =>
    I.mul_fb_le_secondBest_iff.2 (h n m I))

/-- For every `c` above the worst-case ratio `rho (1 / 2)` there is a finite instance with
positive first best whose ratio `I.secondBest / I.fb` is below `c`.

Proof.  Otherwise `c ≤ I.secondBest / I.fb` for every instance with positive first best, and
`le_rho_half_of_forall_instance_ratio` gives `c ≤ rho (1 / 2)`. -/
theorem exists_instance_ratio_lt_of_rho_half_lt {c : ℝ} (hc : rho (1 / 2) < c) :
    ∃ (n m : ℕ) (I : FinPartnership.Instance n m), 0 < I.fb ∧ I.secondBest / I.fb < c := by
  by_contra hne
  refine hc.not_ge (le_rho_half_of_forall_instance_ratio fun n m I hF => ?_)
  by_contra hlt
  exact hne ⟨n, m, I, hF, not_le.1 hlt⟩

/-! ### Sanity checks -/

/-- Sanity check: `rho (1 / 2)` is the infimum of the set of ratios, which contains the ratio of
a pair of laws only when its first best is positive. -/
example : rho (1 / 2) = sInf {x | ∃ L₀ L₁ : ValueLaw,
    0 < firstBest (1 / 2) L₀ L₁ ∧ secondBest (1 / 2) L₀ L₁ / firstBest (1 / 2) L₀ L₁ = x} :=
  rfl

/-- Sanity check: the hypothesis of the reduction holds with `c = 0`, and the conclusion is then
`0 ≤ rho (1 / 2)`. -/
example : (0 : ℝ) ≤ rho (1 / 2) :=
  le_rho_half_of_forall_instance ⟨le_rfl, zero_le_one⟩ fun n m I => by
    rw [zero_mul]
    exact I.secondBest_nonneg

/-- Sanity check: for an instance with first best `0`, the hypothesis of the reduction holds for
every real `c`. -/
example {n m : ℕ} (I : FinPartnership.Instance n m) (h0 : I.fb = 0) (c : ℝ) :
    c * I.fb ≤ I.secondBest :=
  I.mul_fb_le_secondBest_iff.2 fun hF => absurd h0 hF.ne'

/-- Sanity check: the instance with one type on each side, values `0` and `1`, has first best
`1 / 2`. -/
example : (⟨fun _ => 0, fun _ => 1, fun _ => 1, fun _ => 1, Subsingleton.strictMono _,
    Subsingleton.strictMono _, fun _ => one_pos, fun _ => one_pos, by simp, by simp⟩ :
    FinPartnership.Instance 1 1).fb = 1 / 2 := by
  simp [FinPartnership.Instance.fb]

/-- Sanity check: there is an instance `I` with one type on each side, values `0` and `1`, with
first best `1 / 2` and second best `1 / 2` (the rule that gives the whole asset to the partner
with value `1` is feasible with utilities `0`), and for this instance the bound
`c * I.fb ≤ I.secondBest` holds exactly when `c ≤ 1`. -/
example : ∃ I : FinPartnership.Instance 1 1, (I.a = fun _ => 0) ∧ (I.b = fun _ => 1) ∧
    I.fb = 1 / 2 ∧ I.secondBest = 1 / 2 ∧ ∀ c : ℝ, c * I.fb ≤ I.secondBest ↔ c ≤ 1 := by
  let I : FinPartnership.Instance 1 1 :=
    ⟨fun _ => 0, fun _ => 1, fun _ => 1, fun _ => 1, Subsingleton.strictMono _,
      Subsingleton.strictMono _, fun _ => one_pos, fun _ => one_pos, by simp, by simp⟩
  have hfb : I.fb = 1 / 2 := by simp [FinPartnership.Instance.fb, I]
  have hsb : I.secondBest = 1 / 2 := by
    refine le_antisymm (I.secondBest_le_fb.trans_eq hfb) ?_
    refine le_csSup I.bddAbove_feasibleGains ⟨fun _ _ => 0, fun _ => 0, fun _ => 0, ?_, ?_⟩
    · refine ⟨fun _ _ => ⟨le_rfl, zero_le_one⟩, fun _ => le_rfl, fun _ => le_rfl, ?_, ?_, ?_⟩
      · intro i i'
        simp [Subsingleton.elim i i']
      · intro j j'
        simp [Subsingleton.elim j j']
      · simp [FinPartnership.Instance.gains, I]
    · simp [FinPartnership.Instance.gains, I]
  refine ⟨I, rfl, rfl, hfb, hsb, fun c => ?_⟩
  rw [hfb, hsb]
  constructor <;> intro h <;> linarith

/-- Sanity check: a constant that satisfies the hypothesis of the reduction is at most `1`, so
the upper half of `c ∈ [0, 1]` follows from the hypothesis on the instances. -/
example {c : ℝ}
    (h : ∀ (n m : ℕ) (I : FinPartnership.Instance n m), c * I.fb ≤ I.secondBest) : c ≤ 1 :=
  (le_rho (mul_firstBest_le_secondBest_of_forall_instance h)).trans
    (rho_le_one ⟨by norm_num, by norm_num⟩)

/-- Sanity check: under the hypotheses of the reduction, the bound holds for every pair of value
laws, which is the conclusion `c ≤ rho (1 / 2)` read through `le_rho_iff`. -/
example {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (h : ∀ (n m : ℕ) (I : FinPartnership.Instance n m), c * I.fb ≤ I.secondBest)
    (L₀ L₁ : ValueLaw) : c * firstBest (1 / 2) L₀ L₁ ≤ secondBest (1 / 2) L₀ L₁ :=
  (le_rho_iff ⟨by norm_num, by norm_num⟩).1 (le_rho_half_of_forall_instance hc h) L₀ L₁

end LawTwoPartner

end Auctions
