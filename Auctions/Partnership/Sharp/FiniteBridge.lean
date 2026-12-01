/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib
import Auctions.Partnership.Sharp.BridgeEnvelope
import Auctions.Partnership.Sharp.BridgeRule

/-!
# Finite instances and value laws with finite support at equal shares

A finite instance `I` (`Auctions.FinPartnership.Instance`) imposes incentive compatibility and
individual rationality at its types only.  The setting of `Auctions.LawTwoPartner` imposes them at
every value of the two intervals of the laws.  This file compares the two when the laws are the
laws of the two sides of the instance.

* `ValueLaw.exists_instance_of_hasFiniteSupport`: two value laws with finite support are the
  laws of the two sides of a finite instance.
* `FinPartnership.Instance.secondBest_le_of_law`: for such laws, the second best of the instance
  is at most the second best of the laws at equal shares, and the two first bests are equal.

For the second statement, a feasible triple `(y, u₀, u₁)` of the instance is turned into the
extended rule `Instance.bridgeRule` (`Auctions.Partnership.Sharp.BridgeRule`).  Its interim
slopes are nondecreasing step functions, so it is interim monotone; the envelope of each partner
is, between the types, the linear interpolation of the utilities, so the least rent of each
partner is at most the expected utility; hence the budget surplus with the cheapest transfers is
nonnegative, and `LawTwoPartner.gains_mem_feasibleGains_of_surplus_nonneg` gives a mechanism
with the same gains that satisfies the constraints at every value of the two intervals.
-/

open MeasureTheory

namespace Auctions

namespace LawTwoPartner

variable {r : ℝ} {L₀ L₁ : ValueLaw} {y : (Fin 2 → ℝ) → unitInterval}

/-- The least rent of a partner whose law is a finite sum of point masses at the points `v k`
with weights `w k` is at most `∑ k, w k * u k`, when the integral of the interim slope from
every real number to every point `v k` is at most `u k`.

Proof sketch.  Take a worst-off type `m` (`exists_envelope_eq_sInf r L₀ L₁ hy i`).  Unfold
`minRent`; the expected envelope is `∑ k, w k * envelope r L₀ L₁ y i (v k)`
(`ValueLaw.integral_eq_sum_of_law_eq hw hlaw`), and `∑ k, w k = 1`
(`ValueLaw.sum_eq_one_of_law_eq hw hlaw`), so the least rent is
`∑ k, w k * (envelope (v k) - envelope m)` (`Finset.sum_sub_distrib`, `Finset.sum_mul`,
`mul_sub`).  For each `k`, `envelope (v k) - envelope m = ∫ x in m..v k, interimSlope`
(`intervalIntegral.integral_interval_sub_left` with
`Environment.intervalIntegrable_interimSlope hy i`), which is at most `u k` by `hle m k`;
`Finset.sum_le_sum` and `mul_le_mul_of_nonneg_left`. -/
theorem minRent_le_sum_of_law_eq (hy : Measurable y) (i : Fin 2) {N : ℕ} {v w u : Fin N → ℝ}
    (hw : ∀ k, 0 ≤ w k)
    (hlaw : (laws L₀ L₁ i).law = ∑ k, ENNReal.ofReal (w k) • Measure.dirac (v k))
    (hle : ∀ t k, ∫ x in t..v k, (env r L₀ L₁).interimSlope y i x ≤ u k) :
    minRent r L₀ L₁ y i ≤ ∑ k, w k * u k := by
  obtain ⟨t, -, ht⟩ := exists_envelope_eq_sInf r L₀ L₁ hy i
  have hsum := ValueLaw.sum_eq_one_of_law_eq hw hlaw
  unfold minRent
  rw [ValueLaw.integral_eq_sum_of_law_eq hw hlaw, ← ht]
  have hdiff : ∀ k, envelope r L₀ L₁ y i (v k) - envelope r L₀ L₁ y i t =
      ∫ x in t..v k, (env r L₀ L₁).interimSlope y i x := fun k =>
    intervalIntegral.integral_interval_sub_left
      ((env r L₀ L₁).intervalIntegrable_interimSlope hy i _ _)
      ((env r L₀ L₁).intervalIntegrable_interimSlope hy i _ _)
  calc ∑ k, w k * envelope r L₀ L₁ y i (v k) - envelope r L₀ L₁ y i t
      = ∑ k, w k * (envelope r L₀ L₁ y i (v k) - envelope r L₀ L₁ y i t) := by
        rw [Finset.sum_congr rfl fun k _ => mul_sub (w k) _ _, Finset.sum_sub_distrib,
          ← Finset.sum_mul, hsum, one_mul]
    _ ≤ ∑ k, w k * u k := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [hdiff k]
        exact mul_le_mul_of_nonneg_left (hle t k) (hw k)

end LawTwoPartner

namespace FinPartnership

namespace Instance

variable {n m : ℕ} {I : Instance n m} {y : Fin n → Fin m → ℝ} {u₀ : Fin n → ℝ}
  {u₁ : Fin m → ℝ} {L₀ L₁ : ValueLaw}

/-- For a feasible triple, the extended rule has nondecreasing interim slopes on the two
intervals of the laws.

Proof sketch.  For partner `0` the interim slope is the function
`bridgeSlope I.a (I.slope₀ y) u₀` (`funext (interimSlope_bridgeRule_zero h h₁)`), which is
monotone on the real line by `monotone_bridgeSlope I.strictMono_a h.2.2.2.1`
(`Monotone.monotoneOn`); for partner `1`, `interimSlope_bridgeRule_one h h₀` and
`monotone_bridgeSlope I.strictMono_b h.2.2.2.2.1`.  Split the index with `Fin.forall_fin_two`
(or `fin_cases`). -/
theorem isInterimMonotone_bridgeRule (h : I.IsFeasible y u₀ u₁)
    (h₀ : L₀.law = ∑ i, ENNReal.ofReal (I.p i) • Measure.dirac (I.a i))
    (h₁ : L₁.law = ∑ j, ENNReal.ofReal (I.q j) • Measure.dirac (I.b j)) :
    LawTwoPartner.IsInterimMonotone (1 / 2) L₀ L₁ (I.bridgeRule y u₀ u₁) := by
  intro i
  fin_cases i
  · have he : (LawTwoPartner.env (1 / 2) L₀ L₁).interimSlope (I.bridgeRule y u₀ u₁) 0 =
        bridgeSlope I.a (I.slope₀ y) u₀ := funext (interimSlope_bridgeRule_zero h h₁)
    simp only [Fin.zero_eta, he]
    exact (monotone_bridgeSlope I.strictMono_a h.2.2.2.1).monotoneOn _
  · have he : (LawTwoPartner.env (1 / 2) L₀ L₁).interimSlope (I.bridgeRule y u₀ u₁) 1 =
        bridgeSlope I.b (I.slope₁ y) u₁ := funext (interimSlope_bridgeRule_one h h₀)
    simp only [Fin.mk_one, he]
    exact (monotone_bridgeSlope I.strictMono_b h.2.2.2.2.1).monotoneOn _

/-- For a feasible triple, the least rent of partner `0` under the extended rule is at most the
expected utility of partner `0` in the instance.

Proof sketch.  `LawTwoPartner.minRent_le_sum_of_law_eq (I.measurable_bridgeRule y u₀ u₁) 0
(fun i => (I.p_pos i).le) h₀` (the law of partner `0` is `L₀.law` by `rfl`,
`LawTwoPartner.laws_zero`).  The remaining hypothesis: rewrite the integrand with
`interimSlope_bridgeRule_zero h h₁` (`simp_rw`, or `intervalIntegral.integral_congr`) and apply
`integral_bridgeSlope_le I.strictMono_a h.2.2.2.1 h.2.1`. -/
theorem minRent_bridgeRule_zero_le (h : I.IsFeasible y u₀ u₁)
    (h₀ : L₀.law = ∑ i, ENNReal.ofReal (I.p i) • Measure.dirac (I.a i))
    (h₁ : L₁.law = ∑ j, ENNReal.ofReal (I.q j) • Measure.dirac (I.b j)) :
    LawTwoPartner.minRent (1 / 2) L₀ L₁ (I.bridgeRule y u₀ u₁) 0 ≤ ∑ i, I.p i * u₀ i := by
  refine LawTwoPartner.minRent_le_sum_of_law_eq (I.measurable_bridgeRule y u₀ u₁) 0
    (fun i => (I.p_pos i).le) h₀ fun t k => ?_
  simp_rw [interimSlope_bridgeRule_zero h h₁]
  exact integral_bridgeSlope_le I.strictMono_a h.2.2.2.1 h.2.1 t k

/-- For a feasible triple, the least rent of partner `1` under the extended rule is at most the
expected utility of partner `1` in the instance.

Proof sketch.  As `minRent_bridgeRule_zero_le`, with the index `1`, `h₁`
(`LawTwoPartner.laws_one`), `interimSlope_bridgeRule_one h h₀` and
`integral_bridgeSlope_le I.strictMono_b h.2.2.2.2.1 h.2.2.1`. -/
theorem minRent_bridgeRule_one_le (h : I.IsFeasible y u₀ u₁)
    (h₀ : L₀.law = ∑ i, ENNReal.ofReal (I.p i) • Measure.dirac (I.a i))
    (h₁ : L₁.law = ∑ j, ENNReal.ofReal (I.q j) • Measure.dirac (I.b j)) :
    LawTwoPartner.minRent (1 / 2) L₀ L₁ (I.bridgeRule y u₀ u₁) 1 ≤ ∑ j, I.q j * u₁ j := by
  refine LawTwoPartner.minRent_le_sum_of_law_eq (I.measurable_bridgeRule y u₀ u₁) 1
    (fun j => (I.q_pos j).le) h₁ fun t k => ?_
  simp_rw [interimSlope_bridgeRule_one h h₀]
  exact integral_bridgeSlope_le I.strictMono_b h.2.2.2.2.1 h.2.2.1 t k

/-- For a feasible triple, the budget surplus of the extended rule with the cheapest transfers
is nonnegative: the gains are those of the instance, the two least rents are at most the
expected utilities, and the triple satisfies the ex ante budget constraint. -/
theorem surplus_bridgeRule_nonneg (h : I.IsFeasible y u₀ u₁)
    (h₀ : L₀.law = ∑ i, ENNReal.ofReal (I.p i) • Measure.dirac (I.a i))
    (h₁ : L₁.law = ∑ j, ENNReal.ofReal (I.q j) • Measure.dirac (I.b j)) :
    0 ≤ LawTwoPartner.surplus (1 / 2) L₀ L₁ (I.bridgeRule y u₀ u₁) := by
  have hg := gains_bridgeRule h h₀ h₁
  have hr0 := minRent_bridgeRule_zero_le h h₀ h₁
  have hr1 := minRent_bridgeRule_one_le h h₀ h₁
  have hb := h.2.2.2.2.2
  unfold LawTwoPartner.surplus
  linarith

/-- The gains of a feasible triple of a finite instance are the gains of a Bayesian incentive
compatible, interim individually rational, ex post budget balanced mechanism for the laws of
the two sides of the instance at equal shares, whose constraints hold at every value of the two
intervals. -/
theorem gains_mem_feasibleGains_of_law (h : I.IsFeasible y u₀ u₁)
    (h₀ : L₀.law = ∑ i, ENNReal.ofReal (I.p i) • Measure.dirac (I.a i))
    (h₁ : L₁.law = ∑ j, ENNReal.ofReal (I.q j) • Measure.dirac (I.b j)) :
    I.gains y ∈ LawTwoPartner.feasibleGains (1 / 2) L₀ L₁ := by
  rw [← gains_bridgeRule h h₀ h₁]
  exact LawTwoPartner.gains_mem_feasibleGains_of_surplus_nonneg (1 / 2) L₀ L₁
    (I.bridgeRule y u₀ u₁) (I.measurable_bridgeRule y u₀ u₁)
    (isInterimMonotone_bridgeRule h h₀ h₁) (surplus_bridgeRule_nonneg h h₀ h₁)

/-- **Headline.**  Let `I` be a finite instance of the dissolution problem at equal shares and
let `L₀`, `L₁` be value laws that are the laws of the two sides of `I` (the sums of the point
masses `p i` at `a i` and `q j` at `b j`), on arbitrary intervals that carry them.  Then the
second best of `I`, where incentive compatibility and individual rationality are imposed at the
types of the instance only, is at most the second best of `(L₀, L₁)` at equal shares, where
they are imposed at every value of the two intervals; and the first best of `(L₀, L₁)` at
equal shares is the first best of `I`. -/
theorem secondBest_le_of_law (I : Instance n m) (L₀ L₁ : ValueLaw)
    (h₀ : L₀.law = ∑ i, ENNReal.ofReal (I.p i) • Measure.dirac (I.a i))
    (h₁ : L₁.law = ∑ j, ENNReal.ofReal (I.q j) • Measure.dirac (I.b j)) :
    I.secondBest ≤ LawTwoPartner.secondBest (1 / 2) L₀ L₁ ∧
      LawTwoPartner.firstBest (1 / 2) L₀ L₁ = I.fb := by
  refine ⟨csSup_le ⟨0, I.zero_mem_feasibleGains⟩ ?_, I.firstBest_eq_fb h₀ h₁⟩
  rintro g ⟨y, u₀, u₁, h, rfl⟩
  exact LawTwoPartner.le_secondBest_of_mem ⟨by norm_num, by norm_num⟩
    (gains_mem_feasibleGains_of_law h h₀ h₁)

end Instance

end FinPartnership

/-- **Headline.**  Two value laws with finite support are the laws of the two sides of a finite
instance of the dissolution problem: there are strictly increasing values `a`, `b` and positive
probabilities `p`, `q` with sum one such that the first law is the sum of the point masses
`p i` at `a i` and the second law the sum of the point masses `q j` at `b j`. -/
theorem ValueLaw.exists_instance_of_hasFiniteSupport (L₀ L₁ : ValueLaw)
    (h₀ : L₀.HasFiniteSupport) (h₁ : L₁.HasFiniteSupport) :
    ∃ (n m : ℕ) (I : FinPartnership.Instance n m),
      L₀.law = ∑ i, ENNReal.ofReal (I.p i) • Measure.dirac (I.a i) ∧
      L₁.law = ∑ j, ENNReal.ofReal (I.q j) • Measure.dirac (I.b j) := by
  obtain ⟨n, a, p, ha, hp, hp1, -, hL₀⟩ := h₀.exists_strictMono
  obtain ⟨m, b, q, hb, hq, hq1, -, hL₁⟩ := h₁.exists_strictMono
  exact ⟨n, m, ⟨a, b, p, q, ha, hb, hp, hq, hp1, hq1⟩, hL₀, hL₁⟩

/-! ### Sanity checks -/

/-- Sanity check: for two value laws with finite support there is a finite instance with the
same first best and with a second best at most theirs, at equal shares. -/
example (L₀ L₁ : ValueLaw) (h₀ : L₀.HasFiniteSupport) (h₁ : L₁.HasFiniteSupport) :
    ∃ (n m : ℕ) (I : FinPartnership.Instance n m),
      I.secondBest ≤ LawTwoPartner.secondBest (1 / 2) L₀ L₁ ∧
        LawTwoPartner.firstBest (1 / 2) L₀ L₁ = I.fb := by
  obtain ⟨n, m, I, e₀, e₁⟩ := ValueLaw.exists_instance_of_hasFiniteSupport L₀ L₁ h₀ h₁
  exact ⟨n, m, I, I.secondBest_le_of_law L₀ L₁ e₀ e₁⟩

/-- Sanity check: a constant that is valid for every finite instance is valid for every pair of
value laws with finite support at equal shares. -/
example {c : ℝ}
    (hc : ∀ (n m : ℕ) (I : FinPartnership.Instance n m), c * I.fb ≤ I.secondBest)
    (L₀ L₁ : ValueLaw) (h₀ : L₀.HasFiniteSupport) (h₁ : L₁.HasFiniteSupport) :
    c * LawTwoPartner.firstBest (1 / 2) L₀ L₁ ≤ LawTwoPartner.secondBest (1 / 2) L₀ L₁ := by
  obtain ⟨n, m, I, e₀, e₁⟩ := ValueLaw.exists_instance_of_hasFiniteSupport L₀ L₁ h₀ h₁
  obtain ⟨hsb, hfb⟩ := I.secondBest_le_of_law L₀ L₁ e₀ e₁
  rw [hfb]
  exact (hc n m I).trans hsb

end Auctions
