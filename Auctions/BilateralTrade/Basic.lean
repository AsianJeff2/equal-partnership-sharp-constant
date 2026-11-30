/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Mechanism.Envelope
import Auctions.Probability.VirtualType

/-!
# Bilateral trade with continuous types

A seller (agent `0`) owns an indivisible object that a buyer (agent `1`) may acquire.  The
seller's cost `θ 0` has the law of `S : ValueDistribution` on `[S.lo, S.hi]`, the buyer's value
`θ 1` the law of `B` on `[B.lo, B.hi]`, independently.  This is the setting of Myerson and
Satterthwaite, *Efficient mechanisms for bilateral trading* (1983).

The setting is an instance of the library's `Environment`: an alternative is a probability of
trade `x : unitInterval`; trade with probability `x` is worth `-x * t` to a seller of cost `t`
and `x * t` to a buyer of value `t`.  So a *trade rule* is a function
`p : (Fin 2 → ℝ) → unitInterval`, a mechanism is a `Mechanism (BilateralTrade.env S B)` with
`payment i θ` the amount agent `i` pays (the seller's payment is minus what the seller
receives), and incentive compatibility, interim individual rationality and ex post budget
balance are `Mechanism.IsBIC`, `Mechanism.IsIR` and `Mechanism.IsBudgetBalanced`.

## Main definitions

* `BilateralTrade.env S B`: the environment.
* `BilateralTrade.sellerTradeProb S B p s`, `BilateralTrade.buyerTradeProb S B p s`: the interim
  probabilities of trade of a seller, respectively a buyer, who reports `s`.
* `BilateralTrade.gains S B p`: the expected gains from trade `E[(θ 1 - θ 0) * p θ]`.

## Main statements

* `interim_zero`, `interim_one`: interim expectations are one-dimensional integrals.
* `interimSlope_zero`, `interimSlope_one`: the library's interim slopes are minus the seller's
  and plus the buyer's interim probability of trade.
* `integrable_mul_coe`: a measurable weight that is bounded on the type box, times a measurable
  trade rule, is integrable for the prior.
-/

open MeasureTheory Function Set

namespace Auctions

namespace BilateralTrade

variable (S B : ValueDistribution)

/-- The seller's and the buyer's distributions as a family indexed by the agent. -/
def dist : Fin 2 → ValueDistribution :=
  ![S, B]

/-- The sign of an agent's stake in trade: `-1` for the seller, `1` for the buyer. -/
def side : Fin 2 → ℝ :=
  ![-1, 1]

@[simp] theorem side_zero : side 0 = -1 := rfl
@[simp] theorem side_one : side 1 = 1 := rfl

/-- The bilateral trade environment: agent `0` is the seller with cost distribution `S`, agent
`1` the buyer with value distribution `B`, and an alternative is a probability of trade. -/
noncomputable def env : Environment (Fin 2) unitInterval where
  lo i := (dist S B i).lo
  hi i := (dist S B i).hi
  μ i := (dist S B i).law
  isProbabilityMeasure_μ i := (dist S B i).isProbabilityMeasure_law
  μ_Icc i := (dist S B i).law_Icc
  q i x := side i * x
  c _ _ := 0
  measurable_q _ := measurable_const.mul measurable_subtype_coe
  measurable_c _ := measurable_const
  bounded_q i := ⟨1, fun x => by
    fin_cases i <;> simp [side, abs_of_nonneg x.2.1, x.2.2]⟩
  bounded_c _ := ⟨0, fun _ => by simp⟩

@[simp] theorem env_lo_zero : (env S B).lo 0 = S.lo := rfl
@[simp] theorem env_lo_one : (env S B).lo 1 = B.lo := rfl
@[simp] theorem env_hi_zero : (env S B).hi 0 = S.hi := rfl
@[simp] theorem env_hi_one : (env S B).hi 1 = B.hi := rfl
@[simp] theorem env_μ_zero : (env S B).μ 0 = S.law := rfl
@[simp] theorem env_μ_one : (env S B).μ 1 = B.law := rfl
@[simp] theorem env_q_zero (x : unitInterval) : (env S B).q 0 x = -(x : ℝ) := by simp [env, side]
@[simp] theorem env_q_one (x : unitInterval) : (env S B).q 1 x = x := by simp [env, side]
@[simp] theorem env_c (i : Fin 2) (x : unitInterval) : (env S B).c i x = 0 := rfl

theorem typeSet_zero : (env S B).typeSet 0 = Icc S.lo S.hi := rfl

theorem typeSet_one : (env S B).typeSet 1 = Icc B.lo B.hi := rfl

/-- A profile is in the type box when the cost and the value are in their intervals. -/
theorem mem_typeBox_iff {θ : Fin 2 → ℝ} :
    θ ∈ (env S B).typeBox ↔ θ 0 ∈ Icc S.lo S.hi ∧ θ 1 ∈ Icc B.lo B.hi := by
  rw [Environment.mem_typeBox, Fin.forall_fin_two]
  rfl

/-- Trade with probability `x` costs a seller of cost `t` the amount `x * t`. -/
@[simp]
theorem value_zero (x : unitInterval) (t : ℝ) : (env S B).value 0 x t = -(x * t) := by
  simp [Environment.value]

/-- Trade with probability `x` is worth `x * t` to a buyer of value `t`. -/
@[simp]
theorem value_one (x : unitInterval) (t : ℝ) : (env S B).value 1 x t = x * t := by
  simp [Environment.value]

/-- The welfare of trading with probability `x` is `x` times the gains from trade. -/
theorem welfare_eq (x : unitInterval) (θ : Fin 2 → ℝ) :
    (env S B).welfare x θ = (θ 1 - θ 0) * x := by
  simp [Environment.welfare, Fin.sum_univ_two]
  ring

theorem update_zero (θ : Fin 2 → ℝ) (s : ℝ) : update θ 0 s = ![s, θ 1] := by
  ext i; fin_cases i <;> simp

theorem update_one (θ : Fin 2 → ℝ) (s : ℝ) : update θ 1 s = ![θ 0, s] := by
  ext i; fin_cases i <;> simp

/-- Budget balance: the seller receives what the buyer pays. -/
theorem isBudgetBalanced_iff {M : Mechanism (env S B)} :
    M.IsBudgetBalanced ↔ ∀ θ ∈ (env S B).typeBox, M.payment 0 θ + M.payment 1 θ = 0 := by
  simp [Mechanism.IsBudgetBalanced, Fin.sum_univ_two]

/-- For a seller who reports `s`, the interim expectation is an integral over the buyer's
value.

Proof sketch. Unfold `interim`; by `update_zero` the integrand is `h (θ 1)` with
`h v = f ![s, v]`, measurable because `v ↦ ![s, v]` is (`measurable_pi_iff`, `Fin.forall_fin_two`).
`Environment.integral_eval_prior (env S B) 1` finishes (`prior` is `Measure.pi (env S B).μ` by
`rfl`). -/
theorem interim_zero {f : (Fin 2 → ℝ) → ℝ} (hf : Measurable f) (s : ℝ) :
    interim (env S B).μ f 0 s = ∫ v, f ![s, v] ∂B.law := by
  have hm : Measurable fun v : ℝ => f ![s, v] :=
    hf.comp (measurable_pi_iff.2 (Fin.forall_fin_two.2 ⟨measurable_const, measurable_id⟩))
  have h := (env S B).integral_eval_prior 1 hm
  simp only [interim_def, update_zero]
  exact h

/-- For a buyer who reports `s`, the interim expectation is an integral over the seller's
cost.

Proof sketch. As `interim_zero`, with `update_one` and `integral_eval_prior (env S B) 0`. -/
theorem interim_one {f : (Fin 2 → ℝ) → ℝ} (hf : Measurable f) (s : ℝ) :
    interim (env S B).μ f 1 s = ∫ v, f ![v, s] ∂S.law := by
  have hm : Measurable fun v : ℝ => f ![v, s] :=
    hf.comp (measurable_pi_iff.2 (Fin.forall_fin_two.2 ⟨measurable_id, measurable_const⟩))
  have h := (env S B).integral_eval_prior 0 hm
  simp only [interim_def, update_one]
  exact h

section TradeRule

variable (p : (Fin 2 → ℝ) → unitInterval)

/-- The interim probability of trade of a seller who reports `s`: the expectation of `p` over
the buyer's value. -/
noncomputable def sellerTradeProb (s : ℝ) : ℝ :=
  interim (env S B).μ (fun θ => (p θ : ℝ)) 0 s

/-- The interim probability of trade of a buyer who reports `s`: the expectation of `p` over
the seller's cost. -/
noncomputable def buyerTradeProb (s : ℝ) : ℝ :=
  interim (env S B).μ (fun θ => (p θ : ℝ)) 1 s

/-- The expected gains from trade of the trade rule `p`. -/
noncomputable def gains : ℝ :=
  ∫ θ, (θ 1 - θ 0) * (p θ : ℝ) ∂(env S B).prior

/-- The seller's interim slope is minus the interim probability of trade.

Proof sketch. Unfold `Environment.interimSlope` and `sellerTradeProb`; `env_q_zero` under the
integral (`simp only`), then `interim_neg`. -/
theorem interimSlope_zero (s : ℝ) :
    (env S B).interimSlope p 0 s = -sellerTradeProb S B p s := by
  simp only [Environment.interimSlope, sellerTradeProb, env_q_zero]
  exact interim_neg _ _ _ _

/-- The buyer's interim slope is the interim probability of trade. -/
theorem interimSlope_one (s : ℝ) :
    (env S B).interimSlope p 1 s = buyerTradeProb S B p s := by
  simp only [Environment.interimSlope, buyerTradeProb, env_q_one]

/-- An interim expectation of a trade rule lies in `[0, 1]`.  No measurability is needed.

Proof sketch. Nonnegativity is `integral_nonneg` with `(p _).2.1`.  For the upper bound,
`norm_integral_le_of_norm_le_const` with the bound `1` (`abs_of_nonneg`, `(p _).2.2`) and
`probReal_univ`; `Real.norm_eq_abs`, `le_abs_self`. -/
theorem interim_coe_mem_Icc (i : Fin 2) (s : ℝ) :
    interim (env S B).μ (fun θ => (p θ : ℝ)) i s ∈ Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun θ => (p _).2.1, ?_⟩
  rw [interim_def]
  refine le_trans (le_abs_self _) ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1) (Filter.Eventually.of_forall fun θ => ?_)).trans
    (by simp)
  rw [Real.norm_eq_abs, abs_of_nonneg (p _).2.1]
  exact (p _).2.2

theorem sellerTradeProb_nonneg (s : ℝ) : 0 ≤ sellerTradeProb S B p s :=
  (interim_coe_mem_Icc S B p 0 s).1

theorem sellerTradeProb_le_one (s : ℝ) : sellerTradeProb S B p s ≤ 1 :=
  (interim_coe_mem_Icc S B p 0 s).2

theorem buyerTradeProb_nonneg (s : ℝ) : 0 ≤ buyerTradeProb S B p s :=
  (interim_coe_mem_Icc S B p 1 s).1

theorem buyerTradeProb_le_one (s : ℝ) : buyerTradeProb S B p s ≤ 1 :=
  (interim_coe_mem_Icc S B p 1 s).2

variable {p}

theorem measurable_coe_comp (hp : Measurable p) : Measurable fun θ => (p θ : ℝ) :=
  measurable_subtype_coe.comp hp

/-- The seller's interim probability of trade as an integral over the buyer's value. -/
theorem sellerTradeProb_eq_integral (hp : Measurable p) (s : ℝ) :
    sellerTradeProb S B p s = ∫ v, (p ![s, v] : ℝ) ∂B.law :=
  interim_zero S B (measurable_coe_comp hp) s

/-- The buyer's interim probability of trade as an integral over the seller's cost. -/
theorem buyerTradeProb_eq_integral (hp : Measurable p) (s : ℝ) :
    buyerTradeProb S B p s = ∫ v, (p ![v, s] : ℝ) ∂S.law :=
  interim_one S B (measurable_coe_comp hp) s

/-- A measurable weight that is bounded on the type box, times a measurable trade rule, is
integrable for the prior.

Proof sketch. `Environment.integrable_of_abs_le_on_typeBox` with `hg.mul (measurable_coe_comp
hp)` and the bound `C`: `abs_mul`, `abs_of_nonneg (p θ).2.1`, and
`mul_le_of_le_one_right (abs_nonneg _) (p θ).2.2` followed by `hC θ hθ`. -/
theorem integrable_mul_coe {g : (Fin 2 → ℝ) → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ θ ∈ (env S B).typeBox, |g θ| ≤ C) (hp : Measurable p) :
    Integrable (fun θ => g θ * (p θ : ℝ)) (env S B).prior := by
  refine (env S B).integrable_of_abs_le_on_typeBox (hg.mul (measurable_coe_comp hp)) (B := C)
    fun θ hθ => ?_
  rw [abs_mul, abs_of_nonneg (p θ).2.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) (p θ).2.2).trans (hC θ hθ)

/-- The gains from trade are bounded on the type box.

Proof sketch. Take `C = |S.lo| + |S.hi| + |B.lo| + |B.hi|`; by `mem_typeBox_iff` and
`abs_le_max_abs_abs`, `|θ 1 - θ 0| ≤ |θ 1| + |θ 0| ≤ C` (`abs_sub`). -/
theorem exists_abs_sub_le : ∃ C, ∀ θ ∈ (env S B).typeBox, |θ 1 - θ 0| ≤ C := by
  refine ⟨|S.lo| + |S.hi| + |B.lo| + |B.hi|, fun θ hθ => ?_⟩
  obtain ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩⟩ := (mem_typeBox_iff S B).1 hθ
  have a0 : |θ 0| ≤ |S.lo| + |S.hi| := (abs_le_max_abs_abs h0 h0').trans (max_le_add_of_nonneg
    (abs_nonneg _) (abs_nonneg _))
  have a1 : |θ 1| ≤ |B.lo| + |B.hi| := (abs_le_max_abs_abs h1 h1').trans (max_le_add_of_nonneg
    (abs_nonneg _) (abs_nonneg _))
  calc |θ 1 - θ 0| ≤ |θ 1| + |θ 0| := abs_sub _ _
    _ ≤ _ := by linarith

variable (p) in
/-- The expected gains from trade are the expected welfare. -/
theorem gains_eq_integral_welfare :
    gains S B p = ∫ θ, (env S B).welfare (p θ) θ ∂(env S B).prior := by
  simp only [gains, welfare_eq]

/-- Trade rules that agree almost everywhere have the same gains. -/
theorem gains_congr {p p' : (Fin 2 → ℝ) → unitInterval}
    (h : ∀ᵐ θ ∂(env S B).prior, p θ = p' θ) : gains S B p = gains S B p' :=
  integral_congr_ae (h.mono fun θ hθ => by simp only [hθ])

end TradeRule

end BilateralTrade

end Auctions
