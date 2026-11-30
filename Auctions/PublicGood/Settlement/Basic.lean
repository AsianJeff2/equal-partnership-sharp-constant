/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Probability.ReflectLaw
import Auctions.PublicGood.Basic

/-!
# The settlement of pollution claims

The model of Rob, *Pollution claim settlements under private information* (1989, Sections 2
and 3).  A firm earns the profit `R` if it operates a plant.  Operating inflicts the damage
`x i` on resident `i : ι`; the damages are independent, that of resident `i` with the law of
`G i : ValueDistribution` on `[(G i).lo, (G i).hi]` (Rob's `D_i = [x̲_i, x̄_i]`).  A mechanism
operates the plant with probability `p x ∈ [0, 1]` at the reported profile `x` and pays the
compensation `c i x` to resident `i`, whose utility is `c i x - p x * x i` (Rob's (2.12)).

This is an instance of the library's `Environment`: an alternative is a probability
`p : unitInterval` of operating, worth `-p * t` to a resident whose damage is `t`.  A
settlement mechanism is `S : Mechanism (Settlement.env G)`: `S.alloc` is Rob's `p`, the
compensation is `Settlement.compensation S i x = -S.payment i x`, and `S.IsBIC`, `S.IsIR` are
literally Rob's incentive compatibility (2.13) and individual rationality (2.14), at every
damage of the interval.  The firm's expected profit `E[p R - ∑ c i]`, Rob's objective (3.1), is
`Settlement.expectedProfit S R`.  Rob imposes no budget constraint on the firm; the theorems of
`Auctions.PublicGood.Settlement.Bound` assume `0 ≤ expectedProfit S R`, which holds at his
optimum because the firm can choose inaction (p. 318).

The change of sign `θ = -x` turns the settlement problem into a public-good problem: the
values `-x i` have the reflected distributions `(G i).reflect 0`, the payments are minus the
compensations and the cost is `-R`.  `Settlement.toPublicGood` is that translation, and the
lemmas after it show that it preserves incentive compatibility, individual rationality and the
probability of operating, and turns a nonnegative expected profit into
`PublicGood.CoversCost _ (-R)`.

Rob's densities are continuously differentiable distribution functions on bounded intervals;
here densities are continuous and positive on the closed interval, so his family `F x = x ^ θ`
is covered only for `θ = 1`.

## Main definitions

* `Settlement.env G`: the environment.
* `Settlement.compensation S i x`, `Settlement.expectedCompensation S i`.
* `Settlement.buildProb G p`: the probability `E[p x]` that the plant operates.
* `Settlement.expectedProfit S R`: the firm's expected profit.
* `Settlement.nullMechanism G`: inaction.
* `Settlement.toPublicGood S`: the public-good mechanism of a settlement mechanism.

## Main statements

* `utility_eq`: the resident's utility is `c i x - p x * x i`.
* `toPublicGood_interimUtility`, `isBIC_toPublicGood`, `isIR_toPublicGood`,
  `provisionProb_toPublicGood`, `coversCost_toPublicGood_iff`: the translation.
-/

open MeasureTheory Function Set

namespace Auctions

namespace Settlement

variable {ι : Type*} (G : ι → ValueDistribution)

/-- The settlement environment: resident `i` suffers a damage with distribution `G i` if the
plant operates, and an alternative is a probability of operating. -/
noncomputable def env : Environment ι unitInterval where
  lo i := (G i).lo
  hi i := (G i).hi
  μ i := (G i).law
  isProbabilityMeasure_μ i := (G i).isProbabilityMeasure_law
  μ_Icc i := (G i).law_Icc
  q _ x := -(x : ℝ)
  c _ _ := 0
  measurable_q _ := measurable_subtype_coe.neg
  measurable_c _ := measurable_const
  bounded_q _ := ⟨1, fun x => by rw [abs_neg, abs_of_nonneg x.2.1]; exact x.2.2⟩
  bounded_c _ := ⟨0, fun _ => by simp⟩

@[simp] theorem env_lo (i : ι) : (env G).lo i = (G i).lo := rfl
@[simp] theorem env_hi (i : ι) : (env G).hi i = (G i).hi := rfl
@[simp] theorem env_μ (i : ι) : (env G).μ i = (G i).law := rfl
@[simp] theorem env_q (i : ι) (x : unitInterval) : (env G).q i x = -(x : ℝ) := rfl
@[simp] theorem env_c (i : ι) (x : unitInterval) : (env G).c i x = 0 := rfl

theorem typeSet_eq (i : ι) : (env G).typeSet i = Icc (G i).lo (G i).hi := rfl

/-- A profile is in the type box when every damage is in its interval. -/
theorem mem_typeBox_iff {x : ι → ℝ} :
    x ∈ (env G).typeBox ↔ ∀ i, x i ∈ Icc (G i).lo (G i).hi :=
  Environment.mem_typeBox

/-- Operating with probability `p` costs a resident with damage `t` the amount `p * t`. -/
theorem value_eq (i : ι) (p : unitInterval) (t : ℝ) : (env G).value i p t = -(p * t) := by
  simp [Environment.value]

section Fintype

variable [Fintype ι]

/-- Damages are independent: the prior is the product of the laws. -/
theorem prior_eq : (env G).prior = Measure.pi fun i => (G i).law := rfl

/-- The ex ante probability that the plant operates under the rule `p`. -/
noncomputable def buildProb (p : (ι → ℝ) → unitInterval) : ℝ :=
  ∫ x, (p x : ℝ) ∂(env G).prior

theorem buildProb_def (p : (ι → ℝ) → unitInterval) :
    buildProb G p = ∫ x, (p x : ℝ) ∂(env G).prior :=
  rfl

variable (p : (ι → ℝ) → unitInterval)

/-- No measurability is needed. -/
theorem buildProb_nonneg : 0 ≤ buildProb G p :=
  integral_nonneg fun x => (p x).2.1

/-- The probability of operating is at most one.  No measurability is needed. -/
theorem buildProb_le_one : buildProb G p ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := (env G).prior) (C := 1)
    (f := fun x => (p x : ℝ))
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (p x).2.1]; exact (p x).2.2)
  rw [probReal_univ, one_mul, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

@[simp]
theorem buildProb_const (a : unitInterval) : buildProb G (fun _ => a) = a := by
  simp [buildProb]

variable {p}

/-- A measurable operating rule is integrable for the prior. -/
theorem integrable_coe (hp : Measurable p) : Integrable (fun x => (p x : ℝ)) (env G).prior :=
  (env G).integrable_of_abs_le_on_typeBox (measurable_subtype_coe.comp hp) (B := 1) fun x _ => by
    rw [abs_of_nonneg (p x).2.1]; exact (p x).2.2

/-- A measurable operating rule times a measurable weight that is bounded on the type box is
integrable for the prior. -/
theorem integrable_coe_mul (hp : Measurable p) {g : (ι → ℝ) → ℝ} (hg : Measurable g) {B : ℝ}
    (hB : ∀ x ∈ (env G).typeBox, |g x| ≤ B) :
    Integrable (fun x => (p x : ℝ) * g x) (env G).prior :=
  (env G).integrable_of_abs_le_on_typeBox ((measurable_subtype_coe.comp hp).mul hg) fun x hx => by
    rw [abs_mul, abs_of_nonneg (p x).2.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (p x).2.2).trans (hB x hx)

end Fintype

section Mechanism

variable {G} [Fintype ι] [DecidableEq ι]

/-- The compensation paid to resident `i` at the reported profile `x`: minus the payment of
the library's `Mechanism`.  This is Rob's `c_i(x)`. -/
def compensation (S : Mechanism (env G)) (i : ι) (x : ι → ℝ) : ℝ :=
  -S.payment i x

/-- The expected compensation of resident `i`. -/
noncomputable def expectedCompensation (S : Mechanism (env G)) (i : ι) : ℝ :=
  ∫ x, compensation S i x ∂(env G).prior

/-- The firm's expected profit when operating is worth `R`: `E[p x * R - ∑ i, c i x]`, Rob's
objective (3.1). -/
noncomputable def expectedProfit (S : Mechanism (env G)) (R : ℝ) : ℝ :=
  R * buildProb G S.alloc - ∑ i, expectedCompensation S i

variable (S : Mechanism (env G))

/-- The utility of a resident with damage `t` is the compensation minus the expected damage
(Rob's (2.12), before the expectation over the other residents). -/
theorem utility_eq (i : ι) (t : ℝ) (x : ι → ℝ) :
    S.utility i t x = compensation S i x - S.alloc x * t := by
  simp [Mechanism.utility, Environment.value, compensation]
  ring

theorem expectedCompensation_eq_neg (i : ι) :
    expectedCompensation S i = -S.expectedPayment i := by
  simp [expectedCompensation, compensation, Mechanism.expectedPayment, integral_neg]

/-- The expected profit in terms of the payments of the library's `Mechanism`. -/
theorem expectedProfit_eq (R : ℝ) :
    expectedProfit S R = R * buildProb G S.alloc + ∑ i, S.expectedPayment i := by
  simp [expectedProfit, expectedCompensation_eq_neg]

/-- The expected profit is the expectation of the realized profit `p x * R - ∑ i, c i x`.

Proof sketch. Unfold `expectedProfit`, `expectedCompensation` and `buildProb`; the right side
splits by `integral_sub` (`(integrable_coe G S.measurable_alloc).mul_const R`,
`integrable_finsetSum` with `(S.integrable_payment i).neg`), `integral_mul_const`,
`integral_finsetSum` and `mul_comm`. -/
theorem expectedProfit_eq_integral (R : ℝ) :
    expectedProfit S R =
      ∫ x, ((S.alloc x : ℝ) * R - ∑ i, compensation S i x) ∂(env G).prior := by
  have hc : ∀ i ∈ Finset.univ, Integrable (compensation S i) (env G).prior :=
    fun i _ => (S.integrable_payment i).neg
  rw [integral_sub ((integrable_coe G S.measurable_alloc).mul_const R)
    (integrable_finsetSum _ hc), integral_mul_const, integral_finsetSum _ hc]
  simp only [expectedProfit, expectedCompensation, buildProb, mul_comm]

/-- Individual rationality is Rob's (2.14): every damage of the interval expects a
nonnegative payoff. -/
example : S.IsIR ↔ ∀ i, ∀ t ∈ Icc (G i).lo (G i).hi, 0 ≤ S.truthfulUtility i t :=
  Iff.rfl

/-- Incentive compatibility is Rob's (2.13): at every damage `t` of the interval, no report
`s` of the interval does better than the truth. -/
example : S.IsBIC ↔ ∀ i, ∀ t ∈ Icc (G i).lo (G i).hi, ∀ s ∈ Icc (G i).lo (G i).hi,
    S.interimUtility i t s ≤ S.truthfulUtility i t :=
  Iff.rfl

end Mechanism

section Null

variable [Fintype ι] [DecidableEq ι]

/-- Inaction: the plant never operates and nobody is compensated. -/
noncomputable def nullMechanism : Mechanism (env G) :=
  Mechanism.ofBounded (fun _ => 0) (fun _ _ => 0) measurable_const (fun _ => measurable_const)
    fun _ => ⟨0, fun _ _ => by simp⟩

@[simp] theorem alloc_nullMechanism (x : ι → ℝ) : (nullMechanism G).alloc x = 0 := rfl

@[simp] theorem payment_nullMechanism (i : ι) (x : ι → ℝ) :
    (nullMechanism G).payment i x = 0 := rfl

@[simp]
theorem buildProb_nullMechanism : buildProb G (nullMechanism G).alloc = 0 := by
  simp [buildProb, nullMechanism, Mechanism.ofBounded]

/-- Under inaction the firm's expected profit is zero.

Proof sketch. `expectedProfit_eq`, `buildProb_nullMechanism`, and each
`Mechanism.expectedPayment` is the integral of `0` (`payment_nullMechanism`, `integral_zero`,
`Finset.sum_const_zero`). -/
@[simp]
theorem expectedProfit_nullMechanism (R : ℝ) : expectedProfit (nullMechanism G) R = 0 := by
  simp [expectedProfit_eq, Mechanism.expectedPayment]

/-- Under inaction every resident's interim utility is zero.

Proof sketch. Unfold `Mechanism.interimUtility` and `interim`; the integrand
`(nullMechanism G).utility i t _` is `0` by `utility_eq`, `compensation`,
`payment_nullMechanism`, `alloc_nullMechanism` and `Set.Icc.coe_zero`, so `integral_zero`
(or `simp`), as in `PublicGood.interimUtility_constantMechanism`. -/
theorem interimUtility_nullMechanism (i : ι) (t s : ℝ) :
    (nullMechanism G).interimUtility i t s = 0 := by
  have h : (nullMechanism G).utility i t = fun _ => 0 := by
    ext x
    simp [utility_eq, compensation]
  rw [Mechanism.interimUtility, h, interim_const]

/-- Proof sketch. Both sides of the inequality are `0` by `interimUtility_nullMechanism`
(`Mechanism.truthfulUtility` is `interimUtility i t t`). -/
theorem isBIC_nullMechanism : (nullMechanism G).IsBIC := fun i t _ s _ => by
  simp [Mechanism.truthfulUtility, interimUtility_nullMechanism]

/-- Proof sketch. `Mechanism.truthfulUtility` is `interimUtility i t t`, which is `0` by
`interimUtility_nullMechanism`. -/
theorem isIR_nullMechanism : (nullMechanism G).IsIR := fun i t _ => by
  simp [Mechanism.truthfulUtility, interimUtility_nullMechanism]

/-- **The hypotheses of the settlement theorems are satisfiable**: inaction is incentive
compatible and individually rational, and the firm's expected profit is zero. -/
theorem exists_isBIC_isIR_expectedProfit_nonneg (R : ℝ) :
    ∃ S : Mechanism (env G), S.IsBIC ∧ S.IsIR ∧ 0 ≤ expectedProfit S R :=
  ⟨nullMechanism G, isBIC_nullMechanism G, isIR_nullMechanism G,
    (expectedProfit_nullMechanism G R).ge⟩

end Null

section Bridge

variable {G} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Minus the damages are values with the reflected distributions: the prior of the
public-good environment is the image of the prior of the settlement environment under
`x ↦ -x`. -/
theorem prior_reflect :
    (PublicGood.env fun i => (G i).reflect 0).prior =
      (env G).prior.map (MeasurableEquiv.neg (ι → ℝ)) :=
  pi_law_reflect G

omit [Fintype ι] in
theorem neg_update (θ : ι → ℝ) (i : ι) (s : ℝ) : -(update θ i s) = update (-θ) i (-s) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

omit [Fintype ι] [DecidableEq ι] in
/-- Minus a value of the reflected interval is a damage of the interval. -/
theorem neg_mem_typeSet {i : ι} {s : ℝ}
    (hs : s ∈ (PublicGood.env fun i => (G i).reflect 0).typeSet i) : -s ∈ (env G).typeSet i := by
  have h1 : ((G i).reflect 0).lo ≤ s := hs.1
  have h2 : s ≤ ((G i).reflect 0).hi := hs.2
  simp only [ValueDistribution.reflect_lo, ValueDistribution.reflect_hi] at h1 h2
  exact ⟨by show (G i).lo ≤ -s; linarith, by show -s ≤ (G i).hi; linarith⟩

/-- The public-good mechanism of a settlement mechanism, by the change of sign `θ = -x`: the
good is "the plant operates", agent `i` has the value `θ i = -x i` for it, and pays minus the
compensation. -/
noncomputable def toPublicGood (S : Mechanism (env G)) :
    Mechanism (PublicGood.env fun i => (G i).reflect 0) where
  alloc θ := S.alloc (-θ)
  payment i θ := S.payment i (-θ)
  measurable_alloc := S.measurable_alloc.comp measurable_neg
  measurable_payment i := (S.measurable_payment i).comp measurable_neg
  integrable_payment i := by
    rw [prior_reflect]
    refine (integrable_map_equiv _ _).2 ?_
    simpa [Function.comp_def] using S.integrable_payment i
  integrable_payment_update i s hs := by
    rw [prior_reflect]
    refine (integrable_map_equiv _ _).2 ?_
    simpa [Function.comp_def, neg_update] using
      S.integrable_payment_update i (-s) (neg_mem_typeSet hs)

variable (S : Mechanism (env G))

@[simp] theorem alloc_toPublicGood (θ : ι → ℝ) : (toPublicGood S).alloc θ = S.alloc (-θ) := rfl

@[simp] theorem payment_toPublicGood (i : ι) (θ : ι → ℝ) :
    (toPublicGood S).payment i θ = S.payment i (-θ) := rfl

/-- The interim utilities correspond under the change of sign.

Proof sketch. Unfold `Mechanism.interimUtility` and `interim`, rewrite the product of the
reflected laws with `prior_reflect` and change variables with `integral_map_equiv`; the
integrands agree by `neg_update` and `Environment.value`. -/
theorem toPublicGood_interimUtility (i : ι) (t s : ℝ) :
    (toPublicGood S).interimUtility i t s = S.interimUtility i (-t) (-s) := by
  simp only [Mechanism.interimUtility, interim]
  have h := prior_reflect (G := G)
  simp only [Environment.prior] at h
  rw [h, integral_map_equiv]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [Mechanism.utility, toPublicGood, neg_update, Environment.value, env, PublicGood.env]

theorem toPublicGood_truthfulUtility (i : ι) (t : ℝ) :
    (toPublicGood S).truthfulUtility i t = S.truthfulUtility i (-t) :=
  toPublicGood_interimUtility S i t t

variable {S}

/-- Incentive compatibility is preserved by the change of sign. -/
theorem isBIC_toPublicGood (h : S.IsBIC) : (toPublicGood S).IsBIC := fun i t ht s hs => by
  rw [toPublicGood_interimUtility, toPublicGood_truthfulUtility]
  exact h i (-t) (neg_mem_typeSet ht) (-s) (neg_mem_typeSet hs)

/-- Individual rationality is preserved by the change of sign. -/
theorem isIR_toPublicGood (h : S.IsIR) : (toPublicGood S).IsIR := fun i t ht => by
  rw [toPublicGood_truthfulUtility]
  exact h i (-t) (neg_mem_typeSet ht)

variable (S)

/-- The probability of provision of the translated mechanism is the probability that the
plant operates.

Proof sketch. `PublicGood.provisionProb_def`, `prior_reflect`, `integral_map_equiv`; the
integrand is `(S.alloc (-x) : ℝ)` at the point `-x`, that is `S.alloc x` (`neg_neg`; the
coercion of `MeasurableEquiv.neg` is `Neg.neg` by `rfl`). -/
theorem provisionProb_toPublicGood :
    PublicGood.provisionProb (fun i => (G i).reflect 0) (toPublicGood S).alloc =
      buildProb G S.alloc := by
  rw [PublicGood.provisionProb_def, prior_reflect, integral_map_equiv]
  simp [buildProb]

/-- Expected payments are unchanged by the change of sign.

Proof sketch. Unfold `Mechanism.expectedPayment`, then `prior_reflect`, `integral_map_equiv`
and `neg_neg`, as in `provisionProb_toPublicGood`. -/
theorem expectedPayment_toPublicGood (i : ι) :
    (toPublicGood S).expectedPayment i = S.expectedPayment i := by
  rw [Mechanism.expectedPayment, prior_reflect, integral_map_equiv]
  simp [Mechanism.expectedPayment]

/-- The firm's expected profit is nonnegative if and only if the translated mechanism covers
the cost `-R`: `-R * E[p] ≤ ∑ i, E[t i]` says `∑ i, E[c i] ≤ R * E[p]`.

Proof sketch. `PublicGood.coversCost_iff`, `provisionProb_toPublicGood`,
`expectedPayment_toPublicGood` (under the sum, `simp only`) and `expectedProfit_eq`; the two
inequalities differ by moving `R * buildProb G S.alloc` across (`constructor <;> intro h <;>
linarith`). -/
theorem coversCost_toPublicGood_iff {R : ℝ} :
    PublicGood.CoversCost (toPublicGood S) (-R) ↔ 0 ≤ expectedProfit S R := by
  rw [PublicGood.coversCost_iff, provisionProb_toPublicGood, expectedProfit_eq]
  simp only [expectedPayment_toPublicGood]
  constructor <;> intro h <;> linarith

end Bridge

end Settlement

end Auctions
