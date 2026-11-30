/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Mechanism.Value

/-!
# Maximal welfare

`Environment.maxWelfare E θ = ⨆ x, E.welfare x θ` is the largest welfare attainable at the type
profile `θ`.  It is defined from the environment alone, without reference to an allocation
rule; an efficient rule attains it on the type box
(`Environment.IsEfficient.welfare_eq_maxWelfare`).

As a supremum of functions that are affine in each type with uniformly bounded slopes,
`maxWelfare` is Lipschitz, hence continuous and measurable even when the set of alternatives is
uncountable, and it is bounded on the type box, hence integrable for the prior.  The pointwise
inequality `Environment.welfare_add_le_maxWelfare_update` says that the slope `E.q i x` of any
alternative `x` that is optimal at a profile is a subgradient of `maxWelfare` in the `i`-th
coordinate there.

## Main definitions

* `Environment.maxWelfare`, `Environment.expectedMaxWelfare`.

## Main statements

* `Environment.welfare_le_maxWelfare`, `Environment.IsEfficient.welfare_eq_maxWelfare`.
* `Environment.exists_lipschitzWith_maxWelfare`, `Environment.measurable_maxWelfare`,
  `Environment.integrable_maxWelfare`, `Environment.integrable_maxWelfare_update`.
* `Environment.integral_welfare_of_isEfficient`,
  `Environment.sum_integral_value_of_isEfficient`: under an efficient rule expected welfare is
  `Environment.expectedMaxWelfare`.
-/

open MeasureTheory Function Set
open scoped NNReal

namespace Auctions

namespace Environment

variable {ι A : Type*} [Fintype ι] [MeasurableSpace A] (E : Environment ι A)

/-- The maximal welfare at the type profile `θ`: the supremum of welfare over all alternatives.
(If there is no alternative this is the junk value `0`.) -/
noncomputable def maxWelfare (θ : ι → ℝ) : ℝ :=
  ⨆ x, E.welfare x θ

/-- The ex ante expectation of maximal welfare. -/
noncomputable def expectedMaxWelfare : ℝ :=
  ∫ θ, E.maxWelfare θ ∂E.prior

/-- At every profile (in the type box or not) welfare is bounded above over alternatives.

Proof sketch. With `Bq i`, `Bc i` from `E.bounded_q`, `E.bounded_c` (use `choose`), the bound
`∑ i, (Bq i * |θ i| + Bc i)` works: `Finset.sum_le_sum`, `le_abs_self`, `abs_mul`. -/
theorem bddAbove_range_welfare (θ : ι → ℝ) : BddAbove (range fun x => E.welfare x θ) := by
  choose Bq hBq using E.bounded_q
  choose Bc hBc using E.bounded_c
  refine ⟨∑ i, (Bq i * |θ i| + Bc i), ?_⟩
  rintro _ ⟨x, rfl⟩
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := le_abs_self (E.q i x * θ i)
  have h2 := le_abs_self (E.c i x)
  have h3 := mul_le_mul_of_nonneg_right (hBq i x) (abs_nonneg (θ i))
  have h4 := hBc i x
  rw [abs_mul] at h1
  rw [value_def]
  linarith

theorem welfare_le_maxWelfare (x : A) (θ : ι → ℝ) : E.welfare x θ ≤ E.maxWelfare θ :=
  le_ciSup (E.bddAbove_range_welfare θ) x

theorem maxWelfare_le [Nonempty A] {θ : ι → ℝ} {b : ℝ} (h : ∀ x, E.welfare x θ ≤ b) :
    E.maxWelfare θ ≤ b :=
  ciSup_le h

variable {E} in
/-- An efficient allocation rule attains the maximal welfare on the type box.

Proof sketch. `le_antisymm (E.welfare_le_maxWelfare _ _) _`; for the other direction
`haveI : Nonempty A := ⟨k θ⟩` and `E.maxWelfare_le (hk θ hθ)`. -/
theorem IsEfficient.welfare_eq_maxWelfare {k : (ι → ℝ) → A} (hk : E.IsEfficient k)
    {θ : ι → ℝ} (hθ : θ ∈ E.typeBox) : E.welfare (k θ) θ = E.maxWelfare θ := by
  have : Nonempty A := ⟨k θ⟩
  exact le_antisymm (E.welfare_le_maxWelfare _ _) (E.maxWelfare_le (hk θ hθ))

/-- Welfare from a fixed alternative is Lipschitz in the type profile, uniformly in the
alternative.

Proof sketch. `E.welfare x θ - E.welfare x θ' = ∑ i, E.q i x * (θ i - θ' i)`, and
`|θ i - θ' i| ≤ dist θ θ'` (`dist_le_pi_dist`, `Real.dist_eq`).  With `B i` from `E.bounded_q i`
take `K = ∑ i, Real.toNNReal (B i)`. -/
theorem exists_welfare_le_welfare_add :
    ∃ K : ℝ≥0, ∀ x θ θ', E.welfare x θ ≤ E.welfare x θ' + K * dist θ θ' := by
  choose B hB using E.bounded_q
  refine ⟨∑ i, Real.toNNReal (B i), fun x θ θ' => ?_⟩
  have key : E.welfare x θ - E.welfare x θ' = ∑ i, E.q i x * (θ i - θ' i) := by
    simp only [welfare, ← Finset.sum_sub_distrib, value_sub_value]
  have hle : ∑ i, E.q i x * (θ i - θ' i) ≤ ∑ i, (Real.toNNReal (B i) : ℝ) * dist θ θ' := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hd : |θ i - θ' i| ≤ dist θ θ' := by
      rw [← Real.dist_eq]; exact dist_le_pi_dist θ θ' i
    calc E.q i x * (θ i - θ' i) ≤ |E.q i x| * |θ i - θ' i| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ (Real.toNNReal (B i) : ℝ) * dist θ θ' :=
          mul_le_mul ((hB i x).trans (Real.le_coe_toNNReal _)) hd (abs_nonneg _)
            (NNReal.coe_nonneg _)
  rw [NNReal.coe_sum, Finset.sum_mul]
  linarith

/-- Maximal welfare is Lipschitz in the type profile.

Proof sketch. If `A` is empty, `maxWelfare` is constantly `0` (`Real.iSup_of_isEmpty`).
Otherwise, with `K` from `exists_welfare_le_welfare_add`, `maxWelfare_le` and
`welfare_le_maxWelfare` give `E.maxWelfare θ ≤ E.maxWelfare θ' + K * dist θ θ'`; conclude with
`LipschitzWith.of_le_add_mul`. -/
theorem exists_lipschitzWith_maxWelfare : ∃ K : ℝ≥0, LipschitzWith K E.maxWelfare := by
  rcases isEmpty_or_nonempty A with hA | hA
  · have h0 : E.maxWelfare = fun _ => 0 := funext fun θ => Real.iSup_of_isEmpty _
    exact ⟨0, h0 ▸ LipschitzWith.const 0⟩
  obtain ⟨K, hK⟩ := E.exists_welfare_le_welfare_add
  exact ⟨K, LipschitzWith.of_le_add_mul K fun θ θ' => E.maxWelfare_le fun x =>
    (hK x θ θ').trans (add_le_add_left (E.welfare_le_maxWelfare x θ') _)⟩

theorem continuous_maxWelfare : Continuous E.maxWelfare :=
  E.exists_lipschitzWith_maxWelfare.elim fun _ h => h.continuous

theorem measurable_maxWelfare : Measurable E.maxWelfare :=
  E.continuous_maxWelfare.measurable

/-- Maximal welfare is bounded on the type box.

Proof sketch. If `A` is empty it is `0`.  Otherwise, with `B` from
`exists_abs_welfare_le`, `abs_le` with `maxWelfare_le` for the upper bound and
`welfare_le_maxWelfare` at any alternative for the lower bound. -/
theorem exists_abs_maxWelfare_le : ∃ B, ∀ θ ∈ E.typeBox, |E.maxWelfare θ| ≤ B := by
  rcases isEmpty_or_nonempty A with hA | hA
  · exact ⟨0, fun θ _ => by simp [maxWelfare]⟩
  obtain ⟨B, hB⟩ := E.exists_abs_welfare_le
  refine ⟨B, fun θ hθ => abs_le.2 ⟨?_, E.maxWelfare_le fun x => (abs_le.1 (hB x θ hθ)).2⟩⟩
  exact (abs_le.1 (hB hA.some θ hθ)).1.trans (E.welfare_le_maxWelfare _ θ)

theorem integrable_maxWelfare : Integrable E.maxWelfare E.prior :=
  E.exists_abs_maxWelfare_le.elim fun _ hB =>
    E.integrable_of_abs_le_on_typeBox E.measurable_maxWelfare hB

variable [DecidableEq ι]

/-- For any alternative `x`, its welfare at one profile plus its slope times the change of
agent `i`'s type is a lower bound for maximal welfare at the changed profile.  When `x` is
optimal at the first profile this is a subgradient inequality for `maxWelfare`. -/
theorem welfare_add_le_maxWelfare_update (x : A) (θ : ι → ℝ) (i : ι) (s t : ℝ) :
    E.welfare x (update θ i s) + E.q i x * (t - s) ≤ E.maxWelfare (update θ i t) := by
  rw [← E.welfare_update x θ i s t]
  exact E.welfare_le_maxWelfare _ _

/-- Maximal welfare is Lipschitz in each coordinate of the type profile.

Proof sketch. With `K` from `exists_lipschitzWith_maxWelfare`, `LipschitzWith.dist_le_mul` and
`dist (update θ i t) (update θ i s) ≤ |t - s|` (`dist_pi_le_iff`, splitting on `j = i`). -/
theorem exists_abs_maxWelfare_update_sub_le (i : ι) :
    ∃ K : ℝ≥0, ∀ (θ : ι → ℝ) (s t : ℝ),
      |E.maxWelfare (update θ i t) - E.maxWelfare (update θ i s)| ≤ K * |t - s| := by
  obtain ⟨K, hK⟩ := E.exists_lipschitzWith_maxWelfare
  refine ⟨K, fun θ s t => ?_⟩
  rw [← Real.dist_eq]
  refine (hK.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
  refine (dist_pi_le_iff (abs_nonneg _)).2 fun j => ?_
  rcases eq_or_ne j i with rfl | hj
  · simp [Real.dist_eq]
  · simp [hj]

/-- Maximal welfare with one coordinate frozen at any real number (in the type interval or not)
is integrable for the prior.

Proof sketch. Measurable by `measurable_maxWelfare.comp measurable_update_left`.  For almost
every `θ`, `update θ i (E.lo i) ∈ E.typeBox` (`ae_update_mem_typeBox`, `lo_mem_typeSet`), so
with `B` from `exists_abs_maxWelfare_le` and `K` from `exists_abs_maxWelfare_update_sub_le`,
`|E.maxWelfare (update θ i s)| ≤ B + K * |s - E.lo i|`; `MeasureTheory.Integrable.of_bound`. -/
theorem integrable_maxWelfare_update (i : ι) (s : ℝ) :
    Integrable (fun θ => E.maxWelfare (update θ i s)) E.prior := by
  obtain ⟨B, hB⟩ := E.exists_abs_maxWelfare_le
  obtain ⟨K, hK⟩ := E.exists_abs_maxWelfare_update_sub_le i
  refine Integrable.of_bound
    (E.measurable_maxWelfare.comp measurable_update_left).aestronglyMeasurable
    (B + K * |s - E.lo i|) ?_
  filter_upwards [E.ae_update_mem_typeBox (E.lo_mem_typeSet i)] with θ hθ
  rw [Real.norm_eq_abs]
  have h1 := hB _ hθ
  have h2 := hK θ (E.lo i) s
  have h3 := abs_sub_abs_le_abs_sub (E.maxWelfare (update θ i s))
    (E.maxWelfare (update θ i (E.lo i)))
  linarith

omit [DecidableEq ι] in
/-- Agent `i`'s value along a measurable allocation rule is integrable for the prior. -/
theorem integrable_value_comp {k : (ι → ℝ) → A} (hk : Measurable k) (i : ι) :
    Integrable (fun θ => E.value i (k θ) (θ i)) E.prior := by
  obtain ⟨B, hB⟩ := E.exists_abs_value_le i
  exact E.integrable_of_abs_le_on_typeBox (E.measurable_value_comp hk i) fun θ hθ =>
    hB _ _ (mem_typeBox.1 hθ i)

omit [DecidableEq ι] in
/-- Under an efficient allocation rule, expected welfare is the expected maximal welfare.

Proof sketch. `MeasureTheory.integral_congr_ae` with `ae_mem_typeBox` and
`IsEfficient.welfare_eq_maxWelfare`. -/
theorem integral_welfare_of_isEfficient {k : (ι → ℝ) → A} (hk : E.IsEfficient k) :
    ∫ θ, E.welfare (k θ) θ ∂E.prior = E.expectedMaxWelfare := by
  exact integral_congr_ae (E.ae_mem_typeBox.mono fun θ hθ => hk.welfare_eq_maxWelfare hθ)

omit [DecidableEq ι] in
/-- Under a measurable efficient allocation rule, the agents' expected values add up to the
expected maximal welfare.

Proof sketch. `MeasureTheory.integral_finsetSum` (each term integrable by
`integrable_of_abs_le_on_typeBox`, `measurable_value_comp`, `exists_abs_value_le`), then
`integral_welfare_of_isEfficient`. -/
theorem sum_integral_value_of_isEfficient {k : (ι → ℝ) → A} (hk : Measurable k)
    (hkeff : E.IsEfficient k) :
    ∑ i, ∫ θ, E.value i (k θ) (θ i) ∂E.prior = E.expectedMaxWelfare := by
  rw [← E.integral_welfare_of_isEfficient hkeff]
  simp only [welfare]
  exact (integral_finsetSum _ fun i _ => E.integrable_value_comp hk i).symm

/-- Under a measurable efficient allocation rule, the expected welfare of the agents other
than `i` is expected maximal welfare minus agent `i`'s expected value.

Proof sketch. `value_add_othersWelfare` pointwise, `MeasureTheory.integral_sub`, and
`integral_welfare_of_isEfficient`; integrability from `integrable_of_abs_le_on_typeBox` with
`measurable_welfare_comp`, `exists_abs_welfare_le`, `measurable_value_comp`,
`exists_abs_value_le`. -/
theorem integral_othersWelfare_of_isEfficient {k : (ι → ℝ) → A} (hk : Measurable k)
    (hkeff : E.IsEfficient k) (i : ι) :
    ∫ θ, E.othersWelfare i (k θ) θ ∂E.prior =
      E.expectedMaxWelfare - ∫ θ, E.value i (k θ) (θ i) ∂E.prior := by
  have hw : Integrable (fun θ => E.welfare (k θ) θ) E.prior := by
    obtain ⟨B, hB⟩ := E.exists_abs_welfare_le
    exact E.integrable_of_abs_le_on_typeBox (E.measurable_welfare_comp hk) fun θ hθ => hB _ _ hθ
  rw [← E.integral_welfare_of_isEfficient hkeff, ← integral_sub hw (E.integrable_value_comp hk i)]
  congr 1
  funext θ
  rw [← E.value_add_othersWelfare i (k θ) θ]
  ring

/-! ### Ties among efficient alternatives -/

/-- Ties among efficient alternatives almost surely do not affect agent `i`: at almost every
type profile, any two alternatives that attain the maximal welfare give agent `i` the same
value.  This holds in particular when the efficient alternative is almost surely unique
(`hasUniqueEfficientValue_of_ae_unique`), which is the standing assumption of Krishna and
Perry. -/
def HasUniqueEfficientValue (i : ι) : Prop :=
  ∀ᵐ θ ∂E.prior, ∀ x y : A, E.welfare x θ = E.maxWelfare θ → E.welfare y θ = E.maxWelfare θ →
    E.value i x (θ i) = E.value i y (θ i)

omit [DecidableEq ι] in
variable {E} in
/-- If the welfare-maximizing alternative is almost surely unique, ties do not affect any
agent. -/
theorem hasUniqueEfficientValue_of_ae_unique
    (h : ∀ᵐ θ ∂E.prior, ∀ x y : A, E.welfare x θ = E.maxWelfare θ →
      E.welfare y θ = E.maxWelfare θ → x = y) (i : ι) : E.HasUniqueEfficientValue i :=
  h.mono fun _ hθ x y hx hy => by rw [hθ x y hx hy]

omit [DecidableEq ι] in
variable {E} in
/-- If ties among efficient alternatives do not affect agent `i`, any two efficient allocation
rules give agent `i` the same value almost surely. -/
theorem HasUniqueEfficientValue.ae_value_eq {i : ι} (h : E.HasUniqueEfficientValue i)
    {k k' : (ι → ℝ) → A} (hk : E.IsEfficient k) (hk' : E.IsEfficient k') :
    ∀ᵐ θ ∂E.prior, E.value i (k θ) (θ i) = E.value i (k' θ) (θ i) := by
  filter_upwards [E.ae_mem_typeBox, h] with θ hθ hθ'
  exact hθ' _ _ (hk.welfare_eq_maxWelfare hθ) (hk'.welfare_eq_maxWelfare hθ)

end Environment

end Auctions
