/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Mechanism.Environment

/-!
# Values, welfare and efficient allocation rules

For an environment `E : Auctions.Environment ι A` this file defines

* `Environment.value`: agent `i`'s value `q i x * t + c i x` from alternative `x` at type `t`;
* `Environment.welfare`: the sum of all agents' values from `x` at a type profile `θ`;
* `Environment.othersWelfare`: the same sum without agent `i`;
* `Environment.IsEfficient`: an allocation rule `k : (ι → ℝ) → A` is efficient if `k θ`
  maximizes welfare at every profile `θ` of the type box;
* `Environment.interimSlope`: the interim expectation of the slope `q i (k θ)` under an
  allocation rule `k` (in an auction, the interim probability of winning).

The lemmas are the algebra of these sums under `Function.update` (welfare is affine in each
coordinate), measurability along a measurable allocation rule, and bounds on the type box.
-/

open MeasureTheory Function Set

namespace Auctions

namespace Environment

variable {ι A : Type*} [MeasurableSpace A] (E : Environment ι A)

/-- Agent `i`'s value from alternative `x` when the agent's type is `t`. -/
def value (i : ι) (x : A) (t : ℝ) : ℝ :=
  E.q i x * t + E.c i x

theorem value_def (i : ι) (x : A) (t : ℝ) : E.value i x t = E.q i x * t + E.c i x :=
  rfl

/-- Values are affine in the own type, with slope `E.q i x`. -/
theorem value_sub_value (i : ι) (x : A) (s t : ℝ) :
    E.value i x t - E.value i x s = E.q i x * (t - s) := by
  simp only [value]; ring

/-- Values are bounded on the type interval, uniformly in the alternative.

Proof sketch. With `Bq`, `Bc` from `E.bounded_q i`, `E.bounded_c i` take
`B = Bq * max |E.lo i| |E.hi i| + Bc`; `abs_add`, `abs_mul`, and `abs_le_max_abs_abs` for
`|t| ≤ max |lo| |hi|` on `Set.Icc`. -/
theorem exists_abs_value_le (i : ι) : ∃ B, ∀ x, ∀ t ∈ E.typeSet i, |E.value i x t| ≤ B := by
  obtain ⟨Bq, hBq⟩ := E.bounded_q i
  obtain ⟨Bc, hBc⟩ := E.bounded_c i
  refine ⟨Bq * max |E.lo i| |E.hi i| + Bc, fun x t ht => ?_⟩
  have ht' : |t| ≤ max |E.lo i| |E.hi i| := abs_le_max_abs_abs ht.1 ht.2
  calc |E.value i x t| ≤ |E.q i x| * |t| + |E.c i x| := by
        rw [value, ← abs_mul]; exact abs_add_le _ _
    _ ≤ Bq * max |E.lo i| |E.hi i| + Bc :=
        add_le_add (mul_le_mul (hBq x) ht' (abs_nonneg _) ((abs_nonneg _).trans (hBq x))) (hBc x)

/-- Measurability of the value along a measurable allocation rule, at the reported own type.

Proof sketch. `((E.measurable_q i).comp hk).mul (measurable_pi_apply i)` plus
`(E.measurable_c i).comp hk`. -/
theorem measurable_value_comp {k : (ι → ℝ) → A} (hk : Measurable k) (i : ι) :
    Measurable fun θ => E.value i (k θ) (θ i) := by
  exact (((E.measurable_q i).comp hk).mul (measurable_pi_apply i)).add
    ((E.measurable_c i).comp hk)

variable [Fintype ι]

/-- The welfare (sum of all agents' values) from alternative `x` at the type profile `θ`. -/
def welfare (x : A) (θ : ι → ℝ) : ℝ :=
  ∑ i, E.value i x (θ i)

/-- An allocation rule is efficient if it maximizes welfare at every profile of the type box. -/
def IsEfficient (k : (ι → ℝ) → A) : Prop :=
  ∀ θ ∈ E.typeBox, ∀ x, E.welfare x θ ≤ E.welfare (k θ) θ

/-- Welfare is bounded on the type box, uniformly in the alternative.

Proof sketch. Sum the bounds of `exists_abs_value_le` over `i` (`Classical.choose` or
`choose`), with `Finset.abs_sum_le_sum_abs` and `Finset.sum_le_sum`. -/
theorem exists_abs_welfare_le : ∃ B, ∀ x, ∀ θ ∈ E.typeBox, |E.welfare x θ| ≤ B := by
  choose B hB using E.exists_abs_value_le
  refine ⟨∑ i, B i, fun x θ hθ => ?_⟩
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => hB i x (θ i) (E.mem_typeBox.mp hθ i))

/-- Measurability of welfare along a measurable allocation rule.

Proof sketch. `Finset.measurable_sum` and `measurable_value_comp`. -/
theorem measurable_welfare_comp {k : (ι → ℝ) → A} (hk : Measurable k) :
    Measurable fun θ => E.welfare (k θ) θ := by
  unfold welfare
  exact Finset.measurable_sum _ fun i _ => E.measurable_value_comp hk i

variable [DecidableEq ι]

/-- The welfare of all agents other than `i` from alternative `x` at the profile `θ`. -/
def othersWelfare (i : ι) (x : A) (θ : ι → ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, E.value j x (θ j)

/-- The interim expectation of agent `i`'s slope `q i (k θ)` under the allocation rule `k`,
when agent `i` reports `s`.  In a single-object auction this is the interim probability that
agent `i` wins. -/
noncomputable def interimSlope (k : (ι → ℝ) → A) (i : ι) (s : ℝ) : ℝ :=
  interim E.μ (fun θ => E.q i (k θ)) i s

theorem value_add_othersWelfare (i : ι) (x : A) (θ : ι → ℝ) :
    E.value i x (θ i) + E.othersWelfare i x θ = E.welfare x θ :=
  Finset.add_sum_erase _ _ (Finset.mem_univ i)

/-- The welfare of the others does not depend on agent `i`'s type. -/
theorem othersWelfare_update (i : ι) (x : A) (θ : ι → ℝ) (s : ℝ) :
    E.othersWelfare i x (update θ i s) = E.othersWelfare i x θ :=
  Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Agent `i`'s value at type `t` plus the others' welfare is the welfare at the profile with
`i`-th coordinate `t`. -/
theorem value_add_othersWelfare_eq_welfare_update (i : ι) (x : A) (θ : ι → ℝ) (t : ℝ) :
    E.value i x t + E.othersWelfare i x θ = E.welfare x (update θ i t) := by
  rw [← E.value_add_othersWelfare i x (update θ i t), update_self, othersWelfare_update]

/-- Welfare is affine in each coordinate of the type profile, with slope `E.q i x`. -/
theorem welfare_update (x : A) (θ : ι → ℝ) (i : ι) (s t : ℝ) :
    E.welfare x (update θ i t) = E.welfare x (update θ i s) + E.q i x * (t - s) := by
  rw [← value_add_othersWelfare_eq_welfare_update, ← value_add_othersWelfare_eq_welfare_update,
    ← E.value_sub_value i x s t]
  ring

/-- Summing the others' welfare over all agents counts every agent's value `card ι - 1` times.

Proof sketch. `othersWelfare i x θ = welfare x θ - value i x (θ i)` by
`value_add_othersWelfare`; then `Finset.sum_sub_distrib`, `Finset.sum_const`,
`Finset.card_univ`, `nsmul_eq_mul` and `ring`. -/
theorem sum_othersWelfare (x : A) (θ : ι → ℝ) :
    ∑ i, E.othersWelfare i x θ = ((Fintype.card ι : ℝ) - 1) * E.welfare x θ := by
  have h : ∀ i, E.othersWelfare i x θ = E.welfare x θ - E.value i x (θ i) := fun i => by
    rw [← E.value_add_othersWelfare i x θ]; ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [show ∑ i, E.value i x (θ i) = E.welfare x θ from rfl]
  ring

/-- The others' welfare is bounded on the type box, uniformly in the alternative.

Proof sketch. As `exists_abs_welfare_le`, summing over `Finset.univ.erase i`. -/
theorem exists_abs_othersWelfare_le (i : ι) :
    ∃ B, ∀ x, ∀ θ ∈ E.typeBox, |E.othersWelfare i x θ| ≤ B := by
  choose B hB using E.exists_abs_value_le
  refine ⟨∑ j ∈ Finset.univ.erase i, B j, fun x θ hθ => ?_⟩
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => hB j x (θ j) (E.mem_typeBox.mp hθ j))

/-- Measurability of the others' welfare along a measurable allocation rule.

Proof sketch. `Finset.measurable_sum` and `measurable_value_comp`. -/
theorem measurable_othersWelfare_comp {k : (ι → ℝ) → A} (hk : Measurable k) (i : ι) :
    Measurable fun θ => E.othersWelfare i (k θ) θ := by
  unfold othersWelfare
  exact Finset.measurable_sum _ fun j _ => E.measurable_value_comp hk j

/-- The slope `q i (k θ)` is integrable with any coordinate frozen (it is bounded), so
`interimSlope` is never a junk value.

Proof sketch. `MeasureTheory.Integrable.of_bound` with the bound from `E.bounded_q i` and
measurability from `(E.measurable_q i).comp (hk.comp measurable_update_left)`. -/
theorem integrable_q_comp_update {k : (ι → ℝ) → A} (hk : Measurable k) (i j : ι) (s : ℝ) :
    Integrable (fun θ => E.q i (k (update θ j s))) E.prior := by
  obtain ⟨B, hB⟩ := E.bounded_q i
  exact Integrable.of_bound
    ((E.measurable_q i).comp (hk.comp measurable_update_left)).aestronglyMeasurable
    B (Filter.Eventually.of_forall fun θ => by simpa [Real.norm_eq_abs] using hB _)

/-- Sanity check: with a single alternative-independent slope `0`, values are the intercept. -/
example (i : ι) (x : A) (t : ℝ) (h : E.q i x = 0) : E.value i x t = E.c i x := by
  simp [value, h]

/-- Sanity check: an allocation rule is efficient exactly when no alternative beats it on the
type box. -/
example (k : (ι → ℝ) → A) :
    E.IsEfficient k ↔ ∀ θ ∈ E.typeBox, ∀ x, ∑ i, (E.q i x * θ i + E.c i x)
      ≤ ∑ i, (E.q i (k θ) * θ i + E.c i (k θ)) :=
  Iff.rfl

end Environment

end Auctions
