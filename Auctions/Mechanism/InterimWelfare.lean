/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Mechanism.Welfare

/-!
# Interim welfare, worst-off types and the VCG surplus

For an environment `E`:

* `Environment.interimWelfare E i s` is the interim expectation of maximal welfare when agent
  `i` has type `s`.  It is Lipschitz, so it attains its minimum on the type interval.
* `Environment.minInterimWelfare E i` is that minimum, and `Environment.worstOffType E i` a
  type attaining it (the "worst-off type" of Krishna and Perry).
* `Environment.vcgSurplus E` is `∑ i, minInterimWelfare i - (card ι - 1) * expectedMaxWelfare`:
  the ex ante expected sum of payments in the generalized VCG mechanism.  It is defined from the
  environment alone.

The key inequality is `Environment.interimWelfare_add_interimSlope_mul_le`: the interim slope
of any efficient allocation rule is a subgradient selection of interim welfare.
-/

open MeasureTheory Function Set
open scoped NNReal

namespace Auctions

namespace Environment

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace A] (E : Environment ι A)

/-- Interim welfare: the expectation of maximal welfare when agent `i`'s type is `s`. -/
noncomputable def interimWelfare (i : ι) (s : ℝ) : ℝ :=
  interim E.μ E.maxWelfare i s

/-- The least interim welfare of agent `i` over the type interval. -/
noncomputable def minInterimWelfare (i : ι) : ℝ :=
  sInf (E.interimWelfare i '' E.typeSet i)

/-- A worst-off type of agent `i`: a type in the interval that minimizes interim welfare.
It exists by `exists_isMinOn_interimWelfare`; see `worstOffType_mem` and
`isMinOn_worstOffType`. -/
noncomputable def worstOffType (i : ι) : ℝ :=
  Classical.epsilon fun s => s ∈ E.typeSet i ∧ IsMinOn (E.interimWelfare i) (E.typeSet i) s

/-- The VCG surplus: the sum over agents of the least interim welfare, minus `card ι - 1` times
the expected maximal welfare.  This is the expected sum of payments in the generalized VCG
mechanism (`sum_expectedPayment_generalizedVCG`). -/
noncomputable def vcgSurplus : ℝ :=
  ∑ i, E.minInterimWelfare i - ((Fintype.card ι : ℝ) - 1) * E.expectedMaxWelfare

/-- Averaging interim welfare over agent `i`'s type gives expected maximal welfare. -/
theorem integral_interimWelfare (i : ι) :
    ∫ s, E.interimWelfare i s ∂E.μ i = E.expectedMaxWelfare :=
  integral_interim E.μ E.integrable_maxWelfare i

/-- Interim welfare is Lipschitz.

Proof sketch. With `K` from `exists_abs_maxWelfare_update_sub_le`, write
`E.interimWelfare i t - E.interimWelfare i s` as one integral (`MeasureTheory.integral_sub`,
`integrable_maxWelfare_update`) and bound it by `K * |t - s|`
(`MeasureTheory.norm_integral_le_of_norm_le_const`, the prior is a probability measure);
`LipschitzWith.of_dist_le_mul`. -/
theorem exists_lipschitzWith_interimWelfare (i : ι) :
    ∃ K : ℝ≥0, LipschitzWith K (E.interimWelfare i) := by
  obtain ⟨K, hK⟩ := E.exists_abs_maxWelfare_update_sub_le i
  refine ⟨K, LipschitzWith.of_dist_le_mul fun t s => ?_⟩
  have hint : ∀ r, Integrable (fun θ => E.maxWelfare (update θ i r)) (Measure.pi E.μ) :=
    E.integrable_maxWelfare_update i
  rw [Real.dist_eq, Real.dist_eq, interimWelfare, interimWelfare, interim_def, interim_def,
    ← integral_sub (hint t) (hint s)]
  calc |∫ θ, (E.maxWelfare (update θ i t) - E.maxWelfare (update θ i s)) ∂Measure.pi E.μ|
      ≤ K * |t - s| * (Measure.pi E.μ).real univ := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun θ => hK θ s t)
    _ = K * |t - s| := by simp

theorem continuous_interimWelfare (i : ι) : Continuous (E.interimWelfare i) :=
  (E.exists_lipschitzWith_interimWelfare i).elim fun _ h => h.continuous

/-- Interim welfare attains its minimum on the type interval.

Proof sketch. `IsCompact.exists_isMinOn` with `isCompact_typeSet`, `typeSet_nonempty` and
`(E.continuous_interimWelfare i).continuousOn`. -/
theorem exists_isMinOn_interimWelfare (i : ι) :
    ∃ s ∈ E.typeSet i, IsMinOn (E.interimWelfare i) (E.typeSet i) s := by
  exact (E.isCompact_typeSet i).exists_isMinOn (E.typeSet_nonempty i)
    (E.continuous_interimWelfare i).continuousOn

theorem worstOffType_spec (i : ι) :
    E.worstOffType i ∈ E.typeSet i ∧
      IsMinOn (E.interimWelfare i) (E.typeSet i) (E.worstOffType i) :=
  Classical.epsilon_spec
    (p := fun s => s ∈ E.typeSet i ∧ IsMinOn (E.interimWelfare i) (E.typeSet i) s)
    ((E.exists_isMinOn_interimWelfare i).imp fun _ h => ⟨h.1, h.2⟩)

theorem worstOffType_mem (i : ι) : E.worstOffType i ∈ E.typeSet i :=
  (E.worstOffType_spec i).1

theorem isMinOn_worstOffType (i : ι) :
    IsMinOn (E.interimWelfare i) (E.typeSet i) (E.worstOffType i) :=
  (E.worstOffType_spec i).2

variable {E} in
/-- A minimizer of interim welfare on the type interval attains `minInterimWelfare`.

Proof sketch. `le_antisymm`: `le_csInf` (the image is nonempty, and every element is at least
`E.interimWelfare i s` by `isMinOn_iff`) and `csInf_le` (the image is bounded below by
`E.interimWelfare i s`; `Set.mem_image_of_mem`). -/
theorem interimWelfare_eq_minInterimWelfare {i : ι} {s : ℝ} (hs : s ∈ E.typeSet i)
    (hmin : IsMinOn (E.interimWelfare i) (E.typeSet i) s) :
    E.interimWelfare i s = E.minInterimWelfare i := by
  have hne : (E.interimWelfare i '' E.typeSet i).Nonempty := ⟨_, mem_image_of_mem _ hs⟩
  have hbdd : BddBelow (E.interimWelfare i '' E.typeSet i) := by
    refine ⟨E.interimWelfare i s, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hmin ht
  refine le_antisymm ?_ (csInf_le hbdd (mem_image_of_mem _ hs))
  refine le_csInf hne ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hmin ht

theorem interimWelfare_worstOffType (i : ι) :
    E.interimWelfare i (E.worstOffType i) = E.minInterimWelfare i :=
  interimWelfare_eq_minInterimWelfare (E.worstOffType_mem i) (E.isMinOn_worstOffType i)

variable {E} in
theorem minInterimWelfare_le {i : ι} {t : ℝ} (ht : t ∈ E.typeSet i) :
    E.minInterimWelfare i ≤ E.interimWelfare i t := by
  rw [← E.interimWelfare_worstOffType i]
  exact E.isMinOn_worstOffType i ht

variable {E} in
theorem le_minInterimWelfare {i : ι} {b : ℝ} (h : ∀ t ∈ E.typeSet i, b ≤ E.interimWelfare i t) :
    b ≤ E.minInterimWelfare i := by
  rw [← E.interimWelfare_worstOffType i]
  exact h _ (E.worstOffType_mem i)

variable {E} in
/-- Under a measurable efficient allocation rule, interim welfare at a type of the interval is
the interim expectation of realized welfare.

Proof sketch. `MeasureTheory.integral_congr_ae` with `ae_update_mem_typeBox hs` and
`IsEfficient.welfare_eq_maxWelfare`. -/
theorem IsEfficient.interimWelfare_eq {k : (ι → ℝ) → A} (hkeff : E.IsEfficient k) {i : ι}
    {s : ℝ} (hs : s ∈ E.typeSet i) :
    E.interimWelfare i s = interim E.μ (fun θ => E.welfare (k θ) θ) i s := by
  unfold interimWelfare
  rw [interim_def, interim_def]
  refine integral_congr_ae ?_
  filter_upwards [E.ae_update_mem_typeBox hs] with θ hθ
  exact (hkeff.welfare_eq_maxWelfare hθ).symm

variable {E} in
/-- **Efficiency gives the subgradient inequality for interim welfare.**  The interim slope of
a measurable efficient allocation rule is a subgradient selection of interim welfare: the
inequality holds at every type `s` of the interval and every real `t`.

Proof sketch. For almost every `θ` (`ae_update_mem_typeBox hs`), by
`IsEfficient.welfare_eq_maxWelfare` and `welfare_add_le_maxWelfare_update` with
`x = k (update θ i s)`,
`E.maxWelfare (update θ i s) + E.q i (k (update θ i s)) * (t - s) ≤ E.maxWelfare (update θ i t)`.
Integrate with `MeasureTheory.integral_mono_ae`; the left side splits by
`MeasureTheory.integral_add` and `MeasureTheory.integral_mul_const`, with integrability from
`integrable_maxWelfare_update` and `integrable_q_comp_update`. -/
theorem IsEfficient.interimWelfare_add_interimSlope_mul_le {k : (ι → ℝ) → A}
    (hk : Measurable k) (hkeff : E.IsEfficient k) {i : ι} {s : ℝ} (hs : s ∈ E.typeSet i)
    (t : ℝ) :
    E.interimWelfare i s + E.interimSlope k i s * (t - s) ≤ E.interimWelfare i t := by
  have hle : ∀ᵐ θ ∂Measure.pi E.μ, E.maxWelfare (update θ i s) + E.q i (k (update θ i s)) * (t - s)
      ≤ E.maxWelfare (update θ i t) := by
    filter_upwards [E.ae_update_mem_typeBox hs] with θ hθ
    rw [← hkeff.welfare_eq_maxWelfare hθ]
    exact E.welfare_add_le_maxWelfare_update _ θ i s t
  have hf : Integrable (fun θ => E.maxWelfare (update θ i s)) (Measure.pi E.μ) :=
    E.integrable_maxWelfare_update i s
  have hg : Integrable (fun θ => E.q i (k (update θ i s)) * (t - s)) (Measure.pi E.μ) :=
    (E.integrable_q_comp_update hk i i s).mul_const (t - s)
  have hint := integral_mono_ae (hf.add hg) (E.integrable_maxWelfare_update i t) hle
  simp only [Pi.add_apply] at hint
  rw [integral_add hf hg, integral_mul_const] at hint
  exact hint

variable {E} in
/-- A first-order criterion for the worst-off type: if the interim slope of an efficient rule
at `s` points into the type interval nowhere (for instance if it vanishes at `s`), then `s`
minimizes interim welfare.

Proof sketch. `interimWelfare_eq_minInterimWelfare hs` with `isMinOn_iff`: for `t` in the
interval, `IsEfficient.interimWelfare_add_interimSlope_mul_le` and `h t ht` give
`E.interimWelfare i s ≤ E.interimWelfare i t` (`linarith`). -/
theorem IsEfficient.interimWelfare_eq_minInterimWelfare {k : (ι → ℝ) → A}
    (hk : Measurable k) (hkeff : E.IsEfficient k) {i : ι} {s : ℝ} (hs : s ∈ E.typeSet i)
    (h : ∀ t ∈ E.typeSet i, 0 ≤ E.interimSlope k i s * (t - s)) :
    E.interimWelfare i s = E.minInterimWelfare i := by
  refine Environment.interimWelfare_eq_minInterimWelfare hs (isMinOn_iff.2 fun t ht => ?_)
  have := hkeff.interimWelfare_add_interimSlope_mul_le hk hs t
  linarith [h t ht]

/-- Sanity check: the VCG surplus unfolds as intended. -/
example : E.vcgSurplus =
    ∑ i, sInf (E.interimWelfare i '' Icc (E.lo i) (E.hi i))
      - ((Fintype.card ι : ℝ) - 1) * ∫ θ, (⨆ x, E.welfare x θ) ∂Measure.pi E.μ :=
  rfl

end Environment

end Auctions
