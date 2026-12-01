/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Probability.ValueLaw

/-!
# Value laws with finite support

A value law has finite support when a finite set of values carries all of its mass.  Such a law
is a finite sum of point masses; listing the values of positive mass in increasing order gives
strictly increasing points `a 0 < ⋯ < a (n - 1)` of the interval of the law and positive weights
`w` with sum one such that the law is `∑ i, w i • δ (a i)`.  Integrals against a law of this form
are finite sums.

## Main definitions

* `ValueLaw.HasFiniteSupport`.

## Main statements

* `ValueLaw.law_eq_sum_dirac`: a law carried by a finite set `s` is the sum over `s` of its
  point masses.
* `ValueLaw.HasFiniteSupport.exists_strictMono`: the representation by strictly increasing
  points and positive weights.
* `ValueLaw.hasFiniteSupport_of_law_eq`: conversely, a finite sum of point masses has finite
  support.
* `ValueLaw.integral_eq_sum_of_law_eq`, `ValueLaw.sum_eq_one_of_law_eq`,
  `ValueLaw.mem_Icc_of_law_eq`: integrals, the total weight and the position of the points.
-/

open MeasureTheory Function Set

namespace Auctions

namespace ValueLaw

/-- The law is carried by a finite set of values. -/
def HasFiniteSupport (L : ValueLaw) : Prop :=
  ∃ s : Finset ℝ, L.law (↑s)ᶜ = 0

variable {L : ValueLaw}

/-- A value of positive mass lies in the interval of the law.

Proof sketch.  By contradiction: if `x ∉ Icc L.lo L.hi` then `{x} ⊆ (Icc L.lo L.hi)ᶜ`, a null
set (`prob_compl_eq_zero_iff measurableSet_Icc` and `L.law_Icc`), so `L.law {x} = 0`
(`measure_mono_null`). -/
theorem mem_Icc_of_law_singleton_ne_zero {x : ℝ} (hx : L.law {x} ≠ 0) : x ∈ Icc L.lo L.hi := by
  by_contra hmem
  apply hx
  have hc : L.law (Icc L.lo L.hi)ᶜ = 0 :=
    (prob_compl_eq_zero_iff measurableSet_Icc).mpr L.law_Icc
  exact measure_mono_null (Set.singleton_subset_iff.mpr hmem) hc

/-- A law carried by the finite set `s` is the sum over `s` of its point masses.

Proof sketch.  `L.law = L.law.restrict ↑s` by `Measure.restrict_eq_self_of_ae_mem` (the
hypothesis says `∀ᵐ x ∂L.law, x ∈ ↑s`: `mem_ae_iff`).  Write `↑s = ⋃ x ∈ s, {x}`
(`Set.biUnion_of_singleton`) and apply `Measure.restrict_biUnion_finset`
(singletons are pairwise disjoint and measurable), then `Measure.restrict_singleton` in each
term.  Alternatively `Measure.ext` and `measure_biUnion_finset` on `t ∩ ↑s`. -/
theorem law_eq_sum_dirac {s : Finset ℝ} (hs : L.law (↑s)ᶜ = 0) :
    L.law = ∑ x ∈ s, L.law {x} • Measure.dirac x := by
  have hae : ∀ᵐ x ∂L.law, x ∈ (↑s : Set ℝ) := by
    rw [ae_iff]; exact hs
  conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem hae]
  have hU : (↑s : Set ℝ) = ⋃ x ∈ s, ({x} : Set ℝ) := by ext; simp
  rw [hU, Measure.restrict_biUnion_finset, Measure.sum_fintype]
  · rw [Finset.sum_coe_sort s (fun x => L.law.restrict {x})]
    exact Finset.sum_congr rfl fun x _ => Measure.restrict_singleton _ _
  · intro a _ b _ hab
    simpa [Function.onFun] using hab
  · intro i; exact measurableSet_singleton i

/-- A law with finite support is the sum of its point masses over a finite set of values of
positive mass.

Proof sketch.  Take `s` from the hypothesis and `s' := s.filter fun x => L.law {x} ≠ 0`
(`Classical.decPred`).  By `law_eq_sum_dirac` and `Finset.sum_filter_of_ne` (a term with
`L.law {x} = 0` is the zero measure, `zero_smul`), `L.law = ∑ x ∈ s', L.law {x} • dirac x`.  For
`x ∈ s'`, `L.law {x} ≠ 0` and `L.law {x} ≠ ⊤` (`measure_ne_top`), so `0 < L.law.real {x}`
(`ENNReal.toReal_pos`) and `ENNReal.ofReal (L.law.real {x}) = L.law {x}`
(`ENNReal.ofReal_toReal`, `Measure.real`); rewrite the sum with `Finset.sum_congr`. -/
theorem HasFiniteSupport.exists_finset_pos (h : L.HasFiniteSupport) :
    ∃ s : Finset ℝ, (∀ x ∈ s, 0 < L.law.real {x}) ∧
      L.law = ∑ x ∈ s, ENNReal.ofReal (L.law.real {x}) • Measure.dirac x := by
  classical
  obtain ⟨s, hs⟩ := h
  refine ⟨s.filter fun x => L.law {x} ≠ 0, fun x hx => ?_, ?_⟩
  · rw [Finset.mem_filter] at hx
    exact ENNReal.toReal_pos hx.2 (measure_ne_top _ _)
  · refine (law_eq_sum_dirac hs).trans ?_
    rw [Finset.sum_filter_of_ne]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · intro x _ hx h0
      exact hx (by rw [Measure.real, h0, ENNReal.toReal_zero, ENNReal.ofReal_zero, zero_smul])

/-- The weights of a representation as a sum of point masses add up to one.

Proof sketch.  Evaluate the hypothesis on `Set.univ`: `measure_univ` on the left;
the value of a finite sum of measures on a set is the sum of the values
(`Measure.finsetSum_apply`, a deprecated alias in the pinned mathlib; `simp` finds the current
name), `Measure.smul_apply`, `measure_univ` (the Dirac measure is a probability measure),
`smul_eq_mul`, `mul_one` on the right.  So
`∑ i, ENNReal.ofReal (w i) = 1`; apply `ENNReal.toReal` with `ENNReal.toReal_sum`
(`ENNReal.ofReal_ne_top`) and `ENNReal.toReal_ofReal (hw i)`. -/
theorem sum_eq_one_of_law_eq {n : ℕ} {a w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h : L.law = ∑ i, ENNReal.ofReal (w i) • Measure.dirac (a i)) : ∑ i, w i = 1 := by
  have h1 := congrArg (fun μ : Measure ℝ => μ Set.univ) h
  simp only [measure_univ, sum_apply, smul_apply, smul_eq_mul, mul_one] at h1
  have h2 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.ofReal_ne_top)] at h2
  simp only [ENNReal.toReal_one, ENNReal.toReal_ofReal (hw _)] at h2
  exact h2.symm

/-- The points of positive weight of a representation as a sum of point masses lie in the
interval of the law.

Proof sketch.  `mem_Icc_of_law_singleton_ne_zero`: by the hypothesis, `L.law {a i}` is a finite
sum of nonnegative terms that contains `ENNReal.ofReal (w i) * dirac (a i) {a i} =
ENNReal.ofReal (w i) > 0` (evaluate the sum of measures as in `sum_eq_one_of_law_eq`,
`Finset.single_le_sum`, `Measure.dirac_apply_of_mem`, `ENNReal.ofReal_pos`). -/
theorem mem_Icc_of_law_eq {n : ℕ} {a w : Fin n → ℝ}
    (h : L.law = ∑ i, ENNReal.ofReal (w i) • Measure.dirac (a i)) {i : Fin n} (hi : 0 < w i) :
    a i ∈ Icc L.lo L.hi := by
  apply mem_Icc_of_law_singleton_ne_zero
  rw [h]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  refine ne_of_gt (lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun j =>
    ENNReal.ofReal (w j) * Measure.dirac (a j) {a i}) (fun j _ => zero_le)
    (Finset.mem_univ i)))
  simpa [Measure.dirac_apply_of_mem (Set.mem_singleton (a i))] using hi

/-- A sum over the increasing enumeration of a finite set of reals is the sum over the set.

Proof sketch.  The image of `Finset.univ` under the enumeration is the set
(`Finset.map_orderEmbOfFin_univ`); `Finset.sum_map`. -/
theorem sum_orderEmbOfFin {M : Type*} [AddCommMonoid M] (s : Finset ℝ) (g : ℝ → M) :
    ∑ i : Fin s.card, g (s.orderEmbOfFin rfl i) = ∑ x ∈ s, g x := by
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ s rfl]
  rw [Finset.sum_map]
  rfl

/-- A law with finite support is a sum of point masses at strictly increasing points of its
interval, with positive weights that add up to one.

Proof sketch.  Take `s` from `HasFiniteSupport.exists_finset_pos`, `n := s.card`,
`a := s.orderEmbOfFin rfl` (strictly monotone: `OrderEmbedding.strictMono`) and
`w i := L.law.real {a i}`, positive because `a i ∈ s` (`Finset.orderEmbOfFin_mem`).  The sum
over `Fin n` of `g (a i)` is the sum over `s` of `g` (`sum_orderEmbOfFin`); this gives the
formula for the law.  The weights add up to one by `sum_eq_one_of_law_eq` and the points lie in
the interval by `mem_Icc_of_law_eq`. -/
theorem HasFiniteSupport.exists_strictMono (h : L.HasFiniteSupport) :
    ∃ (n : ℕ) (a w : Fin n → ℝ), StrictMono a ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      (∀ i, a i ∈ Icc L.lo L.hi) ∧
      L.law = ∑ i, ENNReal.ofReal (w i) • Measure.dirac (a i) := by
  obtain ⟨s, hpos, hlaw⟩ := h.exists_finset_pos
  have hrep : L.law = ∑ i : Fin s.card,
      ENNReal.ofReal (L.law.real {s.orderEmbOfFin rfl i}) •
        Measure.dirac (s.orderEmbOfFin rfl i) := by
    rw [sum_orderEmbOfFin s fun x => ENNReal.ofReal (L.law.real {x}) • Measure.dirac x]
    exact hlaw
  have hw : ∀ i : Fin s.card, 0 < L.law.real {s.orderEmbOfFin rfl i} :=
    fun i => hpos _ (s.orderEmbOfFin_mem rfl i)
  exact ⟨s.card, s.orderEmbOfFin rfl, fun i => L.law.real {s.orderEmbOfFin rfl i},
    (s.orderEmbOfFin rfl).strictMono, hw, sum_eq_one_of_law_eq (fun i => (hw i).le) hrep,
    fun i => mem_Icc_of_law_eq hrep (hw i), hrep⟩

/-- A law that is a finite sum of point masses has finite support.

Proof sketch.  Take `s := Finset.univ.image a`.  By the hypothesis (evaluate the sum
of measures as in `sum_eq_one_of_law_eq`, `Measure.smul_apply`), the mass of `(↑s)ᶜ` is a sum of
terms `ENNReal.ofReal (w i) * dirac (a i) (↑s)ᶜ`, and `dirac (a i) (↑s)ᶜ = 0` because `a i ∈ s`
(`Measure.dirac_apply'` with `(Finset.measurableSet s).compl`, then `Set.indicator_of_notMem`;
`Finset.mem_image_of_mem`, `Finset.mem_univ`). -/
theorem hasFiniteSupport_of_law_eq {n : ℕ} {a w : Fin n → ℝ}
    (h : L.law = ∑ i, ENNReal.ofReal (w i) • Measure.dirac (a i)) : L.HasFiniteSupport := by
  classical
  refine ⟨Finset.univ.image a, ?_⟩
  rw [h]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Measure.dirac_apply' _ (Finset.measurableSet _).compl,
    Set.indicator_of_notMem (by simp), mul_zero]

/-- The integral of any real function against a finite sum of point masses is the finite sum
of its weighted values.  No measurability is needed.

Proof sketch.  Rewrite with the hypothesis; `integral_finsetSum_measure` (each term is
integrable: `(integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top`), then
`integral_smul_measure`, `integral_dirac`, `ENNReal.toReal_ofReal (hw i)` and `smul_eq_mul`. -/
theorem integral_eq_sum_of_law_eq {n : ℕ} {a w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h : L.law = ∑ i, ENNReal.ofReal (w i) • Measure.dirac (a i)) (f : ℝ → ℝ) :
    ∫ t, f t ∂L.law = ∑ i, w i * f (a i) := by
  rw [h, integral_finsetSum_measure (fun i _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw i), smul_eq_mul]

/-- Sanity check: a point mass has finite support. -/
example (c : ℝ) :
    ({ lo := c, hi := c, law := Measure.dirac c, law_Icc := by simp } :
      ValueLaw).HasFiniteSupport :=
  ⟨{c}, by simp⟩

/-- Sanity check: the definition unfolds to the existence of a finite set of full mass. -/
example : L.HasFiniteSupport ↔ ∃ s : Finset ℝ, L.law (↑s)ᶜ = 0 :=
  Iff.rfl

end ValueLaw

end Auctions
