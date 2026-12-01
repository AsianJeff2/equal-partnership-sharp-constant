/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib

/-!
# Ironing of a finite weighted sequence: definition, uniqueness, existence

Let `w : Fin N → ℝ` be weights and `f : Fin N → ℝ` a sequence.  A sequence `g` is an *ironing*
of `f` with the weights `w` (`IsIroning w f g`) if `g` is nondecreasing and

`∑ i, w i * (f i - g i) * (x i - g i) ≤ 0` for every nondecreasing `x`.

For positive weights this variational inequality says that `g` is the nondecreasing sequence
nearest to `f` in the norm `x ↦ √(∑ i, w i * x i ^ 2)`: the weighted isotonic regression of `f`.

Informal remark, not formalized here: in the classical description, the cumulative sums of
`w * g` are the greatest convex minorant of the cumulative sums of `w * f` over the cumulative
weights.  No Lean statement mentions a convex minorant; the statements proved are the
characterization by the cumulative sums, `FinPartnership.isIroning_iff_cum`
(`Auctions.Partnership.Finite.Ironing.Characterization`) and `FinPartnership.iron_eq_iff`
(`Auctions.Partnership.Finite.Ironing`).

## Main definitions

* `FinPartnership.IsIroning w f g`: the variational inequality.
* `FinPartnership.monoCone w`: the nondecreasing sequences, in the coordinates `√(w i) * x i`
  of `EuclideanSpace ℝ (Fin N)`.
* `FinPartnership.iron w f`: the ironing of `f` with the weights `w`.

## Main results

* `FinPartnership.IsIroning.unique`: for positive weights there is at most one ironing.
* `FinPartnership.exists_isIroning`: for positive weights there is one, the point of the closed
  convex set `monoCone w` nearest to the point with the coordinates `√(w i) * f i`.
* `FinPartnership.isIroning_iron`, `FinPartnership.IsIroning.iron_eq`: for positive weights
  `iron w f` is the unique ironing of `f`.
-/

namespace Auctions

namespace FinPartnership

variable {N : ℕ} {w f g g' : Fin N → ℝ}

/-! ### The variational inequality -/

/-- `g` is an ironing of `f` with the weights `w`: it is nondecreasing, and
`∑ i, w i * (f i - g i) * (x i - g i) ≤ 0` for every nondecreasing `x`. -/
def IsIroning (w f g : Fin N → ℝ) : Prop :=
  Monotone g ∧ ∀ x : Fin N → ℝ, Monotone x → ∑ i, w i * (f i - g i) * (x i - g i) ≤ 0

theorem IsIroning.monotone (h : IsIroning w f g) : Monotone g :=
  h.1

theorem IsIroning.sum_le (h : IsIroning w f g) {x : Fin N → ℝ} (hx : Monotone x) :
    ∑ i, w i * (f i - g i) * (x i - g i) ≤ 0 :=
  h.2 x hx

/-- A nondecreasing sequence is an ironing of itself. -/
theorem isIroning_of_monotone (w : Fin N → ℝ) (hf : Monotone f) : IsIroning w f f :=
  ⟨hf, fun x _ => by simp⟩

/-- For positive weights a sequence has at most one ironing. -/
theorem IsIroning.unique (hw : ∀ i, 0 < w i) (h : IsIroning w f g) (h' : IsIroning w f g') :
    g = g' := by
  have h1 := h.sum_le h'.monotone
  have h2 := h'.sum_le h.monotone
  have e : ∑ i, w i * (g i - g' i) ^ 2 =
      ∑ i, w i * (f i - g i) * (g' i - g i) + ∑ i, w i * (f i - g' i) * (g i - g' i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ w i * (g i - g' i) ^ 2 := fun i _ =>
    mul_nonneg (hw i).le (sq_nonneg _)
  have h3 : ∑ i, w i * (g i - g' i) ^ 2 = 0 :=
    le_antisymm (by rw [e]; linarith) (Finset.sum_nonneg hnn)
  funext i
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h3 i (Finset.mem_univ i)
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact absurd h5 (hw i).ne'
  · exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h5)

/-! ### Existence: the nearest point of a closed convex cone -/

/-- The nondecreasing sequences in the coordinates `y i = √(w i) * x i`: the points `y` of
`EuclideanSpace ℝ (Fin N)` such that `i ↦ y i / √(w i)` is nondecreasing. -/
def monoCone (w : Fin N → ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {y | Monotone fun i => y i / √(w i)}

theorem zero_mem_monoCone (w : Fin N → ℝ) : (0 : EuclideanSpace ℝ (Fin N)) ∈ monoCone w := by
  intro i j _
  simp

theorem convex_monoCone (w : Fin N → ℝ) : Convex ℝ (monoCone w) := by
  intro y hy z hz a b ha hb _ i j hij
  have h1 := hy hij
  have h2 := hz hij
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_div, mul_div_assoc] at h1 h2 ⊢
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

theorem isClosed_monoCone (w : Fin N → ℝ) : IsClosed (monoCone w) := by
  have hc : Continuous fun y : EuclideanSpace ℝ (Fin N) => fun i => y i / √(w i) := by
    fun_prop
  exact isClosed_monotone.preimage hc

/-- The scaled sequence of a nondecreasing sequence is in `monoCone w`. -/
theorem toLp_mem_monoCone (hw : ∀ i, 0 < w i) {x : Fin N → ℝ} (hx : Monotone x) :
    (WithLp.toLp 2 fun i => √(w i) * x i) ∈ monoCone w := by
  intro i j hij
  have hi : √(w i) ≠ 0 := (Real.sqrt_pos.2 (hw i)).ne'
  have hj : √(w j) ≠ 0 := (Real.sqrt_pos.2 (hw j)).ne'
  simpa [hi, hj] using hx hij

/-- The inner product of `EuclideanSpace ℝ (Fin N)` in the coordinates `√(w i) * x i` is the
weighted sum of the variational inequality. -/
theorem inner_toLp_sub (hw : ∀ i, 0 < w i) (f x : Fin N → ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    inner ℝ (WithLp.toLp 2 (fun i => √(w i) * f i) - v)
        (WithLp.toLp 2 (fun i => √(w i) * x i) - v) =
      ∑ i, w i * (f i - v i / √(w i)) * (x i - v i / √(w i)) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : 0 < √(w i) := Real.sqrt_pos.2 (hw i)
  have hsq : √(w i) * √(w i) = w i := Real.mul_self_sqrt (hw i).le
  simp only [PiLp.sub_apply, Real.inner_apply]
  generalize √(w i) = s at hs hsq
  rw [← hsq]
  field_simp

/-- For positive weights every sequence has an ironing: the point of `monoCone w` nearest to
the scaled sequence, in the original coordinates. -/
theorem exists_isIroning (w : Fin N → ℝ) (hw : ∀ i, 0 < w i) (f : Fin N → ℝ) :
    ∃ g, IsIroning w f g := by
  obtain ⟨v, hvK, hv⟩ := exists_norm_eq_iInf_of_complete_convex ⟨0, zero_mem_monoCone w⟩
    (isClosed_monoCone w).isComplete (convex_monoCone w) (WithLp.toLp 2 fun i => √(w i) * f i)
  refine ⟨fun i => v i / √(w i), hvK, fun x hx => ?_⟩
  have h := (norm_eq_iInf_iff_real_inner_le_zero (convex_monoCone w) hvK).1 hv _
    (toLp_mem_monoCone hw hx)
  rw [inner_toLp_sub hw] at h
  exact h

/-! ### The ironing -/

open scoped Classical in
/-- The ironing of `f` with the weights `w`: the weighted isotonic regression of `f`, that is,
the nondecreasing sequence `g` with `∑ i, w i * (f i - g i) * (x i - g i) ≤ 0` for every
nondecreasing `x`.  It exists and is unique if the weights are positive (`isIroning_iron`,
`IsIroning.iron_eq`); the value is `f` if no such sequence exists. -/
noncomputable def iron (w f : Fin N → ℝ) : Fin N → ℝ :=
  if h : ∃ g, IsIroning w f g then h.choose else f

/-- For positive weights `iron w f` is an ironing of `f`. -/
theorem isIroning_iron (w : Fin N → ℝ) (hw : ∀ i, 0 < w i) (f : Fin N → ℝ) :
    IsIroning w f (iron w f) := by
  have h := exists_isIroning w hw f
  rw [iron, dite_eq_left h]
  exact h.choose_spec

/-- For positive weights an ironing of `f` is `iron w f`. -/
theorem IsIroning.iron_eq (hw : ∀ i, 0 < w i) (h : IsIroning w f g) : iron w f = g :=
  (isIroning_iron w hw f).unique hw h

/-! ### Sanity checks of the definitions -/

/-- With equal weights the ironing of `(3, 1)` is the constant sequence `(2, 2)`: the
variational inequality reads `x 0 - x 1 ≤ 0`. -/
example : IsIroning ![1, 1] ![3, 1] ![2, 2] := by
  refine ⟨?_, fun x hx => ?_⟩
  · intro i j _
    fin_cases i <;> fin_cases j <;> simp
  · have h := hx (show (0 : Fin 2) ≤ 1 by decide)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith

/-- A sequence that is not nondecreasing is not an ironing. -/
example : ¬IsIroning ![1, 1] ![3, 1] ![3, 1] := fun h => by
  have h01 := h.monotone (show (0 : Fin 2) ≤ 1 by decide)
  norm_num at h01

/-- On the empty index type the ironing is the sequence itself. -/
example (w f : Fin 0 → ℝ) : iron w f = f :=
  Subsingleton.elim _ _

end FinPartnership

end Auctions
