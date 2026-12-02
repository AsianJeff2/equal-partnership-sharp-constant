/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Finite.Ironing.Characterization
import Auctions.Partnership.Finite.Ironing.Variational

/-!
# Ironing of a finite weighted sequence

For positive weights `w : Fin N → ℝ` and a sequence `f : Fin N → ℝ`, `iron w f` is the ironing
of `f`: the weighted isotonic regression of `f`.  It is the nondecreasing sequence whose
cumulative sums `∑ j ≤ i, w j * iron w f j` lie below the cumulative sums of `w * f` and touch
them at the last index and wherever `iron w f` increases strictly (`FinPartnership.iron_eq_iff`).
On each maximal run of equal values, `iron w f` is the mean of `f` with the weights `w`
(`FinPartnership.sum_filter_iron_eq`).

Informal remark, not formalized here: in the classical description, the cumulative sums of
`w * iron w f` are the greatest convex minorant of those of `w * f` over the cumulative weights,
and `iron w f` is its sequence of slopes.  No Lean statement mentions a convex minorant; the
statement proved is the characterization by the cumulative sums, `FinPartnership.iron_eq_iff`.

The definition (`Auctions.Partnership.Finite.Ironing.Projection`) is by the variational
inequality of the least-squares projection on the nondecreasing sequences; this file states the
properties for `iron`.  Nothing here depends on the partnership problem.

## Main results

* `FinPartnership.iron_monotone`: `iron w f` is nondecreasing.
* `FinPartnership.iron_of_monotone`: `iron w f = f` if `f` is nondecreasing.
* `FinPartnership.sum_mul_iron`: a sequence that is constant on the level sets of `iron w f`
  has the same weighted sum against `iron w f` and against `f`.
* `FinPartnership.cum_iron_le`, `FinPartnership.cum_iron_eq`: the cumulative sums of
  `w * iron w f` are below those of `w * f`, with equality at the last index and at every index
  followed by a strictly larger value of `iron w f`.
* `FinPartnership.iron_eq_iff`: `iron w f` is the only nondecreasing sequence with these two
  properties of the cumulative sums.
* `FinPartnership.sum_filter_iron_eq`, `FinPartnership.iron_eq_div`: block averages.
* `FinPartnership.iron_add_const`, `FinPartnership.iron_smul`, `FinPartnership.le_iron`,
  `FinPartnership.iron_le`.
* `FinPartnership.sum_mul_le_sum_mul_iron`, `FinPartnership.sum_sq_iron_le`: the inequality
  against nondecreasing sequences and the least-squares property.
-/

namespace Auctions

namespace FinPartnership

variable {N : ℕ}

/-! ### The four properties -/

/-- **Headline.**  The ironing of a sequence with positive weights is nondecreasing. -/
theorem iron_monotone (w : Fin N → ℝ) (hw : ∀ i, 0 < w i) (f : Fin N → ℝ) :
    Monotone (iron w f) :=
  (isIroning_iron w hw f).monotone

/-- **Headline.**  Ironing with positive weights does not change a nondecreasing sequence. -/
theorem iron_of_monotone (w f : Fin N → ℝ) (hw : ∀ i, 0 < w i) (hf : Monotone f) :
    iron w f = f :=
  (isIroning_of_monotone w hf).iron_eq hw

/-- **Headline.**  A sequence `g` that is constant on the level sets of the ironing of `f` has
the same weighted sum against the ironing and against `f` (positive weights): such a sequence
sees only the block averages of `f`. -/
theorem sum_mul_iron (w : Fin N → ℝ) (hw : ∀ i, 0 < w i) (f g : Fin N → ℝ)
    (hg : ∀ i j, iron w f i = iron w f j → g i = g j) :
    ∑ i, w i * g i * iron w f i = ∑ i, w i * g i * f i :=
  (isIroning_iron w hw f).sum_mul_eq g hg

/-- **Headline.**  The cumulative sums of the ironing of `f` are below the cumulative sums of
`f` (positive weights). -/
theorem cum_iron_le (w : Fin N → ℝ) (hw : ∀ i, 0 < w i) (f : Fin N → ℝ) (i : Fin N) :
    ∑ j ∈ Finset.univ.filter (· ≤ i), w j * iron w f j ≤
      ∑ j ∈ Finset.univ.filter (· ≤ i), w j * f j :=
  (isIroning_iron w hw f).cum_le i

/-- **Headline.**  The cumulative sums of the ironing of `f` and of `f` agree at every index `i`
such that `iron w f i < iron w f j` for all `j > i` (positive weights): the last index, and
every index whose successor has a strictly larger ironed value. -/
theorem cum_iron_eq (w : Fin N → ℝ) (hw : ∀ i, 0 < w i) (f : Fin N → ℝ) (i : Fin N)
    (hi : ∀ j, i < j → iron w f i < iron w f j) :
    ∑ j ∈ Finset.univ.filter (· ≤ i), w j * iron w f j =
      ∑ j ∈ Finset.univ.filter (· ≤ i), w j * f j :=
  (isIroning_iron w hw f).cum_eq i hi

/-- The cumulative sums agree at an index whose successor has a strictly larger ironed value. -/
theorem cum_iron_eq_of_lt (w : Fin N → ℝ) (hw : ∀ i, 0 < w i) (f : Fin N → ℝ) {i j : Fin N}
    (hij : (j : ℕ) = i + 1) (h : iron w f i < iron w f j) :
    ∑ k ∈ Finset.univ.filter (· ≤ i), w k * iron w f k =
      ∑ k ∈ Finset.univ.filter (· ≤ i), w k * f k :=
  cum_iron_eq w hw f i fun k hk =>
    h.trans_le (iron_monotone w hw f (Fin.le_def.2 (by have := Fin.lt_def.1 hk; omega)))

/-- The cumulative sums agree at the last index. -/
theorem cum_iron_eq_last (w : Fin N → ℝ) (hw : ∀ i, 0 < w i) (f : Fin N → ℝ) (i : Fin N)
    (hi : (i : ℕ) + 1 = N) :
    ∑ j ∈ Finset.univ.filter (· ≤ i), w j * iron w f j =
      ∑ j ∈ Finset.univ.filter (· ≤ i), w j * f j :=
  cum_iron_eq w hw f i fun j hj => by
    have h1 := Fin.lt_def.1 hj
    have h2 := j.isLt
    omega

/-- The ironing has the same weighted sum as the sequence. -/
theorem sum_iron (w : Fin N → ℝ) (hw : ∀ i, 0 < w i) (f : Fin N → ℝ) :
    ∑ i, w i * iron w f i = ∑ i, w i * f i :=
  (isIroning_iron w hw f).sum_eq

/-! ### The characterization by the cumulative sums -/

/-- **Headline.**  For positive weights, the ironing of `f` is the unique nondecreasing sequence
`g` whose cumulative sums are below those of `f`, with equality at every index `i` such that
`g i < g j` for all `j > i`: the last index, and the last index of every maximal run of equal
values of `g`. -/
theorem iron_eq_iff (w : Fin N → ℝ) (hw : ∀ i, 0 < w i) (f g : Fin N → ℝ) :
    iron w f = g ↔ Monotone g ∧
      (∀ i, ∑ j ∈ Finset.univ.filter (· ≤ i), w j * g j ≤
        ∑ j ∈ Finset.univ.filter (· ≤ i), w j * f j) ∧
      ∀ i, (∀ j, i < j → g i < g j) →
        ∑ j ∈ Finset.univ.filter (· ≤ i), w j * g j =
          ∑ j ∈ Finset.univ.filter (· ≤ i), w j * f j := by
  constructor
  · rintro rfl
    exact ⟨iron_monotone w hw f, cum_iron_le w hw f, cum_iron_eq w hw f⟩
  · rintro ⟨hg, hle, heq⟩
    exact (isIroning_of_cum hg hle heq).iron_eq hw

/-- The characterization with the equalities stated at the last index and at the indices whose
successor has a strictly larger value. -/
theorem iron_eq_of_cum (w : Fin N → ℝ) (hw : ∀ i, 0 < w i) (f g : Fin N → ℝ) (hg : Monotone g)
    (hle : ∀ i, ∑ j ∈ Finset.univ.filter (· ≤ i), w j * g j ≤
      ∑ j ∈ Finset.univ.filter (· ≤ i), w j * f j)
    (hlast : ∀ i : Fin N, (i : ℕ) + 1 = N →
      ∑ j ∈ Finset.univ.filter (· ≤ i), w j * g j =
        ∑ j ∈ Finset.univ.filter (· ≤ i), w j * f j)
    (hsucc : ∀ i j : Fin N, (j : ℕ) = i + 1 → g i < g j →
      ∑ k ∈ Finset.univ.filter (· ≤ i), w k * g k =
        ∑ k ∈ Finset.univ.filter (· ≤ i), w k * f k) :
    iron w f = g := by
  refine (iron_eq_iff w hw f g).2 ⟨hg, hle, fun i hi => ?_⟩
  by_cases hN : (i : ℕ) + 1 = N
  · exact hlast i hN
  · have hlt : (i : ℕ) + 1 < N := by
      have := i.isLt
      omega
    exact hsucc i ⟨i + 1, hlt⟩ rfl (hi _ (Fin.lt_def.2 (Nat.lt_succ_self _)))

/-! ### Block averages and bounds -/

/-- On the level set `{i | iron w f i = c}`, the weighted sum of `f` is `c` times the sum of
the weights. -/
theorem sum_filter_iron_eq (w : Fin N → ℝ) (hw : ∀ i, 0 < w i) (f : Fin N → ℝ) (c : ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i => iron w f i = c), w i * f i =
      c * ∑ i ∈ Finset.univ.filter (fun i => iron w f i = c), w i :=
  (isIroning_iron w hw f).sum_filter_eq c

/-- The ironed value at `i` is the mean of `f`, with the weights `w`, over the indices with the
same ironed value. -/
theorem iron_eq_div (w : Fin N → ℝ) (hw : ∀ i, 0 < w i) (f : Fin N → ℝ) (i : Fin N) :
    iron w f i = (∑ j ∈ Finset.univ.filter (fun j => iron w f j = iron w f i), w j * f j) /
      ∑ j ∈ Finset.univ.filter (fun j => iron w f j = iron w f i), w j := by
  have hpos : 0 < ∑ j ∈ Finset.univ.filter (fun j => iron w f j = iron w f i), w j :=
    Finset.sum_pos (fun j _ => hw j) ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩⟩
  exact eq_div_of_mul_eq hpos.ne' (sum_filter_iron_eq w hw f (iron w f i)).symm

/-- A lower bound of the sequence is a lower bound of its ironing. -/
theorem le_iron (w : Fin N → ℝ) (hw : ∀ i, 0 < w i) (f : Fin N → ℝ) {c : ℝ}
    (hc : ∀ i, c ≤ f i) (i : Fin N) : c ≤ iron w f i :=
  (isIroning_iron w hw f).le_apply hw hc i

/-- An upper bound of the sequence is an upper bound of its ironing. -/
theorem iron_le (w : Fin N → ℝ) (hw : ∀ i, 0 < w i) (f : Fin N → ℝ) {c : ℝ}
    (hc : ∀ i, f i ≤ c) (i : Fin N) : iron w f i ≤ c :=
  (isIroning_iron w hw f).apply_le hw hc i

/-- The ironing is at least the minimum of the sequence. -/
theorem inf'_le_iron (w : Fin N → ℝ) (hw : ∀ i, 0 < w i) (f : Fin N → ℝ) (i : Fin N) :
    Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ f ≤ iron w f i :=
  le_iron w hw f (fun j => Finset.inf'_le f (Finset.mem_univ j)) i

/-- The ironing is at most the maximum of the sequence. -/
theorem iron_le_sup' (w : Fin N → ℝ) (hw : ∀ i, 0 < w i) (f : Fin N → ℝ) (i : Fin N) :
    iron w f i ≤ Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ f :=
  iron_le w hw f (fun j => Finset.le_sup' f (Finset.mem_univ j)) i

/-! ### Constants, factors, and the projection property -/

/-- Adding a constant to the sequence adds it to the ironing. -/
theorem iron_add_const (w : Fin N → ℝ) (hw : ∀ i, 0 < w i) (f : Fin N → ℝ) (c : ℝ) :
    iron w (fun i => f i + c) = fun i => iron w f i + c :=
  ((isIroning_iron w hw f).add_const c).iron_eq hw

/-- Multiplying the sequence by a nonnegative factor multiplies the ironing by it. -/
theorem iron_smul (w : Fin N → ℝ) (hw : ∀ i, 0 < w i) (f : Fin N → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    iron w (c • f) = c • iron w f :=
  ((isIroning_iron w hw f).smul hc).iron_eq hw

/-- Ironing twice is ironing once. -/
theorem iron_iron (w : Fin N → ℝ) (hw : ∀ i, 0 < w i) (f : Fin N → ℝ) :
    iron w (iron w f) = iron w f :=
  iron_of_monotone w _ hw (iron_monotone w hw f)

/-- Against a nondecreasing sequence `x`, the weighted sum of `f` is at most that of its
ironing. -/
theorem sum_mul_le_sum_mul_iron (w : Fin N → ℝ) (hw : ∀ i, 0 < w i) (f : Fin N → ℝ)
    {x : Fin N → ℝ} (hx : Monotone x) :
    ∑ i, w i * x i * f i ≤ ∑ i, w i * x i * iron w f i :=
  (isIroning_iron w hw f).sum_mul_le hx

/-- The ironing of `f` is at least as near to `f` as any nondecreasing sequence, in the weighted
sum of squares. -/
theorem sum_sq_iron_le (w : Fin N → ℝ) (hw : ∀ i, 0 < w i) (f : Fin N → ℝ) {x : Fin N → ℝ}
    (hx : Monotone x) :
    ∑ i, w i * (f i - iron w f i) ^ 2 ≤ ∑ i, w i * (f i - x i) ^ 2 :=
  (isIroning_iron w hw f).sum_sq_le (fun i => (hw i).le) hx

/-! ### Sanity checks -/

/-- A constant sequence is its own ironing. -/
example (w : Fin N → ℝ) (hw : ∀ i, 0 < w i) (c : ℝ) : iron w (fun _ => c) = fun _ => c :=
  iron_of_monotone w _ hw monotone_const

/-- With equal weights the ironing of `(3, 1)` is `(2, 2)`. -/
example : iron ![1, 1] ![3, 1] = ![2, 2] := by
  refine IsIroning.iron_eq (fun i => by fin_cases i <;> simp) ⟨?_, fun x hx => ?_⟩
  · intro i j _
    fin_cases i <;> fin_cases j <;> simp
  · have h := hx (show (0 : Fin 2) ≤ 1 by decide)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith

end FinPartnership

end Auctions
