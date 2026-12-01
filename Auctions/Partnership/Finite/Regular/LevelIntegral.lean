/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Finite.Regular.Levels
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Integration over the level

The difference `levelDiff x y` of two level indicators is integrable for Lebesgue measure on
the line, with integral `x - y`, and its absolute value has integral `|x - y|`
(`integral_levelDiff`, `integral_abs_levelDiff`).  Consequently, for matrices `K₀`, `K₁` with
row sums one, a difference of entries of `K₀ α` and `K₁ β` is the integral over the level `t` of
the same difference for the level indicators of `α` and `β` (`integral_mulVec_level_sub`).

`sum_abs_le_of_forall_level`: if for every level `t`

  `κ * ∑ i, ∑ j, p i * q j * |(K₀ (level α t)) i - (K₁ (level β t)) j| ≤
     ∑ i, ∑ j, p i * q j * |level α t i - level β t j|`,

then the same inequality holds with `α`, `β` in place of their level indicators.  Here `p`, `q`
and `κ` are nonnegative; no monotonicity is used.
-/

open MeasureTheory Set

namespace Auctions

namespace FinPartnership

variable {n m : ℕ}

/-- For `y ≤ x` the difference of the indicators is the indicator function of `[y, x)`. -/
theorem levelDiff_eq_indicator {x y : ℝ} (hyx : y ≤ x) :
    levelDiff x y = (Ico y x).indicator 1 := by
  funext t
  rw [levelDiff_of_le hyx]
  simp [Set.indicator_apply, Set.mem_Ico]

/-- The difference of two level indicators is integrable on the line.

Proof sketch.  `le_total y x`.  If `y ≤ x`, rewrite with `levelDiff_eq_indicator`:
`(integrableOn_const (by simp)).integrable_indicator measurableSet_Ico` (the volume of `Ico y x`
is finite, `Real.volume_Ico`).  If `x ≤ y`, the function is `fun t => -levelDiff y x t`
(`levelDiff_swap`), integrable by the first case and `Integrable.neg`. -/
theorem integrable_levelDiff (x y : ℝ) : Integrable (levelDiff x y) := by
  have key : ∀ {x y : ℝ}, y ≤ x → Integrable (levelDiff x y) := by
    intro x y hyx
    rw [levelDiff_eq_indicator hyx]
    exact (integrableOn_const (by simp [Real.volume_Ico])).integrable_indicator measurableSet_Ico
  rcases le_total y x with h | h
  · exact key h
  · have : levelDiff x y = fun t => -levelDiff y x t := funext (levelDiff_swap x y)
    rw [this]
    exact (key h).neg

/-- The integral over the level of the difference of two level indicators is the difference of
the two numbers.

Proof sketch.  `le_total y x`.  If `y ≤ x`: `levelDiff_eq_indicator`,
`integral_indicator_one measurableSet_Ico` and `Real.volume_real_Ico_of_le`.  If `x ≤ y`:
`levelDiff_swap`, `integral_neg`, the first case, `neg_sub`. -/
theorem integral_levelDiff (x y : ℝ) : ∫ t, levelDiff x y t = x - y := by
  have key : ∀ {x y : ℝ}, y ≤ x → ∫ t, levelDiff x y t = x - y := by
    intro x y hyx
    rw [levelDiff_eq_indicator hyx, integral_indicator_one measurableSet_Ico,
      Real.volume_real_Ico_of_le hyx]
  rcases le_total y x with h | h
  · exact key h
  · simp_rw [levelDiff_swap x y]
    rw [integral_neg, key h, neg_sub]

/-- The integral over the level of the distance of two level indicators is the distance of the
two numbers.

Proof sketch.  `le_total y x`.  If `y ≤ x`: by `levelDiff_eq_indicator` the integrand is
`|(Ico y x).indicator 1 t| = (Ico y x).indicator 1 t` (the indicator is nonnegative,
`abs_of_nonneg`, `Set.indicator_nonneg`), so the integral is `x - y = |x - y|`
(`integral_indicator_one`, `Real.volume_real_Ico_of_le`, `abs_of_nonneg`).  If `x ≤ y`:
`levelDiff_swap`, `abs_neg`, the first case and `abs_sub_comm`. -/
theorem integral_abs_levelDiff (x y : ℝ) : ∫ t, |levelDiff x y t| = |x - y| := by
  have key : ∀ {x y : ℝ}, y ≤ x → ∫ t, |levelDiff x y t| = |x - y| := by
    intro x y hyx
    have h1 : (fun t => |levelDiff x y t|) = (Ico y x).indicator 1 := by
      rw [levelDiff_eq_indicator hyx]
      funext t
      exact abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) t)
    rw [h1, integral_indicator_one measurableSet_Ico, Real.volume_real_Ico_of_le hyx,
      abs_of_nonneg (sub_nonneg.2 hyx)]
  rcases le_total y x with h | h
  · exact key h
  · simp_rw [levelDiff_swap x y, abs_neg]
    rw [key h, abs_sub_comm]

section Matrix

variable {K₀ : Matrix (Fin n) (Fin n) ℝ} {K₁ : Matrix (Fin m) (Fin m) ℝ}

/-- The difference of an entry of `K₀ (level α t)` and an entry of `K₁ (level β t)`, as a
function of the level `t`, is a weighted sum of differences of level indicators. -/
theorem mulVec_level_sub_eq (hK₀ : ∀ i, ∑ l, K₀ i l = 1) (hK₁ : ∀ j, ∑ l, K₁ j l = 1)
    {α : Fin n → ℝ} {β : Fin m → ℝ} {i : Fin n} {j : Fin m} :
    (fun t : ℝ => K₀.mulVec (level α t) i - K₁.mulVec (level β t) j) =
      fun t => ∑ l, ∑ l', K₀ i l * K₁ j l' * levelDiff (α l) (β l') t := by
  funext t
  rw [mulVec_sub_mulVec hK₀ hK₁]
  rfl

/-- The difference of an entry of `K₀ (level α t)` and an entry of `K₁ (level β t)` is
integrable in the level `t`.

Proof sketch.  By `mulVec_sub_mulVec hK₀ hK₁ (level α t) (level β t) i j` and `level_sub_level`
the function is `fun t => ∑ l, ∑ l', K₀ i l * K₁ j l' * levelDiff (α l) (β l') t`
(`funext`); `integrable_finsetSum` twice and `(integrable_levelDiff _ _).const_mul _`. -/
theorem integrable_mulVec_level_sub (hK₀ : ∀ i, ∑ l, K₀ i l = 1) (hK₁ : ∀ j, ∑ l, K₁ j l = 1)
    (α : Fin n → ℝ) (β : Fin m → ℝ) (i : Fin n) (j : Fin m) :
    Integrable fun t : ℝ => K₀.mulVec (level α t) i - K₁.mulVec (level β t) j := by
  rw [mulVec_level_sub_eq hK₀ hK₁]
  exact integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun l' _ =>
    (integrable_levelDiff _ _).const_mul _

/-- The integral over the level of the difference of an entry of `K₀ (level α t)` and an entry
of `K₁ (level β t)` is the difference of the entries of `K₀ α` and `K₁ β`.

Proof sketch.  Rewrite the integrand as in `integrable_mulVec_level_sub`; `integral_finsetSum`
twice (integrability as there), `integral_const_mul`, `integral_levelDiff`; the result is the
right side of `mulVec_sub_mulVec hK₀ hK₁ α β i j`. -/
theorem integral_mulVec_level_sub (hK₀ : ∀ i, ∑ l, K₀ i l = 1) (hK₁ : ∀ j, ∑ l, K₁ j l = 1)
    (α : Fin n → ℝ) (β : Fin m → ℝ) (i : Fin n) (j : Fin m) :
    ∫ t, (K₀.mulVec (level α t) i - K₁.mulVec (level β t) j) =
      K₀.mulVec α i - K₁.mulVec β j := by
  rw [mulVec_level_sub_eq hK₀ hK₁, mulVec_sub_mulVec hK₀ hK₁ α β i j,
    integral_finsetSum _ fun l _ => integrable_finsetSum _ fun l' _ =>
      (integrable_levelDiff _ _).const_mul _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ fun l' _ => (integrable_levelDiff _ _).const_mul _]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [integral_const_mul, integral_levelDiff]

/-- The distance of an entry of `K₀ α` and an entry of `K₁ β` is at most the integral over the
level of the distance of the entries for the level indicators. -/
theorem abs_mulVec_sub_le_integral (hK₀ : ∀ i, ∑ l, K₀ i l = 1) (hK₁ : ∀ j, ∑ l, K₁ j l = 1)
    (α : Fin n → ℝ) (β : Fin m → ℝ) (i : Fin n) (j : Fin m) :
    |K₀.mulVec α i - K₁.mulVec β j| ≤
      ∫ t, |K₀.mulVec (level α t) i - K₁.mulVec (level β t) j| := by
  rw [← integral_mulVec_level_sub hK₀ hK₁ α β i j]
  exact abs_integral_le_integral_abs

end Matrix

/-- The expected distance of the level indicators is integrable in the level.

Proof sketch.  `level_sub_level`; `integrable_finsetSum` twice and
`(integrable_levelDiff _ _).abs.const_mul _`. -/
theorem integrable_sum_abs_level_sub (p : Fin n → ℝ) (q : Fin m → ℝ) (α : Fin n → ℝ)
    (β : Fin m → ℝ) :
    Integrable fun t : ℝ => ∑ i, ∑ j, p i * q j * |level α t i - level β t j| :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_levelDiff (α i) (β j)).abs.const_mul (p i * q j)

/-- The integral over the level of the expected distance of the level indicators is the expected
distance of the two sequences.

Proof sketch.  `integral_finsetSum` twice (integrability of each term as in
`integrable_sum_abs_level_sub`), `integral_const_mul`, `level_sub_level` and
`integral_abs_levelDiff`. -/
theorem integral_sum_abs_level_sub (p : Fin n → ℝ) (q : Fin m → ℝ) (α : Fin n → ℝ)
    (β : Fin m → ℝ) :
    ∫ t, ∑ i, ∑ j, p i * q j * |level α t i - level β t j| =
      ∑ i, ∑ j, p i * q j * |α i - β j| := by
  simp_rw [level_sub_level]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_levelDiff (α i) (β j)).abs.const_mul (p i * q j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ =>
    (integrable_levelDiff (α i) (β j)).abs.const_mul (p i * q j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_abs_levelDiff]

/-- Integration of an inequality between level indicators.  Let `K₀`, `K₁` have row sums one and
let `p`, `q`, `κ` be nonnegative.  If at every level `t` the expected distance of the images of
the level indicators, times `κ`, is at most the expected distance of the level indicators, then
the expected distance of `K₀ α` and `K₁ β`, times `κ`, is at most the expected distance of `α`
and `β`.

Proof sketch.  With `D i j t = K₀.mulVec (level α t) i - K₁.mulVec (level β t) j`:
`|K₀.mulVec α i - K₁.mulVec β j| ≤ ∫ t, |D i j t|` (`abs_mulVec_sub_le_integral`); multiply by
`p i * q j ≥ 0`, add, multiply by `κ ≥ 0`.  Move the sums and constants inside the integral
(`integral_finsetSum`, `integral_const_mul`, integrability from
`(integrable_mulVec_level_sub hK₀ hK₁ α β i j).abs`), apply `integral_mono` with the hypothesis
`h` and `integrable_sum_abs_level_sub`, and conclude with `integral_sum_abs_level_sub`. -/
theorem sum_abs_le_of_forall_level {K₀ : Matrix (Fin n) (Fin n) ℝ}
    {K₁ : Matrix (Fin m) (Fin m) ℝ} (hK₀ : ∀ i, ∑ l, K₀ i l = 1) (hK₁ : ∀ j, ∑ l, K₁ j l = 1)
    {p : Fin n → ℝ} {q : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) {κ : ℝ}
    (hκ : 0 ≤ κ) (α : Fin n → ℝ) (β : Fin m → ℝ)
    (h : ∀ t : ℝ,
      κ * ∑ i, ∑ j, p i * q j * |K₀.mulVec (level α t) i - K₁.mulVec (level β t) j| ≤
        ∑ i, ∑ j, p i * q j * |level α t i - level β t j|) :
    κ * ∑ i, ∑ j, p i * q j * |K₀.mulVec α i - K₁.mulVec β j| ≤
      ∑ i, ∑ j, p i * q j * |α i - β j| := by
  have hI : ∀ i j, Integrable fun t : ℝ =>
      p i * q j * |K₀.mulVec (level α t) i - K₁.mulVec (level β t) j| := fun i j =>
    (integrable_mulVec_level_sub hK₀ hK₁ α β i j).abs.const_mul _
  have hS : Integrable fun t : ℝ =>
      ∑ i, ∑ j, p i * q j * |K₀.mulVec (level α t) i - K₁.mulVec (level β t) j| :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j
  calc κ * ∑ i, ∑ j, p i * q j * |K₀.mulVec α i - K₁.mulVec β j|
      ≤ κ * ∑ i, ∑ j, p i * q j *
          ∫ t, |K₀.mulVec (level α t) i - K₁.mulVec (level β t) j| := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun j _ => ?_) hκ
        exact mul_le_mul_of_nonneg_left (abs_mulVec_sub_le_integral hK₀ hK₁ α β i j)
          (mul_nonneg (hp i) (hq j))
    _ = ∫ t, κ * ∑ i, ∑ j, p i * q j *
          |K₀.mulVec (level α t) i - K₁.mulVec (level β t) j| := by
        rw [integral_const_mul,
          integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => hI i j]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul]
    _ ≤ ∫ t, ∑ i, ∑ j, p i * q j * |level α t i - level β t j| :=
        integral_mono (hS.const_mul κ) (integrable_sum_abs_level_sub p q α β) h
    _ = ∑ i, ∑ j, p i * q j * |α i - β j| := integral_sum_abs_level_sub p q α β

/-! ### Sanity checks -/

/-- The difference of the indicators of `t < 1` and `t < 0` is the indicator of `[0, 1)`. -/
example : levelDiff 1 0 = (Ico (0 : ℝ) 1).indicator 1 :=
  levelDiff_eq_indicator zero_le_one

/-- With identity matrices the hypothesis of `sum_abs_le_of_forall_level` holds with `κ = 1`,
and the conclusion is an equality of the two sides. -/
example (p : Fin n → ℝ) (q : Fin m → ℝ) (α : Fin n → ℝ) (β : Fin m → ℝ) (t : ℝ) :
    1 * ∑ i, ∑ j, p i * q j * |(1 : Matrix (Fin n) (Fin n) ℝ).mulVec (level α t) i -
        (1 : Matrix (Fin m) (Fin m) ℝ).mulVec (level β t) j| ≤
      ∑ i, ∑ j, p i * q j * |level α t i - level β t j| := by
  simp

end FinPartnership

end Auctions
