/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Analysis.SubgradientSandwich

/-!
# The primitive of a monotone function has the function as a subgradient selection

Let `Q : ℝ → ℝ` be monotone on an interval `I` and `c ∈ I`.  The primitive
`w t = ∫ u in c..t, Q u` satisfies the subgradient inequality `w s + Q s * (t - s) ≤ w t` for all
`s t ∈ I` (`Auctions.primitive_add_le_of_monotoneOn`).  Together with the subgradient sandwich
(`Auctions.sub_eq_sub_of_subgradient`) this gives the envelope formula at every point, without
derivatives: a function `U` with subgradient selection `Q` on `I` is
`U t = U c + ∫ u in c..t, Q u` (`Auctions.eq_add_integral_of_subgradient`).

## Main statements

* `Auctions.intervalIntegrable_of_monotoneOn`: a function that is monotone on an interval is
  interval integrable between any two of its points.
* `Auctions.primitive_add_le_of_monotoneOn`: the subgradient inequality for the primitive.
* `Auctions.eq_add_integral_of_subgradient`: the envelope formula.
-/

open MeasureTheory Set

namespace Auctions

variable {I : Set ℝ} {U Q : ℝ → ℝ} {c s t : ℝ}

/-- A function that is monotone on an order connected set is interval integrable between any
two points of the set.

Proof sketch. `hI.uIcc_subset hs ht` gives `uIcc s t ⊆ I`, so `hQ.mono` and
`MonotoneOn.intervalIntegrable`. -/
theorem intervalIntegrable_of_monotoneOn (hQ : MonotoneOn Q I) (hI : I.OrdConnected)
    (hs : s ∈ I) (ht : t ∈ I) : IntervalIntegrable Q volume s t :=
  (hQ.mono (hI.uIcc_subset hs ht)).intervalIntegrable

/-- The integral of a monotone function over `[s, t]` is at least the value at the left end
times the length.

Proof sketch. `intervalIntegral.integral_mono_on hst intervalIntegrable_const
(intervalIntegrable_of_monotoneOn hQ hI hs ht)` with the pointwise bound `Q s ≤ Q u` for
`u ∈ Icc s t` (`hQ hs (hI.out hs ht hu) hu.1`); the left side is
`intervalIntegral.integral_const` (`smul_eq_mul`, `mul_comm`). -/
theorem mul_sub_le_integral_of_monotoneOn (hQ : MonotoneOn Q I) (hI : I.OrdConnected)
    (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) : Q s * (t - s) ≤ ∫ u in s..t, Q u := by
  have h := intervalIntegral.integral_mono_on hst intervalIntegrable_const
    (intervalIntegrable_of_monotoneOn hQ hI hs ht)
    (fun u hu => hQ hs (hI.out hs ht hu) hu.1)
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h

/-- The integral of a monotone function over `[s, t]` is at most the value at the right end
times the length.

Proof sketch. As `mul_sub_le_integral_of_monotoneOn`, with the bound `Q u ≤ Q t` on
`Icc s t`. -/
theorem integral_le_mul_sub_of_monotoneOn (hQ : MonotoneOn Q I) (hI : I.OrdConnected)
    (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) : ∫ u in s..t, Q u ≤ Q t * (t - s) := by
  have h := intervalIntegral.integral_mono_on hst
    (intervalIntegrable_of_monotoneOn hQ hI hs ht) intervalIntegrable_const
    (fun u hu => hQ (hI.out hs ht hu) ht hu.2)
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h

/-- **The primitive of a monotone function has it as a subgradient selection.**

Proof sketch. By `intervalIntegral.integral_interval_sub_left` (integrability from
`intervalIntegrable_of_monotoneOn`), `(∫ u in c..t, Q u) - ∫ u in c..s, Q u = ∫ u in s..t, Q u`.
If `s ≤ t` use `mul_sub_le_integral_of_monotoneOn`.  If `t ≤ s` rewrite with
`intervalIntegral.integral_symm` and use `integral_le_mul_sub_of_monotoneOn` on `[t, s]`:
`∫ u in t..s, Q u ≤ Q s * (s - t)`; `linarith`. -/
theorem primitive_add_le_of_monotoneOn (hQ : MonotoneOn Q I) (hI : I.OrdConnected)
    (hc : c ∈ I) (hs : s ∈ I) (ht : t ∈ I) :
    (∫ u in c..s, Q u) + Q s * (t - s) ≤ ∫ u in c..t, Q u := by
  have hsub : (∫ u in c..t, Q u) - ∫ u in c..s, Q u = ∫ u in s..t, Q u :=
    intervalIntegral.integral_interval_sub_left (intervalIntegrable_of_monotoneOn hQ hI hc ht)
      (intervalIntegrable_of_monotoneOn hQ hI hc hs)
  rcases le_total s t with hst | hts
  · linarith [mul_sub_le_integral_of_monotoneOn hQ hI hs ht hst]
  · rw [intervalIntegral.integral_symm t s] at hsub
    linarith [integral_le_mul_sub_of_monotoneOn hQ hI ht hs hts]

/-- **Envelope formula from the subgradient inequality.**  If `Q` is a subgradient selection
for `U` on the interval `I`, then `U t = U c + ∫ u in c..t, Q u` for all `c t ∈ I`.

Proof sketch. `Q` is monotone on `I` (`monotoneOn_of_subgradient`), so the primitive
`w t = ∫ u in c..t, Q u` has the same subgradient selection (`primitive_add_le_of_monotoneOn`).
`sub_eq_sub_of_subgradient hI hU hw hc ht` gives `U t - w t = U c - w c`, and `w c = 0` by
`intervalIntegral.integral_same`. -/
theorem eq_add_integral_of_subgradient (hI : I.OrdConnected)
    (hU : ∀ s ∈ I, ∀ t ∈ I, U s + Q s * (t - s) ≤ U t) (hc : c ∈ I) (ht : t ∈ I) :
    U t = U c + ∫ u in c..t, Q u := by
  have hQ := monotoneOn_of_subgradient hU
  have hw : ∀ s ∈ I, ∀ t ∈ I, (∫ u in c..s, Q u) + Q s * (t - s) ≤ ∫ u in c..t, Q u :=
    fun s hs t ht => primitive_add_le_of_monotoneOn hQ hI hc hs ht
  have h := sub_eq_sub_of_subgradient hI hU hw hc ht
  rw [intervalIntegral.integral_same] at h
  linarith

end Auctions
