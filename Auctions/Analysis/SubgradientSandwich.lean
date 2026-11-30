/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib

/-!
# Two functions with a common subgradient selection differ by a constant

Let `I` be an interval of real numbers and `U w Q : ℝ → ℝ`.  Suppose `Q` is a *subgradient
selection* on `I` for both `U` and `w`:

`U s + Q s * (t - s) ≤ U t` and `w s + Q s * (t - s) ≤ w t` for all `s t ∈ I`.

Then `U - w` is constant on `I` (`Auctions.sub_eq_sub_of_subgradient`).  No differentiability,
continuity or measurability is assumed, and the conclusion holds at every point of `I`, not
almost every point.  This is the real-analysis core of payoff equivalence: it replaces the
envelope-theorem argument `U t = U a + ∫ Q`.

## Proof

For `s ≤ t` in `I`, both `U t - U s` and `w t - w s` lie in `[Q s * (t - s), Q t * (t - s)]`.
Hence `Q` is monotone and `D = U - w` satisfies `|D t - D s| ≤ (Q t - Q s) * (t - s)`.
Splitting `[s, t]` into `N` equal parts and telescoping gives
`|D t - D s| ≤ (Q t - Q s) * (t - s) / N` for every `N ≥ 1`, so `D t = D s`.

## Main statements

* `Auctions.monotoneOn_of_subgradient`: a subgradient selection is monotone.
* `Auctions.abs_sub_sub_le_of_subgradient`: the one-step bound.
* `Auctions.abs_sub_sub_le_div_of_subgradient`: the bound after `N` subdivisions.
* `Auctions.sub_eq_sub_of_subgradient`: `U - w` is constant.
-/

open Set

namespace Auctions

variable {I : Set ℝ} {U w Q : ℝ → ℝ} {s t : ℝ}

/-- If `Q` is a subgradient selection for `U` on `I`, then for `s t ∈ I` the increment
`U t - U s` lies between `Q s * (t - s)` and `Q t * (t - s)`.

Proof sketch. The lower bound is the hypothesis at `(s, t)`; the upper bound is the hypothesis
at `(t, s)` rearranged (`linarith` after `ring_nf`). -/
theorem sub_mem_Icc_of_subgradient
    (hU : ∀ s ∈ I, ∀ t ∈ I, U s + Q s * (t - s) ≤ U t) (hs : s ∈ I) (ht : t ∈ I) :
    U t - U s ∈ Icc (Q s * (t - s)) (Q t * (t - s)) := by
  have h1 := hU s hs t ht
  have h2 := hU t ht s hs
  constructor <;> linarith

/-- A subgradient selection is monotone.

Proof sketch. For `s < t` in `I`, `sub_mem_Icc_of_subgradient` gives
`Q s * (t - s) ≤ Q t * (t - s)`; cancel `t - s > 0` (`le_of_mul_le_mul_right`). -/
theorem monotoneOn_of_subgradient
    (hU : ∀ s ∈ I, ∀ t ∈ I, U s + Q s * (t - s) ≤ U t) : MonotoneOn Q I := by
  intro a ha b hb hab
  rcases hab.lt_or_eq with hlt | rfl
  · have h := sub_mem_Icc_of_subgradient hU ha hb
    exact le_of_mul_le_mul_right (h.1.trans h.2) (sub_pos.2 hlt)
  · exact le_rfl

/-- One-step bound: if `Q` is a subgradient selection for both `U` and `w` on `I`, then for
`s t ∈ I` the difference `D = U - w` moves by at most `(Q t - Q s) * (t - s)`.

Proof sketch. By `sub_mem_Icc_of_subgradient` both increments lie in the same interval of
length `(Q t - Q s) * (t - s)`; conclude with `abs_le` and `linarith`. -/
theorem abs_sub_sub_le_of_subgradient
    (hU : ∀ s ∈ I, ∀ t ∈ I, U s + Q s * (t - s) ≤ U t)
    (hw : ∀ s ∈ I, ∀ t ∈ I, w s + Q s * (t - s) ≤ w t) (hs : s ∈ I) (ht : t ∈ I) :
    |(U t - w t) - (U s - w s)| ≤ (Q t - Q s) * (t - s) := by
  have hU' := sub_mem_Icc_of_subgradient hU hs ht
  have hw' := sub_mem_Icc_of_subgradient hw hs ht
  rw [abs_le]
  constructor <;> nlinarith [hU'.1, hU'.2, hw'.1, hw'.2]

/-- Bound after `N` subdivisions: on an order-connected set the one-step bound improves by a
factor `N`.

Proof sketch. Put `x k = s + k * ((t - s) / N)` for `k ≤ N`; each `x k` lies in `Set.Icc s t`,
hence in `I` (`Set.OrdConnected.out`).  With `D = U - w`,
`D t - D s = ∑ k ∈ Finset.range N, (D (x (k + 1)) - D (x k))` (`Finset.sum_range_sub`), so by
`Finset.abs_sum_le_sum_abs` and `abs_sub_sub_le_of_subgradient`,
`|D t - D s| ≤ ∑ k ∈ Finset.range N, (Q (x (k + 1)) - Q (x k)) * ((t - s) / N)`, which
telescopes (`Finset.sum_mul`, `Finset.sum_range_sub`) to `(Q t - Q s) * ((t - s) / N)`. -/
theorem abs_sub_sub_le_div_of_subgradient (hI : I.OrdConnected)
    (hU : ∀ s ∈ I, ∀ t ∈ I, U s + Q s * (t - s) ≤ U t)
    (hw : ∀ s ∈ I, ∀ t ∈ I, w s + Q s * (t - s) ≤ w t) (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t)
    {N : ℕ} (hN : 0 < N) :
    |(U t - w t) - (U s - w s)| ≤ (Q t - Q s) * (t - s) / N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set h := (t - s) / N with hh
  have h0 : 0 ≤ h := div_nonneg (sub_nonneg.2 hst) hNpos.le
  let x : ℕ → ℝ := fun k => s + k * h
  have hxN : x N = t := by
    simp only [x, hh]; field_simp; ring
  have hx0 : x 0 = s := by simp [x]
  have hxI : ∀ k ≤ N, x k ∈ I := by
    intro k hk
    apply hI.out hs ht
    constructor
    · simp only [x]; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    · have hk' : (k : ℝ) ≤ N := Nat.cast_le.2 hk
      have : (k : ℝ) * h ≤ N * h := mul_le_mul_of_nonneg_right hk' h0
      have hNh : (N : ℝ) * h = t - s := by rw [hh]; field_simp
      simp only [x]; linarith
  have hstep : ∀ k, x (k + 1) - x k = h := by
    intro k; simp only [x]; push_cast; ring
  let D : ℝ → ℝ := fun r => U r - w r
  have htel : D t - D s = ∑ k ∈ Finset.range N, (D (x (k + 1)) - D (x k)) := by
    rw [Finset.sum_range_sub (fun k => D (x k)), hxN, hx0]
  have hQtel : ∑ k ∈ Finset.range N, (Q (x (k + 1)) - Q (x k)) = Q t - Q s := by
    rw [Finset.sum_range_sub (fun k => Q (x k)), hxN, hx0]
  have key : |D t - D s| ≤ (Q t - Q s) * h := by
    rw [htel, ← hQtel, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hk : k < N := Finset.mem_range.1 hk
    have := abs_sub_sub_le_of_subgradient hU hw (hxI k hk.le) (hxI (k + 1) hk)
    rwa [hstep k] at this
  simpa [D, hh, mul_div_assoc] using key

/-- **Subgradient sandwich.** If `Q` is a subgradient selection on an order-connected set `I`
for both `U` and `w`, then `U - w` is constant on `I`.

Proof sketch. By symmetry assume `s ≤ t` (`le_total`).  By
`abs_sub_sub_le_div_of_subgradient`, `|D t - D s| ≤ C / N` for all `N ≥ 1` with
`C = (Q t - Q s) * (t - s)`; let `N → ∞` (`tendsto_const_div_atTop_nhds_zero_nat` and
`ge_of_tendsto` with `Filter.eventually_gt_atTop 0`, or the Archimedean property via
`exists_nat_gt`) to get `|D t - D s| ≤ 0`. -/
theorem sub_eq_sub_of_subgradient (hI : I.OrdConnected)
    (hU : ∀ s ∈ I, ∀ t ∈ I, U s + Q s * (t - s) ≤ U t)
    (hw : ∀ s ∈ I, ∀ t ∈ I, w s + Q s * (t - s) ≤ w t) (hs : s ∈ I) (ht : t ∈ I) :
    U t - w t = U s - w s := by
  suffices H : ∀ {s t : ℝ}, s ∈ I → t ∈ I → s ≤ t → U t - w t = U s - w s by
    rcases le_total s t with h | h
    · exact H hs ht h
    · exact (H ht hs h).symm
  intro s t hs ht hst
  have hlim := tendsto_const_div_atTop_nhds_zero_nat ((Q t - Q s) * (t - s))
  have hle : |(U t - w t) - (U s - w s)| ≤ 0 :=
    ge_of_tendsto hlim ((Filter.eventually_gt_atTop 0).mono fun N hN =>
      abs_sub_sub_le_div_of_subgradient hI hU hw hs ht hst hN)
  exact sub_eq_zero.1 (abs_nonpos_iff.1 hle)

/-- Form of the subgradient sandwich used for payoff equivalence: there is a constant `C` with
`U t = w t + C` on `I`.

Proof sketch. If `I` is empty take `C = 0`; otherwise pick `s₀ ∈ I` and
`C = U s₀ - w s₀`, and use `sub_eq_sub_of_subgradient`. -/
theorem exists_eq_add_of_subgradient (hI : I.OrdConnected)
    (hU : ∀ s ∈ I, ∀ t ∈ I, U s + Q s * (t - s) ≤ U t)
    (hw : ∀ s ∈ I, ∀ t ∈ I, w s + Q s * (t - s) ≤ w t) :
    ∃ C : ℝ, ∀ t ∈ I, U t = w t + C := by
  rcases I.eq_empty_or_nonempty with hI0 | ⟨s₀, hs₀⟩
  · exact ⟨0, by simp [hI0]⟩
  · refine ⟨U s₀ - w s₀, fun t ht => ?_⟩
    have := sub_eq_sub_of_subgradient hI hU hw hs₀ ht
    linarith

/-- Sanity check: `U t = t ^ 2 + 1` and `w t = t ^ 2` share the subgradient selection
`Q s = 2 * s`. -/
example (s t : ℝ) : (s ^ 2 + 1) + 2 * s * (t - s) ≤ t ^ 2 + 1 := by
  nlinarith [sq_nonneg (t - s)]

end Auctions
