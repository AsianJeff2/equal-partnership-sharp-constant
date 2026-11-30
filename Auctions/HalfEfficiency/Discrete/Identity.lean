/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.Discrete.Model

/-!
# The buyer-wise decomposition of the discrete Lagrangian

For a discrete trade rule `x` with no trade when `b ≤ s`,

`dGains N f g x + α * dSurplus N f g x - β * dFirstBest N f g = ∑ b ∈ range N, g b * H f α β b x`

(`Discrete.dGains_add_mul_dSurplus_sub`).  No sign condition on `f`, `g`, `x`, `α`, `β` is
needed; the hypothesis on `x` is (the paper states the identity without it).  Consequently, if
the buyer's masses are nonnegative and every `H f α (1 / 2) b x` is nonnegative, the discrete
Lagrangian is at least half of the discrete first best (`Discrete.half_dFirstBest_le`).

The proof exchanges the order of summation three times: the square `s, b < N` reduces to the
triangle `s < b < N` because both `x s b` and `max (b - s) 0` vanish off it, and the two
information rents become the two inner sums of `H`.
-/

open Finset

namespace Auctions

namespace BilateralTrade

namespace Discrete

/-- A sum over the square reduces to the triangle `s < b` when the summand vanishes for
`b ≤ s`. -/
theorem sum_range_sum_range_of_le {N : ℕ} {w : ℕ → ℕ → ℝ} (hw : ∀ s b, b ≤ s → w s b = 0) :
    ∑ s ∈ range N, ∑ b ∈ range N, w s b = ∑ b ∈ range N, ∑ s ∈ range b, w s b := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  refine (Finset.sum_subset (range_subset_range.2 (mem_range.1 hb).le) fun s _ hs => ?_).symm
  exact hw s b (not_lt.1 fun h => hs (mem_range.2 h))


/-- Exchange of the order of summation over the triangle `s < s' < b`. -/
theorem sum_range_sum_Ioo_comm (b : ℕ) (w : ℕ → ℕ → ℝ) :
    ∑ s ∈ range b, ∑ s' ∈ Ioo s b, w s s' = ∑ s' ∈ range b, ∑ s ∈ range s', w s s' := by
  refine Finset.sum_comm' fun s s' => ?_
  simp only [mem_range, mem_Ioo]
  omega


/-- Exchange of the order of summation over the triangle `b' < b < N`. -/
theorem sum_range_sum_range_comm (N : ℕ) (w : ℕ → ℕ → ℝ) :
    ∑ b ∈ range N, ∑ b' ∈ range b, w b' b = ∑ b' ∈ range N, ∑ b ∈ Ioo b' N, w b' b := by
  refine Finset.sum_comm' fun b b' => ?_
  simp only [mem_range, mem_Ioo]
  omega

variable {N : ℕ} {f g : ℕ → ℝ} {x : ℕ → ℕ → ℝ} {α β : ℝ}

/-- The row function with the two information rents collected: the seller's rent at `(s, b)`
is `x s b * cum f s`, and the buyer's rent is paid on every row `b' < b`. -/
theorem H_eq (f : ℕ → ℝ) (α β : ℝ) (b : ℕ) (x : ℕ → ℕ → ℝ) :
    H f α β b x = (1 + α) * ∑ s ∈ range b, x s b * (f s * ((b : ℝ) - s))
      - β * ∑ s ∈ range b, f s * ((b : ℝ) - s)
      - α * ∑ s ∈ range b, x s b * cum f s
      - α * ∑ b' ∈ range b, ∑ s ∈ range b', f s * x s b' := by
  have h3 : ∑ s ∈ range b, f s * ∑ s' ∈ Ioo s b, x s' b = ∑ s' ∈ range b, x s' b * cum f s' := by
    simp only [Finset.mul_sum]
    rw [sum_range_sum_Ioo_comm b (fun s s' => f s * x s' b)]
    refine sum_congr rfl fun s' _ => ?_
    rw [cum, Finset.mul_sum]
    exact sum_congr rfl fun s _ => mul_comm _ _
  have h4 : ∑ s ∈ range b, f s * ∑ b' ∈ Ioo s b, x s b'
      = ∑ b' ∈ range b, ∑ s ∈ range b', f s * x s b' := by
    simp only [Finset.mul_sum]
    exact sum_range_sum_Ioo_comm b (fun s b' => f s * x s b')
  rw [← h3, ← h4, H, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact sum_congr rfl fun s _ => by ring

/-- The discrete gains as a sum over the triangle `s < b`. -/
theorem dGains_eq (hx : ∀ s b, b ≤ s → x s b = 0) :
    dGains N f g x = ∑ b ∈ range N, g b * ∑ s ∈ range b, x s b * (f s * ((b : ℝ) - s)) := by
  rw [dGains, sum_range_sum_range_of_le fun s b h => by rw [hx s b h, zero_mul]]
  refine sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun s _ => by ring

/-- The discrete first best as a sum over the triangle `s < b`. -/
theorem dFirstBest_eq (N : ℕ) (f g : ℕ → ℝ) :
    dFirstBest N f g = ∑ b ∈ range N, g b * ∑ s ∈ range b, f s * ((b : ℝ) - s) := by
  rw [dFirstBest, sum_range_sum_range_of_le fun s b h => by
    rw [max_eq_right (sub_nonpos.2 (Nat.cast_le.2 h)), mul_zero]]
  refine sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [max_eq_left (sub_nonneg.2 (Nat.cast_le.2 (mem_range.1 hs).le))]
  ring

/-- The buyer's information rent, summed over the rows: the mass above `b` pays for the trade
at `(s, b)`. -/
theorem sum_mul_sum_range_eq_tail (N : ℕ) (f g : ℕ → ℝ) (x : ℕ → ℕ → ℝ) :
    ∑ b ∈ range N, g b * ∑ b' ∈ range b, ∑ s ∈ range b', f s * x s b'
      = ∑ b ∈ range N, ∑ s ∈ range b, x s b * (f s * tail N g b) := by
  calc ∑ b ∈ range N, g b * ∑ b' ∈ range b, ∑ s ∈ range b', f s * x s b'
      = ∑ b ∈ range N, ∑ b' ∈ range b, g b * ∑ s ∈ range b', f s * x s b' :=
        sum_congr rfl fun b _ => Finset.mul_sum _ _ _
    _ = ∑ b' ∈ range N, ∑ b ∈ Ioo b' N, g b * ∑ s ∈ range b', f s * x s b' :=
        sum_range_sum_range_comm N (fun b' b => g b * ∑ s ∈ range b', f s * x s b')
    _ = ∑ b ∈ range N, ∑ s ∈ range b, x s b * (f s * tail N g b) := by
        refine sum_congr rfl fun b' _ => ?_
        rw [← Finset.sum_mul, Finset.mul_sum]
        simp only [tail]
        exact sum_congr rfl fun s _ => by ring

/-- The discrete virtual surplus as the gains minus the two information rents, over the
triangle `s < b`. -/
theorem dSurplus_eq (hx : ∀ s b, b ≤ s → x s b = 0) :
    dSurplus N f g x = dGains N f g x
      - ∑ b ∈ range N, ∑ s ∈ range b, x s b * (f s * tail N g b)
      - ∑ b ∈ range N, g b * ∑ s ∈ range b, x s b * cum f s := by
  rw [dGains_eq hx, dSurplus, sum_range_sum_range_of_le fun s b h => by rw [hx s b h, zero_mul],
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact sum_congr rfl fun s _ => by ring

/-- The buyer-weighted sum of the row functions, term by term. -/
theorem sum_mul_H_eq (N : ℕ) (f g : ℕ → ℝ) (α β : ℝ) (x : ℕ → ℕ → ℝ) :
    ∑ b ∈ range N, g b * H f α β b x
      = (1 + α) * (∑ b ∈ range N, g b * ∑ s ∈ range b, x s b * (f s * ((b : ℝ) - s)))
        - β * (∑ b ∈ range N, g b * ∑ s ∈ range b, f s * ((b : ℝ) - s))
        - α * (∑ b ∈ range N, g b * ∑ s ∈ range b, x s b * cum f s)
        - α * (∑ b ∈ range N, g b * ∑ b' ∈ range b, ∑ s ∈ range b', f s * x s b') := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [H_eq]
  ring

/-- **The buyer-wise decomposition.**  For a discrete trade rule with no trade when `b ≤ s`,
the Lagrangian `dGains + α * dSurplus - β * dFirstBest` is the buyer-weighted sum of the row
functions `H`. -/
theorem dGains_add_mul_dSurplus_sub (hx : ∀ s b, b ≤ s → x s b = 0) :
    dGains N f g x + α * dSurplus N f g x - β * dFirstBest N f g
      = ∑ b ∈ range N, g b * H f α β b x := by
  rw [sum_mul_H_eq, sum_mul_sum_range_eq_tail, dSurplus_eq hx, dGains_eq hx, dFirstBest_eq]
  ring

/-- If the buyer's masses are nonnegative and every row function at `β = 1 / 2` is
nonnegative, the discrete Lagrangian is at least half of the discrete first best. -/
theorem half_dFirstBest_le (hg : ∀ b, 0 ≤ g b) (hx : ∀ s b, b ≤ s → x s b = 0)
    (hH : ∀ b, 0 ≤ H f α (1 / 2) b x) :
    dFirstBest N f g / 2 ≤ dGains N f g x + α * dSurplus N f g x := by
  have h := dGains_add_mul_dSurplus_sub (N := N) (f := f) (g := g) (α := α) (β := 1 / 2) hx
  have h0 : 0 ≤ ∑ b ∈ range N, g b * H f α (1 / 2) b x :=
    sum_nonneg fun b _ => mul_nonneg (hg b) (hH b)
  linarith

/-- At `α = 0` the rule that trades whenever `s < b` is a certificate, for any nonnegative
masses: the certificate property is not void there.

Proof sketch. With `x s b = if s < b then 1 else 0` and `α = 0`, `H f 0 (1 / 2) b x =
∑ s ∈ range b, f s * ((b - s) * (1 - 1 / 2))` (the two inner sums are multiplied by `0`;
`if_pos (mem_range.1 hs)`), a sum of nonnegative terms (`Finset.sum_nonneg`, `Nat.cast_le`). -/
theorem H_zero_half_indicator_nonneg {f : ℕ → ℝ} (hf : ∀ s, 0 ≤ f s) (b : ℕ) :
    0 ≤ H f 0 (1 / 2) b fun s b => if s < b then 1 else 0 := by
  rw [H]
  refine sum_nonneg fun s hs => mul_nonneg (hf s) ?_
  have hsb : (s : ℝ) ≤ b := Nat.cast_le.2 (mem_range.1 hs).le
  simp only [mem_range.1 hs, ite_true]
  nlinarith

end Discrete

end BilateralTrade

end Auctions
