/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.Certificate.DecayProd

/-!
# The comparison sequence: constant virtual cost

For `0 < z < 1` and `a = 1 - z`, the *comparison sequence* `cmpCum a k` is the cumulative
sequence, normalized to `1` at index `1`, whose consecutive ratios are
`cmpCum a k (j + 1) / cmpCum a k j = (k + 1 - j) / (k + 1 - j - a)` for `j ≤ k`.  It is the
cumulative sequence of a seller whose virtual cost is constant, equal to `k + z` in units of
`1 + α` (with `z = (1 + α)⁻¹`).  For this sequence the virtual sequence at `k + 1` and the splice
gap at `k` have finite closed forms, and both are on the right side of the thresholds that
matter: the virtual sequence stays below `1`, and the splice gap is nonnegative.

## Main definitions

* `Discrete.cmpCum a k j`: the comparison sequence `decayProd a (k + 1 - j) / decayProd a k`.
* `Discrete.conv z n`: the convolution `∑ u ≤ n, invWeight z u * decayProd (1 - z) (n - u)`.
* `Discrete.partialSum z n`: the sum `∑ j ≤ n, decayProd z j / (j + z)`.

## Main results

* `Discrete.decayProd_mul_conv`: `decayProd z (n + 1) * conv z n
  = decayProd (1 - z) (n + 1) * partialSum z n`.
* `Discrete.virtualSeq_cmpCum`: the virtual sequence of the comparison sequence at `k + 1` is
  `z / 2 * ((k + z) / (k + 1)) * partialSum z k`.
* `Discrete.mul_partialSum_le`: `z * partialSum z n ≤ 2 - decayProd z n`.
* `Discrete.virtualSeq_cmpCum_lt_one`, `Discrete.spliceGap_cmpCum_nonneg`: the two facts about
  the comparison sequence used in `Auctions.HalfEfficiency.Certificate.Crossing`.
-/

open Finset

namespace Auctions

namespace BilateralTrade

namespace Discrete

variable {a z : ℝ}

/-! ### A convolution identity -/

/-- The convolution of the weights `invWeight z` with the products `decayProd (1 - z)`. -/
noncomputable def conv (z : ℝ) (n : ℕ) : ℝ :=
  ∑ u ∈ range (n + 1), invWeight z u * decayProd (1 - z) (n - u)

/-- The partial sums of `decayProd z j / (j + z)`. -/
noncomputable def partialSum (z : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range (n + 1), decayProd z j / ((j : ℝ) + z)

theorem partialSum_zero (z : ℝ) : partialSum z 0 = 1 / z := by
  simp [partialSum]

theorem partialSum_succ (z : ℝ) (n : ℕ) :
    partialSum z (n + 1) = partialSum z n + decayProd z (n + 1) / ((n : ℝ) + 1 + z) := by
  rw [partialSum, sum_range_succ, ← partialSum]
  push_cast
  rfl

theorem partialSum_nonneg (hz : 0 ≤ z) (hz1 : z < 1) (n : ℕ) : 0 ≤ partialSum z n :=
  sum_nonneg fun j _ => div_nonneg (decayProd_pos hz1 j).le (by positivity)

/-- The recursion of the convolution: split the factor `n + 2 - z` as
`(u + 1 - z) + (n + 1 - u)` and shift each part by the recursions of `invWeight z` and of
`decayProd (1 - z)`. -/
theorem conv_succ (hz1 : z < 1) (n : ℕ) :
    ((n : ℝ) + 2 - z) * conv z (n + 1)
      = ((n : ℝ) + 1 + z) * conv z n + decayProd (1 - z) (n + 1) := by
  have hA : ∑ u ∈ range (n + 2),
        ((u : ℝ) + 1 - z) * (invWeight z u * decayProd (1 - z) (n + 1 - u))
      = ∑ u ∈ range (n + 1), ((u : ℝ) + 1) * (invWeight z u * decayProd (1 - z) (n - u))
        + decayProd (1 - z) (n + 1) := by
    rw [sum_range_succ']
    congr 1
    · refine sum_congr rfl fun u _ => ?_
      have := invWeight_succ hz1 u
      rw [Nat.add_sub_add_right]
      push_cast
      linear_combination decayProd (1 - z) (n - u) * this
    · have : (1 - z) ≠ 0 := by linarith
      rw [invWeight_zero]
      simp only [Nat.cast_zero, zero_add, Nat.sub_zero]
      field_simp
  have hB : ∑ u ∈ range (n + 2),
        ((n : ℝ) + 1 - u) * (invWeight z u * decayProd (1 - z) (n + 1 - u))
      = ∑ u ∈ range (n + 1),
        ((n : ℝ) - u + z) * (invWeight z u * decayProd (1 - z) (n - u)) := by
    rw [sum_range_succ]
    have h0 : ((n : ℝ) + 1 - ((n + 1 : ℕ) : ℝ)) = 0 := by push_cast; ring
    rw [h0, zero_mul, add_zero]
    refine sum_congr rfl fun u hu => ?_
    have hu' : u ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hu)
    have e : n + 1 - u = (n - u) + 1 := by omega
    have := succ_mul_decayProd_succ (1 - z) (n - u)
    rw [Nat.cast_sub hu'] at this
    rw [e]
    linear_combination invWeight z u * this
  have hsplit : ((n : ℝ) + 2 - z) * conv z (n + 1)
      = ∑ u ∈ range (n + 2),
          ((u : ℝ) + 1 - z) * (invWeight z u * decayProd (1 - z) (n + 1 - u))
        + ∑ u ∈ range (n + 2),
          ((n : ℝ) + 1 - u) * (invWeight z u * decayProd (1 - z) (n + 1 - u)) := by
    rw [conv, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => by ring
  rw [hsplit, hA, hB, conv, mul_sum, add_right_comm, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun u _ => by ring

/-- **The convolution identity**, by induction from `conv_succ` and the recursions of the two
products. -/
theorem decayProd_mul_conv (hz : 0 < z) (hz1 : z < 1) (n : ℕ) :
    decayProd z (n + 1) * conv z n = decayProd (1 - z) (n + 1) * partialSum z n := by
  induction n with
  | zero =>
    have : (1 - z) ≠ 0 := by linarith
    simp [conv, invWeight, decayProd, partialSum]
    field_simp
  | succ n ih =>
    have h1 := conv_succ hz1 n
    have h2 := succ_mul_decayProd_succ z (n + 1)
    have h3 := succ_mul_decayProd_succ (1 - z) (n + 1)
    have h4 := partialSum_succ z n
    have hn : (n : ℝ) + 1 + z ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    push_cast at h2 h3
    have e : decayProd z (n + 1) / ((n : ℝ) + 1 + z) * ((n : ℝ) + 1 + z) = decayProd z (n + 1) :=
      div_mul_cancel₀ _ hn
    rw [h4]
    apply mul_left_cancel₀ hn2
    linear_combination (conv z (n + 1)) * h2 + (decayProd z (n + 1)) * h1
      + ((n : ℝ) + 1 + z) * ih
      - (partialSum z n + decayProd z (n + 1) / ((n : ℝ) + 1 + z)) * h3
      - decayProd (1 - z) (n + 1) * e

/-- **The bound on the partial sums.**  The term `j = 0` of `z * partialSum z n` is `1`, and
each further term `z * decayProd z (n + 1) / (n + 1 + z)` is at most
`decayProd z n - decayProd z (n + 1) = z * decayProd z n / (n + 1)`; the sum telescopes. -/
theorem mul_partialSum_le (hz : 0 < z) (hz1 : z < 1) (n : ℕ) :
    z * partialSum z n ≤ 2 - decayProd z n := by
  induction n with
  | zero =>
    rw [partialSum_zero, mul_one_div_cancel hz.ne', decayProd_zero]
    norm_num
  | succ n ih =>
    have hnz : (0 : ℝ) < (n : ℝ) + 1 + z := by positivity
    have h2 := succ_mul_decayProd_succ z n
    have h3 := mul_nonneg hz.le (sub_nonneg.2 (decayProd_succ_le hz.le hz1 n))
    have key : z * (decayProd z (n + 1) / ((n : ℝ) + 1 + z))
        ≤ decayProd z n - decayProd z (n + 1) := by
      rw [mul_div_assoc', div_le_iff₀ hnz]
      nlinarith
    rw [partialSum_succ, mul_add]
    linarith

/-! ### The comparison sequence -/

/-- The comparison sequence: the cumulative sequence with `cmpCum a k 1 = 1` whose ratio from
`j` to `j + 1` is `(k + 1 - j) / (k + 1 - j - a)` for `j ≤ k`.  It is written with the
reflected index `k + 1 - j` (subtraction in `ℕ`) so that no product has to be reindexed. -/
noncomputable def cmpCum (a : ℝ) (k j : ℕ) : ℝ :=
  decayProd a (k + 1 - j) / decayProd a k

theorem cmpCum_one (ha : a < 1) (k : ℕ) : cmpCum a k 1 = 1 := by
  rw [cmpCum, Nat.add_sub_cancel]
  exact div_self (decayProd_pos ha k).ne'

theorem cmpCum_pos (ha : a < 1) (k j : ℕ) : 0 < cmpCum a k j :=
  div_pos (decayProd_pos ha _) (decayProd_pos ha _)

/-- The ratio of the comparison sequence from `j` to `j + 1`, cross-multiplied. -/
theorem cmpCum_succ (a : ℝ) {j k : ℕ} (hjk : j ≤ k) :
    cmpCum a k (j + 1) * ((k : ℝ) + 1 - j - a) = cmpCum a k j * ((k : ℝ) + 1 - j) := by
  have e1 : k + 1 - (j + 1) = k - j := by omega
  have e2 : k + 1 - j = (k - j) + 1 := by omega
  have h := succ_mul_decayProd_succ a (k - j)
  rw [Nat.cast_sub hjk] at h
  rw [cmpCum, cmpCum, e1, e2, div_mul_eq_mul_div, div_mul_eq_mul_div]
  congr 1
  linear_combination -h

/-- Raising `k` by one shifts the comparison sequence by one index, up to a constant factor:
the sequence for `k + 1`, with its lowest two types merged, is the sequence for `k`. -/
theorem cmpCum_shift (ha : a < 1) (k j : ℕ) :
    cmpCum a (k + 1) (j + 1) = ((k : ℝ) + 1) / ((k : ℝ) + 1 - a) * cmpCum a k j := by
  have e : k + 1 + 1 - (j + 1) = k + 1 - j := by omega
  have h := succ_mul_decayProd_succ a k
  have hk := (decayProd_pos ha k).ne'
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hka : (k : ℝ) + 1 - a ≠ 0 := by
    have := Nat.cast_nonneg (α := ℝ) k
    linarith
  have h' : decayProd a (k + 1) = ((k : ℝ) + 1 - a) / ((k : ℝ) + 1) * decayProd a k := by
    field_simp
    linear_combination h
  rw [cmpCum, cmpCum, e, h']
  field_simp

/-- The closed-form sum of the virtual sequence of the comparison sequence is the
convolution. -/
theorem sum_cmpCum_mul_invWeight (z : ℝ) (k : ℕ) :
    ∑ u ∈ range (k + 1), cmpCum (1 - z) k (u + 1) * invWeight z u
      = conv z k / decayProd (1 - z) k := by
  rw [conv, sum_div]
  refine sum_congr rfl fun u _ => ?_
  rw [cmpCum, Nat.add_sub_add_right]
  ring

/-- **The virtual sequence of the comparison sequence** at `k + 1`, in closed form: by
`virtualSeq_eq_sum` it is `z * decayProd z (k + 1) / 2` times the convolution over
`decayProd (1 - z) k`, and `decayProd_mul_conv` evaluates the convolution. -/
theorem virtualSeq_cmpCum (hz : 0 < z) (hz1 : z < 1) (k : ℕ) :
    virtualSeq z (cmpCum (1 - z) k) (k + 1)
      = z / 2 * (((k : ℝ) + z) / ((k : ℝ) + 1)) * partialSum z k := by
  have hk := (decayProd_pos (by linarith : 1 - z < 1) k).ne'
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h1 := decayProd_mul_conv hz hz1 k
  have h2 := succ_mul_decayProd_succ (1 - z) k
  have key : decayProd z (k + 1) * conv z k * ((k : ℝ) + 1)
      = ((k : ℝ) + z) * decayProd (1 - z) k * partialSum z k := by
    linear_combination ((k : ℝ) + 1) * h1 + partialSum z k * h2
  have e1 : z * decayProd z (k + 1) / 2 * (conv z k / decayProd (1 - z) k)
      = z / 2 * (decayProd z (k + 1) * conv z k * ((k : ℝ) + 1))
        / (decayProd (1 - z) k * ((k : ℝ) + 1)) := by
    field_simp
  have e2 : z / 2 * (((k : ℝ) + z) / ((k : ℝ) + 1)) * partialSum z k
      = z / 2 * (((k : ℝ) + z) * decayProd (1 - z) k * partialSum z k)
        / (decayProd (1 - z) k * ((k : ℝ) + 1)) := by
    field_simp
  rw [virtualSeq_eq_sum hz1, sum_cmpCum_mul_invWeight, e1, e2, key]

/-- **The comparison sequence stays below the threshold.**  Its virtual sequence at `k + 1` is
less than `1`: by `virtualSeq_cmpCum` and `mul_partialSum_le` it is at most
`(k + z) / (k + 1) * (2 - decayProd z k) / 2`, a product of two numbers below `1`. -/
theorem virtualSeq_cmpCum_lt_one (hz : 0 < z) (hz1 : z < 1) (k : ℕ) :
    virtualSeq z (cmpCum (1 - z) k) (k + 1) < 1 := by
  have hr : ((k : ℝ) + z) / ((k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hPS : 0 ≤ z * partialSum z k := mul_nonneg hz.le (partialSum_nonneg hz.le hz1 k)
  rw [virtualSeq_cmpCum hz hz1]
  nlinarith [mul_le_mul_of_nonneg_left hr hPS, mul_partialSum_le hz hz1 k, decayProd_pos hz1 k]

/-- **The splice gap of the comparison sequence**, in closed form.

Proof sketch.  Unfold `spliceGap`.  By `cmpCum_shift` (with `a = 1 - z`, so
`k + 1 - a = k + z`) the shifted sequence `fun j => cmpCum (1 - z) (k + 1) (j + 1)` is
`fun j => (k + 1) / (k + z) * cmpCum (1 - z) k j` (`funext`), so `virtualSeq_const_mul` and
`virtualSeq_cmpCum` at `k` give `virtualSeq z _ (k + 1) = z / 2 * partialSum z k`.  The second
term is `virtualSeq_cmpCum` at `k + 1` with `partialSum_succ`:
`(k + 2) * virtualSeq z _ (k + 2) = z / 2 * ((k + 1 + z) * partialSum z k + decayProd z (k + 1))`.
The last term is `z * 1` by `cmpCum_one`.  Finish with `push_cast`, `field_simp`, `ring`
(if `ring` does not close the goal after `field_simp`, first rewrite the quotient
`decayProd z (k + 1) / (k + 1 + z) * (k + 1 + z)` by `div_mul_cancel₀`, as in
`decayProd_mul_conv`). -/
theorem spliceGap_cmpCum (hz : 0 < z) (hz1 : z < 1) (k : ℕ) :
    spliceGap z (cmpCum (1 - z) (k + 1)) (k + 1)
      = z / 2 * (2 - z * partialSum z k - decayProd z (k + 1)) := by
  have ha : (1 - z) < 1 := by linarith
  have hkz : (k : ℝ) + z ≠ 0 := by positivity
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
  have hk1z : (k : ℝ) + 1 + z ≠ 0 := by positivity
  have hshift : (fun j => cmpCum (1 - z) (k + 1) (j + 1))
      = fun j => ((k : ℝ) + 1) / ((k : ℝ) + 1 - (1 - z)) * cmpCum (1 - z) k j :=
    funext fun j => cmpCum_shift ha k j
  have h1 : virtualSeq z (fun j => cmpCum (1 - z) (k + 1) (j + 1)) (k + 1)
      = z / 2 * partialSum z k := by
    have e : (k : ℝ) + 1 - (1 - z) = k + z := by ring
    rw [hshift, virtualSeq_const_mul, virtualSeq_cmpCum hz hz1, e]
    field_simp
  have h2 : ((k : ℝ) + 1 + 1) * virtualSeq z (cmpCum (1 - z) (k + 1)) (k + 1 + 1)
      = z / 2 * (((k : ℝ) + 1 + z) * partialSum z k + decayProd z (k + 1)) := by
    rw [virtualSeq_cmpCum hz hz1, partialSum_succ]
    push_cast
    field_simp
  rw [spliceGap, h1, cmpCum_one ha]
  push_cast
  rw [h2]
  ring

/-- The splice gap of the comparison sequence is nonnegative. -/
theorem spliceGap_cmpCum_nonneg (hz : 0 < z) (hz1 : z < 1) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ spliceGap z (cmpCum (1 - z) k) k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [spliceGap_cmpCum hz hz1]
  have h1 := mul_partialSum_le hz hz1 k
  have h2 := decayProd_succ_le hz.le hz1 k
  exact mul_nonneg (by linarith) (by linarith)

/-- At `k = 1` the splice gap of the comparison sequence is `z ^ 2 / 2`. -/
example (hz : 0 < z) (hz1 : z < 1) : spliceGap z (cmpCum (1 - z) 1) 1 = z ^ 2 / 2 := by
  rw [spliceGap_cmpCum hz hz1 0, partialSum_zero, decayProd_succ, decayProd_zero]
  field_simp
  ring

end Discrete

end BilateralTrade

end Auctions
