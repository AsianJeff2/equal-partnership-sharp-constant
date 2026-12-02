/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Finite.Kernel
import Auctions.Partnership.Finite.Ironing

/-!
# The polytope of the vectors whose cumulative virtual values dominate a given sequence

Fix one side: probabilities `w > 0`, weights `M`, a multiplier `k`, and a sequence `θ`.
`cumPolytope k w M θ` is the set of the nondecreasing vectors `x` whose weighted virtual values
have cumulative sums at least those of `w * θ`, with the same total:

  `∑ j ≤ i, w j * θ j ≤ ∑ j ≤ i, w j * virtualValue k x w M j` for all `i`, and
  `∑ i, w i * virtualValue k x w M i = ∑ i, w i * θ i`.

It is convex and closed, and for `k ∈ (0, 1)`, probabilities with sum one and anchor weights it
is bounded, hence compact.  A nondecreasing vector `v` belongs to the polytope of the ironing
`θ = iron w (virtualValue k v w M)` of its own virtual values (`mem_cumPolytope_iron`).

## Main statements

* `FinPartnership.cumPolytope`: the definition.
* `FinPartnership.convex_cumPolytope`, `FinPartnership.isClosed_cumPolytope`,
  `FinPartnership.isCompact_cumPolytope`.
* `FinPartnership.mem_cumPolytope_iron`.
-/

open Set

namespace Auctions

namespace FinPartnership

variable {N : ℕ}

/-- The nondecreasing vectors `x` whose weighted virtual values have cumulative sums at least
those of `w * θ`, with the same total. -/
def cumPolytope (k : ℝ) (w M θ : Fin N → ℝ) : Set (Fin N → ℝ) :=
  {x | Monotone x ∧
    (∀ i, cum (fun j => w j * θ j) i ≤ cum (fun j => w j * virtualValue k x w M j) i) ∧
    ∑ i, w i * virtualValue k x w M i = ∑ i, w i * θ i}

/-- The cumulative sums of the weighted virtual values are linear in the vector.

Proof sketch. Unfold `cum`; `virtualValue_add`, `virtualValue_smul` (in `VirtualMap.lean`),
`Pi.add_apply`, `Pi.smul_apply`, `smul_eq_mul`; then `Finset.mul_sum`,
`← Finset.sum_add_distrib` and `Finset.sum_congr` with `ring`. -/
theorem cum_mul_virtualValue_add_smul (k t : ℝ) (x y w M : Fin N → ℝ) (i : Fin N) :
    cum (fun j => w j * virtualValue k (x + t • y) w M j) i =
      cum (fun j => w j * virtualValue k x w M j) i +
        t * cum (fun j => w j * virtualValue k y w M j) i := by
  rw [virtualValue_add, virtualValue_smul]
  simp only [cum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The polytope is convex.

Proof sketch. Let `x, y` be members and `a + b = 1`, `a, b ≥ 0`.  Monotonicity: add the two
inequalities multiplied by `a` and `b`.  For the other two conditions,
`virtualValue k (a • x + b • y) w M = a • virtualValue k x w M + b • virtualValue k y w M`
(`virtualValue_add`, `virtualValue_smul`), so each cumulative sum and the total is the same
combination of those of `x` and `y`; the right sides are `(a + b)` times themselves. -/
theorem convex_cumPolytope (k : ℝ) (w M θ : Fin N → ℝ) : Convex ℝ (cumPolytope k w M θ) := by
  intro x hx y hy a b ha hb hab
  have hvv : virtualValue k (a • x + b • y) w M =
      a • virtualValue k x w M + b • virtualValue k y w M := by
    rw [virtualValue_add, virtualValue_smul, virtualValue_smul]
  have hlin : ∀ s : Finset (Fin N),
      ∑ j ∈ s, w j * virtualValue k (a • x + b • y) w M j =
        a * ∑ j ∈ s, w j * virtualValue k x w M j +
          b * ∑ j ∈ s, w j * virtualValue k y w M j := by
    intro s
    rw [hvv, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨?_, fun i => ?_, ?_⟩
  · intro i j hij
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hx.1 hij) ha
    have h2 := mul_le_mul_of_nonneg_left (hy.1 hij) hb
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (hx.2.1 i) ha
    have h2 := mul_le_mul_of_nonneg_left (hy.2.1 i) hb
    unfold cum at h1 h2 ⊢
    rw [hlin]
    have h3 : ∑ j ∈ Finset.univ.filter (· ≤ i), w j * θ j =
        a * ∑ j ∈ Finset.univ.filter (· ≤ i), w j * θ j +
          b * ∑ j ∈ Finset.univ.filter (· ≤ i), w j * θ j := by
      rw [← add_mul, hab, one_mul]
    simp only at h1 h2 ⊢
    linarith
  · rw [hlin, hx.2.2, hy.2.2]
    linear_combination (∑ i, w i * θ i) * hab

/-- The polytope is closed.

Proof sketch. `x ↦ virtualValue k x w M` is continuous
(`LinearMap.continuous_of_finiteDimensional (virtualMap k w M)`), hence so are its coordinates
and the finite sums.  The set is the intersection of `{x | Monotone x}` (closed: an
intersection over pairs `i ≤ j` of sets `{x | x i ≤ x j}`, `isClosed_le`, `continuous_apply`),
of the closed sets given by the cumulative inequalities (`isClosed_iInter`, `isClosed_le`) and
of one `isClosed_eq`. -/
theorem isClosed_cumPolytope (k : ℝ) (w M θ : Fin N → ℝ) : IsClosed (cumPolytope k w M θ) := by
  have hc : Continuous fun x : Fin N → ℝ => virtualValue k x w M :=
    (virtualMap k w M).continuous_of_finiteDimensional
  have hc' : ∀ j, Continuous fun x : Fin N → ℝ => virtualValue k x w M j :=
    fun j => (continuous_apply j).comp hc
  unfold cumPolytope
  simp only [ofPred_and]
  refine isClosed_monotone.inter (IsClosed.inter ?_ ?_)
  · rw [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const
      (continuous_finsetSum _ fun j _ => continuous_const.mul (hc' j))
  · exact isClosed_eq (continuous_finsetSum _ fun j _ => continuous_const.mul (hc' j))
      continuous_const

/-- Lower bound for the members of the polytope: every coordinate is at least the first entry
of `θ` (`ext θ 0`).

Proof sketch. Let `o : Fin N` be the index `0` (it exists because `i` does).  The cumulative
inequality at `o` reads `w o * θ o ≤ w o * virtualValue k x w M o` (`cum_zero`), so
`θ o ≤ virtualValue k x w M o ≤ x o` by `virtualValue_le_of_forall_le` (`x o` is the least
entry of the nondecreasing `x`), and `x o ≤ x i`.  Finally `ext θ 0 = θ o` (`ext_of_lt`). -/
theorem ext_zero_le_of_mem_cumPolytope {k : ℝ} {w M θ x : Fin N → ℝ} (hk : 0 ≤ k)
    (hw : ∀ i, 0 < w i) (hx : x ∈ cumPolytope k w M θ) (i : Fin N) : ext θ 0 ≤ x i := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) i.2
  set o : Fin N := ⟨0, hN⟩ with ho
  have hoi : o ≤ i := Fin.le_iff_val_le_val.2 (Nat.zero_le _)
  have h0 := hx.2.1 o
  rw [cum_zero _ rfl, cum_zero _ rfl] at h0
  have h1 : θ o ≤ virtualValue k x w M o := le_of_mul_le_mul_left h0 (hw o)
  have h2 : virtualValue k x w M o ≤ x o :=
    virtualValue_le_of_forall_le hk hw fun l => hx.1 (Fin.le_iff_val_le_val.2 (Nat.zero_le _))
  rw [ext_of_lt θ hN]
  exact h1.trans (h2.trans (hx.1 hoi))

/-- Upper bound for the members of the polytope.

Proof sketch. By `sum_mul_virtualValue_eq_sum` (with `∑ M = ∑ w = 1`) the total condition reads
`∑ j, c j * x j = T` with `c j = (1 - k) * w j + k * M j > 0`, `∑ j, c j = 1` and
`T = ∑ j, w j * θ j`.  Hence `∑ j, c j * (x j - ext θ 0) = T - ext θ 0`, every term is
nonnegative (`ext_zero_le_of_mem_cumPolytope`), and the term `i` gives
`(1 - k) * w i * (x i - ext θ 0) ≤ c i * (x i - ext θ 0) ≤ T - ext θ 0`
(`Finset.single_le_sum`); divide by `(1 - k) * w i > 0` (`le_div_iff₀`). -/
theorem le_of_mem_cumPolytope {k : ℝ} {w M θ x : Fin N → ℝ} (hk : k ∈ Ioo (0 : ℝ) 1)
    (hM : M ∈ anchors N) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
    (hx : x ∈ cumPolytope k w M θ) (i : Fin N) :
    x i ≤ ext θ 0 + (∑ j, w j * θ j - ext θ 0) / ((1 - k) * w i) := by
  set e := ext θ 0 with he
  set T := ∑ j, w j * θ j with hT
  have hk0 : 0 < k := hk.1
  have hk1 : 0 < 1 - k := sub_pos.2 hk.2
  have htot := sum_mul_virtualValue_eq_sum (k := k) (v := x) (w := w) (M := M)
    (fun j => (hw j).ne') (by rw [hM.2, hw1])
  rw [hx.2.2] at htot
  have hc1 : ∑ j, ((1 - k) * w j + k * M j) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw1, hM.2]; ring
  have hsum : ∑ j, ((1 - k) * w j + k * M j) * (x j - e) = T - e := by
    have : ∑ j, ((1 - k) * w j + k * M j) * (x j - e) =
        ∑ j, ((1 - k) * w j + k * M j) * x j - (∑ j, ((1 - k) * w j + k * M j)) * e := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hc1, ← htot]; ring
  have hnn : ∀ j, 0 ≤ ((1 - k) * w j + k * M j) * (x j - e) := fun j =>
    mul_nonneg (by nlinarith [hw j, hM.1 j])
      (sub_nonneg.2 (ext_zero_le_of_mem_cumPolytope hk0.le hw hx j))
  have hi := Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
  rw [hsum] at hi
  have hxi : 0 ≤ x i - e := sub_nonneg.2 (ext_zero_le_of_mem_cumPolytope hk0.le hw hx i)
  have hMi : 0 ≤ k * M i * (x i - e) := mul_nonneg (mul_nonneg hk0.le (hM.1 i)) hxi
  have hpos : 0 < (1 - k) * w i := mul_pos hk1 (hw i)
  rw [← sub_le_iff_le_add', le_div_iff₀ hpos]
  nlinarith

/-- The polytope is compact.

Proof sketch. It is closed (`isClosed_cumPolytope`) and contained in the box
`Set.Icc (fun _ => ext θ 0) (fun i => ext θ 0 + (∑ j, w j * θ j - ext θ 0) / ((1 - k) * w i))`
by `ext_zero_le_of_mem_cumPolytope` and `le_of_mem_cumPolytope` (`Pi.le_def`); the box is
compact (`isCompact_Icc`), so `IsCompact.of_isClosed_subset` applies. -/
theorem isCompact_cumPolytope {k : ℝ} {w M : Fin N → ℝ} (hk : k ∈ Ioo (0 : ℝ) 1)
    (hM : M ∈ anchors N) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) (θ : Fin N → ℝ) :
    IsCompact (cumPolytope k w M θ) := by
  refine IsCompact.of_isClosed_subset (isCompact_Icc
    (a := fun _ => ext θ 0)
    (b := fun i => ext θ 0 + (∑ j, w j * θ j - ext θ 0) / ((1 - k) * w i)))
    (isClosed_cumPolytope k w M θ) fun x hx => ⟨fun i => ?_, fun i => ?_⟩
  · exact ext_zero_le_of_mem_cumPolytope hk.1.le hw hx i
  · exact le_of_mem_cumPolytope hk hM hw hw1 hx i

/-- A nondecreasing vector belongs to the polytope of the ironing of its own virtual values.

Proof sketch. The three conditions are `hv`, `cum_iron_le` (after `unfold cum`) and
`(sum_iron w hw _).symm`. -/
theorem mem_cumPolytope_iron (k : ℝ) {w : Fin N → ℝ} (hw : ∀ i, 0 < w i) (M : Fin N → ℝ)
    {v : Fin N → ℝ} (hv : Monotone v) :
    v ∈ cumPolytope k w M (iron w (virtualValue k v w M)) :=
  ⟨hv, fun i => cum_iron_le w hw _ i, (sum_iron w hw _).symm⟩

/-! ### Sanity checks -/

/-- Membership unfolds to the three conditions. -/
example (k : ℝ) (w M θ x : Fin N → ℝ) :
    x ∈ cumPolytope k w M θ ↔ Monotone x ∧
      (∀ i, ∑ j ∈ Finset.univ.filter (· ≤ i), w j * θ j ≤
        ∑ j ∈ Finset.univ.filter (· ≤ i), w j * virtualValue k x w M j) ∧
      ∑ i, w i * virtualValue k x w M i = ∑ i, w i * θ i :=
  Iff.rfl

/-- A constant vector belongs to its own polytope: its virtual values are that constant. -/
example (k c : ℝ) (w M : Fin N → ℝ) : (fun _ => c) ∈ cumPolytope k w M (fun _ => c) := by
  refine ⟨monotone_const, fun i => ?_, ?_⟩ <;> rw [virtualValue_const]

/-- If the virtual values of a nondecreasing vector are nondecreasing, the vector belongs to the
polytope of its own virtual values. -/
example (k : ℝ) {w : Fin N → ℝ} (hw : ∀ i, 0 < w i) (M : Fin N → ℝ) {v : Fin N → ℝ}
    (hv : Monotone v) (hα : Monotone (virtualValue k v w M)) :
    v ∈ cumPolytope k w M (virtualValue k v w M) := by
  have h := mem_cumPolytope_iron k hw M hv
  rwa [iron_of_monotone w _ hw hα] at h

end FinPartnership

end Auctions
