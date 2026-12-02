/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Finite.Regular
import Auctions.Partnership.Finite.Vertex.MergeVirtual
import Auctions.Partnership.Finite.Vertex.Runs

/-!
# The inequality for two vectors that are tight at their run ends

Let `θ₀`, `θ₁` be nondecreasing sequences on the two sides of a finite instance with
probabilities `p`, `q`, and let `x`, `y` be nondecreasing vectors, possibly with ties, such that
at every run end of `x` the cumulative sum of `p * virtualValue k x p M₀` equals that of
`p * θ₀`, and likewise for `y`, `q`, `M₁`, `θ₁`.  Then (`Instance.tight_bound`)

  `c * (1 - k) * ∑ i, ∑ j, p i * q j * |x i - y j| ≤ ∑ i, ∑ j, p i * q j * |θ₀ i - θ₁ j|`.

The proof.  Merge each side along its runs (`exists_runs`): values `ζ`, probabilities
`mergeW s p`, anchor weights `mergeW s M₀`.  This is an instance with strictly increasing
values.  By `mergeW_mul_virtualValue` and the equalities at the run ends, its virtual values are
the block averages of `θ₀` over the runs (`mergeW_mul_virtualValue_of_tight`), which are
nondecreasing (`monotone_mergeW_div`).  So `Instance.regular_bound` applies to the merged
instance.  Its left side is the left side of the statement (`sum_sum_mergeW`), and its right
side, an expected distance of block averages, is at most the expected distance of `θ₀` and `θ₁`
by the triangle inequality on each pair of blocks (`sum_sum_abs_mergeW_le`).

## Main statements

* `FinPartnership.mergeW_mul_virtualValue_of_tight`, `FinPartnership.monotone_mergeW_div`: the
  virtual values of the merged side.
* `FinPartnership.sum_sum_mergeW`, `FinPartnership.sum_sum_abs_mergeW_le`: sums over pairs of
  blocks.
* `FinPartnership.Instance.tight_bound`: the inequality.
-/

open Set

namespace Auctions

namespace FinPartnership

variable {N d n m d' : ℕ}

/-- A sequence is determined by its cumulative sums.

Proof sketch. `funext i`, strong induction on `(i : ℕ)` or directly: if `i = 0` use `cum_zero`;
otherwise with `h` the lower neighbour, `cum_succ` gives `f i = cum f i - cum f h`, and the same
for `g`. -/
theorem eq_of_cum_eq {f g : Fin N → ℝ} (h : ∀ i, cum f i = cum g i) : f = g := by
  funext i
  by_cases hi : (i : ℕ) = 0
  · rw [← cum_zero f hi, ← cum_zero g hi, h]
  · have hj : ((⟨(i : ℕ) - 1, by omega⟩ : Fin N) : ℕ) + 1 = i := by simp only; omega
    have h1 := cum_succ f hj
    have h2 := cum_succ g hj
    linarith [h i, h ⟨(i : ℕ) - 1, by omega⟩]

/-- If `ζ ∘ s` is tight at the fibre ends of `s` (the cumulative sums of its weighted virtual
values are those of `w * θ`), then the weighted virtual values of the merged side are the block
sums of `w * θ`.

Proof sketch. By `mergeW_mul_virtualValue` the left side is
`mergeW s (fun i => w i * virtualValue k (ζ ∘ s) w M i) l`.  The two block-sum sequences have
the same cumulative sums: every `l'` is `s i` for a fibre end `i` (`exists_fibre_end`), and
there `cum_mergeW` (twice) reduces the claim to `htight i`.  Conclude with `eq_of_cum_eq`. -/
theorem mergeW_mul_virtualValue_of_tight {k : ℝ} {w M θ : Fin N → ℝ} (hw : ∀ i, 0 < w i)
    {s : Fin N → Fin d} (hs : Monotone s) (hsurj : Function.Surjective s) {ζ : Fin d → ℝ}
    (htight : ∀ i : Fin N, (∀ j, i < j → s i < s j) →
      cum (fun j => w j * virtualValue k (ζ ∘ s) w M j) i = cum (fun j => w j * θ j) i)
    (l : Fin d) :
    mergeW s w l * virtualValue k ζ (mergeW s w) (mergeW s M) l =
      mergeW s (fun i => w i * θ i) l := by
  rw [mergeW_mul_virtualValue hs hsurj hw]
  refine congrFun (eq_of_cum_eq fun l' => ?_) l
  obtain ⟨i, rfl, hi⟩ := exists_fibre_end hs hsurj l'
  rw [cum_mergeW hs _ hi, cum_mergeW hs _ hi]
  exact htight i hi

/-- The block averages of a nondecreasing sequence over the blocks of a nondecreasing
surjection are nondecreasing.

Proof sketch. Let `l < l'` (the case `l = l'` is trivial).  By `div_le_div_iff₀` (positive
denominators, `mergeW_pos`) the claim is
`mergeW s (w * θ) l * mergeW s w l' ≤ mergeW s (w * θ) l' * mergeW s w l`.  Unfold `mergeW` and
write both sides as double sums over the two fibres (`Finset.sum_mul_sum`); the terms are
`w i * θ i * w j` and `w j * θ j * w i` with `s i = l`, `s j = l'`.  Then `i ≤ j` (otherwise
`s j ≤ s i` by `hs`), so `θ i ≤ θ j`: `Finset.sum_le_sum` twice. -/
theorem monotone_mergeW_div {w θ : Fin N → ℝ} (hw : ∀ i, 0 < w i) {s : Fin N → Fin d}
    (hs : Monotone s) (hsurj : Function.Surjective s) (hθ : Monotone θ) :
    Monotone fun l => mergeW s (fun i => w i * θ i) l / mergeW s w l := by
  intro l l' hll'
  rcases hll'.eq_or_lt with h | h
  · rw [h]
  simp only
  rw [div_le_div_iff₀ (mergeW_pos hsurj hw l) (mergeW_pos hsurj hw l')]
  unfold mergeW
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
  rw [Finset.mem_filter] at hi hj
  have hji : j ≤ i := by
    by_contra hij
    have := hs (le_of_not_ge hij)
    rw [hi.2, hj.2] at this
    exact absurd h (not_lt.mpr this)
  have := hθ hji
  have := mul_pos (hw i) (hw j)
  nlinarith

/-- A sum of a function of the block, weighted by the merged weights, is the sum over the
indices. -/
theorem sum_mergeW_mul (s : Fin N → Fin d) (w : Fin N → ℝ) (F : Fin d → ℝ) :
    ∑ l, mergeW s w l * F l = ∑ i, w i * F (s i) := by
  unfold mergeW
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ s fun i => w i * F (s i)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.mp hi).2]

/-- A double sum of a function of the two blocks, weighted by the merged probabilities, is the
double sum over the types.

Proof sketch. Right to left: `(Finset.sum_fiberwise Finset.univ s _).symm` for the outer sum
and the same for the inner sum with `s'`, then `Finset.sum_comm` to bring the block sums
together; on the fibres `g (s i) (s' j) = g l l'` (`Finset.sum_congr` with
`Finset.mem_filter`), and the remaining double sum factors by `Finset.sum_mul_sum`. -/
theorem sum_sum_mergeW (s : Fin n → Fin d) (s' : Fin m → Fin d') (p : Fin n → ℝ)
    (q : Fin m → ℝ) (g : Fin d → Fin d' → ℝ) :
    ∑ l, ∑ l', mergeW s p l * mergeW s' q l' * g l l' =
      ∑ i, ∑ j, p i * q j * g (s i) (s' j) := by
  have h1 : ∀ l, ∑ l', mergeW s p l * mergeW s' q l' * g l l' =
      mergeW s p l * ∑ j, q j * g l (s' j) := by
    intro l
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [sum_mergeW_mul]
  simp_rw [h1, sum_mergeW_mul s p (fun l => ∑ j, q j * g l (s' j)), Finset.mul_sum, mul_assoc]

/-- The expected distance of block averages is at most the expected distance of the sequences.

Proof sketch. For fixed `l`, `l'` write `π = mergeW s p l ≥ 0`, `π' = mergeW s' q l' ≥ 0`.
Then `π * π' * |γ l - η l'| = |π' * (π * γ l) - π * (π' * η l')|` (`abs_mul`,
`abs_of_nonneg`), which by `hγ`, `hη` and `Finset.sum_mul_sum` is
`|∑ i in fibre l, ∑ j in fibre l', p i * q j * (θ₀ i - θ₁ j)|`, at most the double sum of
`p i * q j * |θ₀ i - θ₁ j|` over the two fibres (`Finset.abs_sum_le_sum_abs`, `abs_mul`).
Sum over `l`, `l'`: the fibre sums add up to the full double sum (`Finset.sum_fiberwise`
twice, `Finset.sum_comm`). -/
theorem sum_sum_abs_mergeW_le {p θ₀ : Fin n → ℝ} {q θ₁ : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ j, 0 ≤ q j) (s : Fin n → Fin d) (s' : Fin m → Fin d') {γ : Fin d → ℝ}
    {η : Fin d' → ℝ} (hγ : ∀ l, mergeW s p l * γ l = mergeW s (fun i => p i * θ₀ i) l)
    (hη : ∀ l', mergeW s' q l' * η l' = mergeW s' (fun j => q j * θ₁ j) l') :
    ∑ l, ∑ l', mergeW s p l * mergeW s' q l' * |γ l - η l'| ≤
      ∑ i, ∑ j, p i * q j * |θ₀ i - θ₁ j| := by
  set A : Fin d → Finset (Fin n) := fun l => Finset.univ.filter fun i => s i = l
  set B : Fin d' → Finset (Fin m) := fun l' => Finset.univ.filter fun j => s' j = l'
  have key : ∀ l l', mergeW s p l * mergeW s' q l' * |γ l - η l'| ≤
      ∑ i ∈ A l, ∑ j ∈ B l', p i * q j * |θ₀ i - θ₁ j| := by
    intro l l'
    have hπ : 0 ≤ mergeW s p l := Finset.sum_nonneg fun i _ => hp i
    have hπ' : 0 ≤ mergeW s' q l' := Finset.sum_nonneg fun j _ => hq j
    have e : mergeW s p l * mergeW s' q l' * (γ l - η l') =
        ∑ i ∈ A l, ∑ j ∈ B l', p i * q j * (θ₀ i - θ₁ j) := by
      have : mergeW s p l * mergeW s' q l' * (γ l - η l') =
          (mergeW s p l * γ l) * mergeW s' q l' - mergeW s p l * (mergeW s' q l' * η l') := by
        ring
      rw [this, hγ, hη]
      unfold mergeW
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    calc mergeW s p l * mergeW s' q l' * |γ l - η l'|
        = |mergeW s p l * mergeW s' q l' * (γ l - η l')| := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg hπ hπ')]
      _ = |∑ i ∈ A l, ∑ j ∈ B l', p i * q j * (θ₀ i - θ₁ j)| := by rw [e]
      _ ≤ ∑ i ∈ A l, |∑ j ∈ B l', p i * q j * (θ₀ i - θ₁ j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ A l, ∑ j ∈ B l', |p i * q j * (θ₀ i - θ₁ j)| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ A l, ∑ j ∈ B l', p i * q j * |θ₀ i - θ₁ j| := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (mul_nonneg (hp i) (hq j))]
  calc ∑ l, ∑ l', mergeW s p l * mergeW s' q l' * |γ l - η l'|
      ≤ ∑ l, ∑ l', ∑ i ∈ A l, ∑ j ∈ B l', p i * q j * |θ₀ i - θ₁ j| :=
        Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun l' _ => key l l'
    _ = ∑ l, ∑ i ∈ A l, ∑ l', ∑ j ∈ B l', p i * q j * |θ₀ i - θ₁ j| := by
        refine Finset.sum_congr rfl fun l _ => ?_
        exact Finset.sum_comm
    _ = ∑ l, ∑ i ∈ A l, ∑ j, p i * q j * |θ₀ i - θ₁ j| := by
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
        exact Finset.sum_fiberwise Finset.univ s' _
    _ = ∑ i, ∑ j, p i * q j * |θ₀ i - θ₁ j| :=
        Finset.sum_fiberwise Finset.univ s fun i => ∑ j, p i * q j * |θ₀ i - θ₁ j|

namespace Instance

variable (I : Instance n m)

/-- The inequality for two vectors that are tight at their run ends.  Let `θ₀`, `θ₁` be
nondecreasing, and let `x`, `y` be nondecreasing vectors such that at every run end the
cumulative sum of the weighted virtual values equals that of `p * θ₀`, respectively `q * θ₁`.
Then `c * (1 - k)` times the expected distance of `x` and `y` is at most the expected distance
of `θ₀` and `θ₁`. -/
theorem tight_bound {c k : ℝ} {M₀ : Fin n → ℝ} {M₁ : Fin m → ℝ} (hk : k ∈ Ioo (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1)
    (hsc : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      c * Extremal.Dxy x y k ≤ Extremal.psi (x ^ k) (y ^ k))
    (hM₀ : M₀ ∈ anchors n) (hM₁ : M₁ ∈ anchors m) {θ₀ : Fin n → ℝ} {θ₁ : Fin m → ℝ}
    (hθ₀ : Monotone θ₀) (hθ₁ : Monotone θ₁) {x : Fin n → ℝ} {y : Fin m → ℝ}
    (hx : Monotone x) (hy : Monotone y)
    (htx : ∀ i, (∀ j, i < j → x i < x j) →
      cum (fun j => I.p j * virtualValue k x I.p M₀ j) i = cum (fun j => I.p j * θ₀ j) i)
    (hty : ∀ i, (∀ j, i < j → y i < y j) →
      cum (fun j => I.q j * virtualValue k y I.q M₁ j) i = cum (fun j => I.q j * θ₁ j) i) :
    c * (1 - k) * ∑ i, ∑ j, I.p i * I.q j * |x i - y j| ≤
      ∑ i, ∑ j, I.p i * I.q j * |θ₀ i - θ₁ j| := by
  obtain ⟨d, s, ζ, hs, hsurj, hζ, rfl⟩ := exists_runs hx
  obtain ⟨d', s', ζ', hs', hsurj', hζ', rfl⟩ := exists_runs hy
  -- the merged instance
  let J : Instance d d' :=
    { a := ζ
      b := ζ'
      p := mergeW s I.p
      q := mergeW s' I.q
      strictMono_a := hζ
      strictMono_b := hζ'
      p_pos := mergeW_pos hsurj I.p_pos
      q_pos := mergeW_pos hsurj' I.q_pos
      sum_p := (sum_mergeW s I.p).trans I.sum_p
      sum_q := (sum_mergeW s' I.q).trans I.sum_q }
  -- its virtual values are the block averages
  have hγ : ∀ l, mergeW s I.p l * virtualValue k ζ (mergeW s I.p) (mergeW s M₀) l =
      mergeW s (fun i => I.p i * θ₀ i) l :=
    mergeW_mul_virtualValue_of_tight I.p_pos hs hsurj
      fun i hi => htx i ((runEnd_comp_iff hζ s i).2 hi)
  have hη : ∀ l, mergeW s' I.q l * virtualValue k ζ' (mergeW s' I.q) (mergeW s' M₁) l =
      mergeW s' (fun j => I.q j * θ₁ j) l :=
    mergeW_mul_virtualValue_of_tight I.q_pos hs' hsurj'
      fun i hi => hty i ((runEnd_comp_iff hζ' s' i).2 hi)
  have hα : Monotone (virtualValue k ζ (mergeW s I.p) (mergeW s M₀)) := by
    have h : virtualValue k ζ (mergeW s I.p) (mergeW s M₀) =
        fun l => mergeW s (fun i => I.p i * θ₀ i) l / mergeW s I.p l := by
      funext l
      rw [eq_div_iff (mergeW_pos hsurj I.p_pos l).ne', mul_comm]
      exact hγ l
    rw [h]
    exact monotone_mergeW_div I.p_pos hs hsurj hθ₀
  have hβ : Monotone (virtualValue k ζ' (mergeW s' I.q) (mergeW s' M₁)) := by
    have h : virtualValue k ζ' (mergeW s' I.q) (mergeW s' M₁) =
        fun l => mergeW s' (fun j => I.q j * θ₁ j) l / mergeW s' I.q l := by
      funext l
      rw [eq_div_iff (mergeW_pos hsurj' I.q_pos l).ne', mul_comm]
      exact hη l
    rw [h]
    exact monotone_mergeW_div I.q_pos hs' hsurj' hθ₁
  have h := J.regular_bound hk hc hsc (mergeW_mem_anchors s hM₀) (mergeW_mem_anchors s' hM₁)
    hα hβ
  have h1 : ∑ l, ∑ l', mergeW s I.p l * mergeW s' I.q l' * |ζ l - ζ' l'| =
      ∑ i, ∑ j, I.p i * I.q j * |(ζ ∘ s) i - (ζ' ∘ s') j| :=
    sum_sum_mergeW s s' I.p I.q fun l l' => |ζ l - ζ' l'|
  have h2 := sum_sum_abs_mergeW_le (fun i => (I.p_pos i).le) (fun j => (I.q_pos j).le) s s'
    hγ hη
  rw [← h1]
  exact h.trans h2

/-! ### Sanity checks -/

/-- For strictly increasing values with nondecreasing virtual values, the hypotheses of
`tight_bound` hold with `θ` the virtual values themselves, and `tight_bound` is
`regular_bound`. -/
example {c k : ℝ} {M₀ : Fin n → ℝ} {M₁ : Fin m → ℝ} (hk : k ∈ Ioo (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1)
    (hsc : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      c * Extremal.Dxy x y k ≤ Extremal.psi (x ^ k) (y ^ k))
    (hM₀ : M₀ ∈ anchors n) (hM₁ : M₁ ∈ anchors m)
    (hα : Monotone (virtualValue k I.a I.p M₀)) (hβ : Monotone (virtualValue k I.b I.q M₁)) :
    c * (1 - k) * ∑ i, ∑ j, I.p i * I.q j * |I.a i - I.b j| ≤
      ∑ i, ∑ j, I.p i * I.q j * |virtualValue k I.a I.p M₀ i - virtualValue k I.b I.q M₁ j| :=
  I.tight_bound hk hc hsc hM₀ hM₁ hα hβ I.strictMono_a.monotone I.strictMono_b.monotone
    (fun _ _ => rfl) (fun _ _ => rfl)

end Instance

end FinPartnership

end Auctions
