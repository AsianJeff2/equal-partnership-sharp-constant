/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.Certificate.FineScheme
import Auctions.HalfEfficiency.Certificate.CumCost

/-!
# The first best of the fine seller

Let `f` be nonnegative seller masses with total mass `cum f N`, `K : ℕ` a mesh factor, and `Θ`
a cost function for the fine scheme with `c = f 0` and `T = cum f N` that lies below `K` times
the cumulative virtual cost of `f` at every seller of positive mass.  The fine scheme is read
on the grid refined `K` times: its index `j` stands for the cost `j / K`.

The main result, `Discrete.mul_cumArea_sub_le_fineArea`, compares the first-best terms of the
two sellers at a buyer `b` of the coarse grid:

`K * cumArea f b - (1 + α) * cum f N ≤ fineArea α (f 0) (cum f N) Θ (K * b)`.

It follows from `Discrete.fine_legendre_le`: for every seller `i` of positive mass and every
fine index `j`,

`j * cum f (i + 1) - fineArea j ≤ K * (i * cum f (i + 1) - cumArea f i) + (1 + α) * cum f N`.

Here `i * cum f (i + 1) - cumArea f i` is the total cost `∑ t ≤ i, t * f t` of the sellers up
to `i`, and the supremum over `j` of the left side is the cost of the cheapest mass
`cum f (i + 1)` of the fine seller, in fine units.  The proof is by strong induction on `i`,
with the defect bound of the scheme (`Discrete.fineDefect_succ_le`) as its only analytic
input.  No regularity of `f` is assumed.
-/

open Finset

namespace Auctions

namespace BilateralTrade

namespace Discrete

variable {f : ℕ → ℝ} {α c T : ℝ} {Θ : ℝ → ℝ} {N K : ℕ}

/-- For a nondecreasing sequence `q`, the expression `j * x - ∑ i < j, q i` is largest at an
index `j₀` with `q i ≤ x` for `i < j₀` and `x ≤ q j₀`.

Proof sketch: for `j₀ ≤ j` split the sum at `j₀` (`Finset.sum_range_add_sum_Ico`); the tail
has `j - j₀` terms, each `≥ q j₀ ≥ x` (`Finset.card_nsmul_le_sum` or induction on `j`).  For
`j < j₀` split the other sum at `j`; the tail has `j₀ - j` terms, each `≤ x`.  Both cases are
short inductions (`Nat.le_induction`) if the splitting lemmas are awkward. -/
theorem mul_sub_sum_le {q : ℕ → ℝ} (hq : Monotone q) {j₀ : ℕ} {x : ℝ} (h1 : ∀ i < j₀, q i ≤ x)
    (h2 : x ≤ q j₀) (j : ℕ) :
    (j : ℝ) * x - ∑ i ∈ range j, q i ≤ (j₀ : ℝ) * x - ∑ i ∈ range j₀, q i := by
  have hstep : ∀ m : ℕ, (((m + 1 : ℕ) : ℝ) * x - ∑ i ∈ range (m + 1), q i)
      = ((m : ℝ) * x - ∑ i ∈ range m, q i) + (x - q m) := fun m => by
    rw [sum_range_succ]; push_cast; ring
  rcases le_total j j₀ with hj | hj
  · have key : ∀ m, j ≤ m → m ≤ j₀ →
        (j : ℝ) * x - ∑ i ∈ range j, q i ≤ (m : ℝ) * x - ∑ i ∈ range m, q i := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ m hm ih =>
        intro hm1
        rw [hstep m]
        have hqm : q m ≤ x := h1 m (by omega)
        have := ih (by omega)
        linarith
    exact key j₀ hj le_rfl
  · induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      rw [hstep m]
      have hqm : x ≤ q m := h2.trans (hq hm)
      linarith

/-- Every mass in `(c, T]` lies in a piece `(fineCum j, fineCum (j + 1)]` of the fine scheme.

Proof sketch: by `exists_fineCum_eq` some `J` has `x ≤ fineCum J`.  Let `j'` be the least
such index (`Nat.find`).  `j' ≠ 0` because `fineCum 0 = c < x`; write `j' = j + 1`; minimality
gives `fineCum j < x`. -/
theorem exists_fineCum_lt_le (h : IsFineCost c T Θ) (hα : 0 < α) {x : ℝ} (hx1 : c < x)
    (hx2 : x ≤ T) : ∃ j, fineCum α c T Θ j < x ∧ x ≤ fineCum α c T Θ (j + 1) := by
  classical
  have hex : ∃ J, x ≤ fineCum α c T Θ J := by
    obtain ⟨J, hJ⟩ := exists_fineCum_eq h hα
    exact ⟨J, by rw [hJ]; exact hx2⟩
  have hspec := Nat.find_spec hex
  have hne : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, fineCum_zero] at hspec
    linarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hne
  refine ⟨j, ?_, by rw [hj] at hspec; exact hspec⟩
  have := Nat.find_min hex (show j < Nat.find hex by omega)
  exact not_le.1 this

/-- If every seller of positive mass with index in `[a, b)` has `j ≤ K * t`, then `j` times
the mass in `[a, b)` is at most `K` times the cost of that mass.

Proof sketch: write both differences as sums over `Finset.Ico a b`
(`Finset.sum_Ico_eq_sub`, `cum`), move the constants inside (`Finset.mul_sum`) and compare
termwise (`Finset.sum_le_sum`): if `f t = 0` both terms vanish, otherwise
`(j : ℝ) ≤ K * t` by `h` and `Nat.cast_le`, and `f t ≥ 0`. -/
theorem mul_cum_sub_le_sum (hf : ∀ s, 0 ≤ f s) {a b j : ℕ} (hab : a ≤ b)
    (h : ∀ t, a ≤ t → t < b → 0 < f t → j ≤ K * t) :
    (j : ℝ) * (cum f b - cum f a)
      ≤ K * (∑ t ∈ range b, (t : ℝ) * f t - ∑ t ∈ range a, (t : ℝ) * f t) := by
  have hcum : cum f b - cum f a = ∑ t ∈ Ico a b, f t := by
    rw [sum_Ico_eq_sub _ hab, cum, cum]
  rw [hcum, ← sum_Ico_eq_sub _ hab, mul_sum, mul_sum]
  refine sum_le_sum fun t ht => ?_
  obtain ⟨h1, h2⟩ := mem_Ico.1 ht
  rcases (hf t).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · have hjt : (j : ℝ) ≤ K * t := by exact_mod_cast h t h1 h2 hpos
    calc (j : ℝ) * f t ≤ (K * t) * f t := mul_le_mul_of_nonneg_right hjt (hf t)
      _ = K * (t * f t) := by ring

/-- Transfer of the comparison from a seller `i'` to a higher seller `i` when every seller of
positive mass in between has `j ≤ K * t`.

Proof sketch: `mul_cum_sub_le_sum` with `a = i' + 1`, `b = i + 1`, and `sum_mul_eq` with
`cumArea_succ` at `i + 1` and `i' + 1` to rewrite
`∑ t < i + 1, t * f t = i * cum f (i + 1) - cumArea f i` (and the same at `i'`); then
`linarith`. -/
theorem fine_le_of_gap (hf : ∀ s, 0 ≤ f s) {i' i j : ℕ} (hii : i' < i)
    (hgap : ∀ t, i' < t → t ≤ i → 0 < f t → j ≤ K * t) {A ε : ℝ}
    (hI : (j : ℝ) * cum f (i' + 1) - A ≤ K * (i' * cum f (i' + 1) - cumArea f i') + ε) :
    (j : ℝ) * cum f (i + 1) - A ≤ K * (i * cum f (i + 1) - cumArea f i) + ε := by
  have hS : ∀ m : ℕ, ∑ t ∈ range (m + 1), (t : ℝ) * f t = m * cum f (m + 1) - cumArea f m :=
    fun m => by
      rw [sum_mul_eq, cumArea_succ]; push_cast; ring
  have hle := mul_cum_sub_le_sum (K := K) (j := j) hf (Nat.succ_le_succ hii.le)
    (fun t h1 h2 hp => hgap t (by omega) (by omega) hp)
  rw [hS, hS] at hle
  linarith

/-- The comparison at a seller `i` whose cumulative mass lies in the piece
`(fineCum j, fineCum (j + 1)]`, when `K * i ≤ j + 1`.

Proof sketch: write `x = cum f (i + 1)`; then `0 < c ≤ fineCum j < x ≤ fineCum (j + 1) ≤ T`
(`le_fineCum`, `fineCum_le`), in particular `fineCum j < T`.  `fineDefect_succ_le` gives
`(1 + α) * (j + 1) * x - Θ x - fineArea (j + 1) ≤ (1 + α) * x - fineCum j ≤ (1 + α) * T`
(unfold `fineDefect`).  Insert `hΘ` rewritten with `cumCost_succ_eq`, namely
`Θ x ≤ K * ((1 + α) * i * x - cumArea f i)`, and use
`α * x * (K * i) ≤ α * x * (j + 1)` (`Nat.cast_le`, `hK`); conclude with `nlinarith` or
`linarith` after `push_cast`. -/
theorem fine_le_of_mul_le (h : IsFineCost c T Θ) (hα : 0 < α) {i j : ℕ}
    (hΘ : Θ (cum f (i + 1)) ≤ K * cumCost α f (i + 1))
    (h1 : fineCum α c T Θ j < cum f (i + 1)) (h2 : cum f (i + 1) ≤ fineCum α c T Θ (j + 1))
    (hK : K * i ≤ j + 1) :
    ((j + 1 : ℕ) : ℝ) * cum f (i + 1) - fineArea α c T Θ (j + 1)
      ≤ K * (i * cum f (i + 1) - cumArea f i) + (1 + α) * T := by
  set x := cum f (i + 1) with hx
  have hc0 := le_fineCum h hα j
  have hx2' : x ≤ T := h2.trans (fineCum_le h hα (j + 1))
  have hlt : fineCum α c T Θ j < T := lt_of_lt_of_le h1 hx2'
  have hdef := fineDefect_succ_le h hα hlt h1.le hx2'
  rw [fineDefect] at hdef
  rw [cumCost_succ_eq] at hΘ
  have hxpos : 0 ≤ x := by linarith [h.pos]
  have hKi : ((K : ℝ) * i) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hK
  have hprod : α * x * ((K : ℝ) * i) ≤ α * x * ((j + 1 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hKi (by positivity)
  have hcpos := h.pos
  nlinarith

/-- Below a seller `i` with `J < K * i` there is a seller `i'` of positive mass with
`K * i' ≤ J`, such that every seller of positive mass in `(i', i]` has `J < K * t`: the
greatest `t ≤ i` with `0 < f t` and `K * t ≤ J`. -/
theorem exists_prev_pos_seller (h0 : 0 < f 0) {i J : ℕ} (hJ : J < K * i) :
    ∃ i', i' < i ∧ 0 < f i' ∧ K * i' ≤ J ∧ ∀ t, i' < t → t ≤ i → 0 < f t → J < K * t := by
  classical
  have hspec : 0 < f (Nat.findGreatest (fun t => 0 < f t ∧ K * t ≤ J) i) ∧
      K * Nat.findGreatest (fun t => 0 < f t ∧ K * t ≤ J) i ≤ J :=
    Nat.findGreatest_spec (P := fun t => 0 < f t ∧ K * t ≤ J) (Nat.zero_le i)
      ⟨h0, by simp⟩
  have hle : Nat.findGreatest (fun t => 0 < f t ∧ K * t ≤ J) i ≤ i := Nat.findGreatest_le i
  refine ⟨Nat.findGreatest (fun t => 0 < f t ∧ K * t ≤ J) i, lt_of_le_of_ne hle fun e => ?_,
    hspec.1, hspec.2, fun t h1 h2 h3 => ?_⟩
  · rw [e] at hspec
    exact absurd hspec.2 (not_le.2 hJ)
  · by_contra hcon
    exact Nat.findGreatest_is_greatest (P := fun t => 0 < f t ∧ K * t ≤ J) h1 h2
      ⟨h3, not_lt.1 hcon⟩

/-- The cost comparison at the fine index `j + 1` for a seller `i` whose cumulative mass lies
in the piece `(fineCum j, fineCum (j + 1)]`, given the comparison at the same fine index for
every lower seller of positive mass.

If `K * i ≤ j + 1` this is `fine_le_of_mul_le`.  Otherwise `exists_prev_pos_seller` gives a
lower seller `i'` to which the hypothesis applies, and `fine_le_of_gap` transfers the
comparison from `i'` to `i`. -/
theorem fine_legendre_le_piece (hα : 0 < α) (hf : ∀ s, 0 ≤ f s)
    (h : IsFineCost (f 0) (cum f N) Θ) {i j : ℕ}
    (hΘ : Θ (cum f (i + 1)) ≤ K * cumCost α f (i + 1))
    (h1 : fineCum α (f 0) (cum f N) Θ j < cum f (i + 1))
    (h2 : cum f (i + 1) ≤ fineCum α (f 0) (cum f N) Θ (j + 1))
    (ih : ∀ i', i' < i → 0 < f i' →
      ((j + 1 : ℕ) : ℝ) * cum f (i' + 1) - fineArea α (f 0) (cum f N) Θ (j + 1)
        ≤ K * (i' * cum f (i' + 1) - cumArea f i') + (1 + α) * cum f N) :
    ((j + 1 : ℕ) : ℝ) * cum f (i + 1) - fineArea α (f 0) (cum f N) Θ (j + 1)
      ≤ K * (i * cum f (i + 1) - cumArea f i) + (1 + α) * cum f N := by
  by_cases hK : K * i ≤ j + 1
  · exact fine_le_of_mul_le h hα hΘ h1 h2 hK
  · obtain ⟨i', hi', hpos, -, hgap⟩ := exists_prev_pos_seller (K := K) h.pos (not_le.1 hK)
    exact fine_le_of_gap hf hi' (fun t a b d => (hgap t a b d).le) (ih i' hi' hpos)

/-- **The cost comparison.**  For every seller `i` of positive mass and every fine index `j`,
`j * cum f (i + 1) - fineArea j` is at most `K` times the cost `i * cum f (i + 1) - cumArea f i`
of the sellers up to `i`, plus `(1 + α) * cum f N`.

The proof is by strong induction on `i`.  For `i = 0` the mass `cum f 1 = f 0` is the lowest
vertex `fineCum 0` of the scheme, and `mul_sub_sum_le` bounds the left side by `0`.  For
`i ≥ 1` the mass `cum f (i + 1)` lies in a piece `(fineCum j₀, fineCum (j₀ + 1)]`
(`exists_fineCum_lt_le`); `mul_sub_sum_le` reduces the claim to the fine index `j₀ + 1`,
where it is `fine_legendre_le_piece`. -/
theorem fine_legendre_le (hα : 0 < α) (hf : ∀ s, 0 ≤ f s) (hN : ∀ s, N ≤ s → f s = 0)
    (h : IsFineCost (f 0) (cum f N) Θ)
    (hΘ : ∀ i, 0 < f i → Θ (cum f (i + 1)) ≤ K * cumCost α f (i + 1)) (i : ℕ) (hi : 0 < f i)
    (j : ℕ) :
    (j : ℝ) * cum f (i + 1) - fineArea α (f 0) (cum f N) Θ j
      ≤ K * (i * cum f (i + 1) - cumArea f i) + (1 + α) * cum f N := by
  induction i using Nat.strong_induction_on generalizing j with
  | _ i ih =>
    have hiN : i < N := by
      by_contra hcon
      exact hi.ne' (hN i (not_lt.1 hcon))
    have hxT : cum f (i + 1) ≤ cum f N := cum_mono hf hiN
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · have hred := mul_sub_sum_le (fineCum_mono h hα) (j₀ := 0) (x := cum f (0 + 1))
        (fun t ht => absurd ht (Nat.not_lt_zero t)) (by simp) j
      have hT : 0 ≤ cum f N := cum_nonneg hf N
      simp only [range_zero, sum_empty, Nat.cast_zero, zero_mul, sub_zero] at hred
      simp only [fineArea, Nat.cast_zero, zero_mul, cumArea_zero, sub_zero, mul_zero, zero_add]
      nlinarith
    · have hx1 : f 0 < cum f (i + 1) := by
        rw [cum_succ]
        linarith [le_cum_of_pos hf hipos]
      obtain ⟨j₀, h1, h2⟩ := exists_fineCum_lt_le h hα hx1 hxT
      have hred := mul_sub_sum_le (fineCum_mono h hα) (j₀ := j₀ + 1) (x := cum f (i + 1))
        (fun t ht => (fineCum_mono h hα (Nat.lt_succ_iff.1 ht)).trans h1.le) h2 j
      exact hred.trans (fine_legendre_le_piece hα hf h (hΘ i hi) h1 h2
        fun i' hi' hpos => ih i' hi' hpos (j₀ + 1))

/-- **The first-best comparison.**  At the coarse buyer `b`, the first-best term of the fine
seller at the fine buyer `K * b` is at least `K` times that of `f`, up to the error
`(1 + α) * cum f N`.

Proof sketch: for `b = 0` both area terms vanish and `(1 + α) * cum f N ≥ 0`.  For `b ≥ 1`
let `i` be the greatest `t ≤ b - 1` with `0 < f t` (`Nat.findGreatest`; `t = 0` qualifies).
Then `f t = 0` for `i < t < b`, so `cum f b = cum f (i + 1)` (`cum_eq_of_gap`) and
`cumArea f b = cumArea f i + (b - i) * cum f (i + 1)` (`cumArea_eq_of_gap` from `i + 1`,
`cumArea_succ`).  `fine_legendre_le` at `i` and `j = K * b` (`Nat.cast_mul`) gives the claim
by `linarith`. -/
theorem mul_cumArea_sub_le_fineArea (hα : 0 < α) (hf : ∀ s, 0 ≤ f s)
    (hN : ∀ s, N ≤ s → f s = 0) (h : IsFineCost (f 0) (cum f N) Θ)
    (hΘ : ∀ i, 0 < f i → Θ (cum f (i + 1)) ≤ K * cumCost α f (i + 1)) (b : ℕ) :
    K * cumArea f b - (1 + α) * cum f N ≤ fineArea α (f 0) (cum f N) Θ (K * b) := by
  classical
  have hT : 0 ≤ cum f N := cum_nonneg hf N
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp only [cumArea_zero, mul_zero, zero_sub, fineArea_zero]
    nlinarith
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  set i := Nat.findGreatest (fun t => 0 < f t) b' with hi_def
  have hi : 0 < f i := Nat.findGreatest_spec (P := fun t => 0 < f t) (Nat.zero_le b') h.pos
  have hib : i ≤ b' := Nat.findGreatest_le b'
  have hgap : ∀ t, i + 1 ≤ t → t < b' + 1 → f t = 0 := fun t h1 h2 =>
    le_antisymm (not_lt.1 (Nat.findGreatest_is_greatest (P := fun t => 0 < f t) (n := b')
      (by omega) (by omega))) (hf t)
  have hcum : cum f (b' + 1) = cum f (i + 1) := cum_eq_of_gap (by omega) hgap
  have harea : cumArea f (b' + 1)
      = cumArea f (i + 1) + ((b' + 1 : ℕ) - (i + 1 : ℕ)) * cum f (i + 1) :=
    cumArea_eq_of_gap (by omega) hgap
  rw [cumArea_succ f i] at harea
  have hmain := fine_legendre_le hα hf hN h hΘ i hi (K * (b' + 1))
  rw [harea]
  push_cast at hmain ⊢
  linarith

end Discrete

end BilateralTrade

end Auctions
