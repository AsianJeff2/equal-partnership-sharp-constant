/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Finite.Kernel

/-!
# The cumulative inequalities at the run ends imply all of them

Fix one side (`w > 0`, weights `M`, `k ≥ 0`), a nondecreasing vector `x`, possibly with
ties, and a nondecreasing sequence `θ`.  Write `α = virtualValue k x w M` and

  `G i = ∑ j ≤ i, w j * α j - ∑ j ≤ i, w j * θ j`.

A *run end* of `x` is an index `i` with `x i < x j` for all `j > i`.  If `G i ≥ 0` at every run
end, then `G i ≥ 0` at every index (`cum_le_of_forall_runEnd`).

The proof.  Inside a run the virtual value is the value, except at the two ends of the run: at
an index that is not a run end, `x i ≤ α i`, and at an index that is not the first of its run,
`α i ≤ x i` (formula (17): the upper, respectively lower, neighbour enters with a zero
difference).  Let `i` not be a run end.  If `θ i ≤ x i`, then `θ ≤ x ≤ α` on the part of the
run up to `i`, so `G` is nondecreasing there and `G i` is at least the value of `G` at the
previous run end (or `0`).  Otherwise `α ≤ x < θ` on the part of the run after `i`, so `G` is
nonincreasing there and `G i` is at least its value at the end of the run.

## Main statements

* `FinPartnership.self_le_virtualValue_of_succ_eq`,
  `FinPartnership.virtualValue_le_self_of_pred_eq`: the two sign statements.
* `FinPartnership.cum_le_of_forall_runEnd`: run ends suffice.
-/

namespace Auctions

namespace FinPartnership

variable {N : ℕ}

/-- At an index whose upper neighbour (if any) has the same value, the virtual value of a
nondecreasing vector is at least the value.

Proof sketch. Unfold `virtualValue`.  The first `if` vanishes: for `h : i + 1 < N`,
`ext x (i + 1) = x ⟨i + 1, h⟩ = x i` by `ext_of_lt` and `hup`.  The second `if` is nonnegative:
`max _ 0 ≥ 0` and `x i - ext x (i - 1) ≥ 0` by monotonicity (`ext_of_lt`, `hx`).  So the
bracket is `≤ 0`, and `k / w i ≥ 0` (`div_nonneg`); conclude with `mul_nonneg`/`nlinarith`. -/
theorem self_le_virtualValue_of_succ_eq {k : ℝ} {x w M : Fin N → ℝ} (hk : 0 ≤ k) {i : Fin N}
    (hw : 0 < w i) (hx : Monotone x) (hup : ∀ j : Fin N, (i : ℕ) + 1 = j → x j = x i) :
    x i ≤ virtualValue k x w M i := by
  have hA : (if (i : ℕ) + 1 < N then max (gap w M i) 0 * (ext x (i + 1) - x i) else 0) = 0 := by
    split_ifs with h1
    · rw [ext_of_lt x h1, hup ⟨_, h1⟩ rfl]; ring
    · rfl
  have hB : 0 ≤ (if 0 < (i : ℕ) then
      max (-ext (gap w M) (i - 1)) 0 * (x i - ext x (i - 1)) else 0) := by
    split_ifs with h1
    · refine mul_nonneg (le_max_right _ _) ?_
      rw [ext_of_lt x (by omega)]
      exact sub_nonneg.mpr (hx (Fin.le_def.mpr (by simp)))
    · exact le_rfl
  have hkw : 0 ≤ k / w i := div_nonneg hk hw.le
  unfold virtualValue
  rw [hA]
  nlinarith [mul_nonneg hkw hB]

/-- At an index whose lower neighbour (if any) has the same value, the virtual value of a
nondecreasing vector is at most the value.

Proof sketch. As `self_le_virtualValue_of_succ_eq`: now the second `if` vanishes
(`ext x (i - 1) = x i` by `hdown`, for `0 < i`) and the first is nonnegative. -/
theorem virtualValue_le_self_of_pred_eq {k : ℝ} {x w M : Fin N → ℝ} (hk : 0 ≤ k) {i : Fin N}
    (hw : 0 < w i) (hx : Monotone x) (hdown : ∀ h : Fin N, (h : ℕ) + 1 = i → x h = x i) :
    virtualValue k x w M i ≤ x i := by
  have hB : (if 0 < (i : ℕ) then
      max (-ext (gap w M) (i - 1)) 0 * (x i - ext x (i - 1)) else 0) = 0 := by
    split_ifs with h1
    · rw [ext_of_lt x (by omega), hdown ⟨(i : ℕ) - 1, by omega⟩ (by simp; omega)]; ring
    · rfl
  have hA : 0 ≤ (if (i : ℕ) + 1 < N then max (gap w M i) 0 * (ext x (i + 1) - x i) else 0) := by
    split_ifs with h1
    · refine mul_nonneg (le_max_right _ _) ?_
      rw [ext_of_lt x h1]
      exact sub_nonneg.mpr (hx (Fin.le_def.mpr (by simp)))
    · exact le_rfl
  have hkw : 0 ≤ k / w i := div_nonneg hk hw.le
  unfold virtualValue
  rw [hB]
  nlinarith [mul_nonneg hkw hA]

/-- Run ends suffice, first case: at an index `i` whose upper neighbour (if any) has the same
value and with `θ i ≤ x i`.

Proof sketch. Strong induction on `(i : ℕ)` (`generalize hn : (i : ℕ) = n`,
`induction n using Nat.strong_induction_on generalizing i`).  By
`self_le_virtualValue_of_succ_eq`, `w i * θ i ≤ w i * virtualValue k x w M i`.  If `i = 0` use
`cum_zero` twice.  Otherwise let `h` be the lower neighbour; by `cum_succ` twice it suffices
that the inequality holds at `h`.  If `x h < x i`, then `h` is a run end (for `j > h`,
`x i ≤ x j` by monotonicity) and `hend` applies.  Otherwise `x h = x i` (monotonicity), and
`θ h ≤ θ i ≤ x i = x h`, so the induction hypothesis applies at `h` (its only upper neighbour
is `i`). -/
theorem cum_le_of_le {k : ℝ} {x w M θ : Fin N → ℝ} (hk : 0 ≤ k) (hw : ∀ i, 0 < w i)
    (hx : Monotone x) (hθ : Monotone θ)
    (hend : ∀ i : Fin N, (∀ j, i < j → x i < x j) →
      cum (fun j => w j * θ j) i ≤ cum (fun j => w j * virtualValue k x w M j) i)
    {i : Fin N} (hup : ∀ j : Fin N, (i : ℕ) + 1 = j → x j = x i) (h : θ i ≤ x i) :
    cum (fun j => w j * θ j) i ≤ cum (fun j => w j * virtualValue k x w M j) i := by
  generalize hn : (i : ℕ) = n
  induction n using Nat.strong_induction_on generalizing i with
  | _ n ih =>
  have hvi := self_le_virtualValue_of_succ_eq (M := M) hk (hw i) hx hup
  have hstep : w i * θ i ≤ w i * virtualValue k x w M i :=
    mul_le_mul_of_nonneg_left (h.trans hvi) (hw i).le
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [cum_zero _ (hn.trans h0), cum_zero _ (hn.trans h0)]
    exact hstep
  · set hh : Fin N := ⟨n - 1, by omega⟩ with hhdef
    have hhi : (hh : ℕ) + 1 = i := by simp only [hhdef]; omega
    rw [cum_succ _ hhi, cum_succ _ hhi]
    suffices hs : cum (fun j => w j * θ j) hh ≤ cum (fun j => w j * virtualValue k x w M j) hh by
      linarith
    have hhle : hh ≤ i := Fin.le_def.mpr (by omega)
    rcases (hx hhle).lt_or_eq with hlt | heq
    · exact hend hh fun j hj => hlt.trans_le (hx (Fin.le_def.mpr (by
        have := Fin.lt_def.mp hj; omega)))
    · refine ih (n - 1) (by omega) (i := hh) ?_ ?_ (by simp only [hhdef])
      · intro j hj
        have : j = i := Fin.ext (by omega)
        rw [this, heq]
      · rw [heq]
        exact (hθ hhle).trans h

/-- Run ends suffice, second case: at an index `i` whose upper neighbour `j` has the same value,
with `x i ≤ θ j`.

Proof sketch. Strong induction on `N - (i : ℕ)`.  By `virtualValue_le_self_of_pred_eq` at `j`
(its only lower neighbour is `i`), `w j * virtualValue k x w M j ≤ w j * x j ≤ w j * θ j`, so by
`cum_succ` twice it suffices that the inequality holds at `j`.  If `j` is a run end, `hend`
applies.  Otherwise there is `r > j` with `x r ≤ x j`; the upper neighbour `j'` of `j` exists
and `x j' = x j` (monotonicity), and `x j = x i ≤ θ j ≤ θ j'`, so the induction hypothesis
applies to the pair `j`, `j'`. -/
theorem cum_le_of_succ_le {k : ℝ} {x w M θ : Fin N → ℝ} (hk : 0 ≤ k) (hw : ∀ i, 0 < w i)
    (hx : Monotone x) (hθ : Monotone θ)
    (hend : ∀ i : Fin N, (∀ j, i < j → x i < x j) →
      cum (fun j => w j * θ j) i ≤ cum (fun j => w j * virtualValue k x w M j) i)
    {i j : Fin N} (hij : (i : ℕ) + 1 = j) (hxij : x j = x i) (h : x i ≤ θ j) :
    cum (fun j => w j * θ j) i ≤ cum (fun j => w j * virtualValue k x w M j) i := by
  generalize hn : N - (i : ℕ) = n
  induction n using Nat.strong_induction_on generalizing i j with
  | _ n ih =>
  have hvj : virtualValue k x w M j ≤ x j :=
    virtualValue_le_self_of_pred_eq hk (hw j) hx fun h hh => by
      have : h = i := Fin.ext (by omega)
      rw [this, hxij]
  have hstep : w j * virtualValue k x w M j ≤ w j * θ j :=
    mul_le_mul_of_nonneg_left (hvj.trans (hxij ▸ h)) (hw j).le
  suffices hs : cum (fun j => w j * θ j) j ≤ cum (fun j => w j * virtualValue k x w M j) j by
    rw [cum_succ _ hij, cum_succ _ hij] at hs
    linarith
  by_cases hendj : ∀ r, j < r → x j < x r
  · exact hend j hendj
  · push Not at hendj
    obtain ⟨r, hjr, hrj⟩ := hendj
    have hjr' := Fin.lt_def.mp hjr
    set j' : Fin N := ⟨(j : ℕ) + 1, by omega⟩ with hj'def
    have hjj' : (j : ℕ) + 1 = j' := by simp only [hj'def]
    have hle1 : j ≤ j' := Fin.le_def.mpr (by omega)
    have hle2 : j' ≤ r := Fin.le_def.mpr (by simp only [hj'def]; omega)
    have hxj' : x j' = x j := le_antisymm ((hx hle2).trans hrj) (hx hle1)
    exact ih (N - j) (by have := j.isLt; omega) hjj' hxj'
      ((hxij ▸ h).trans (hθ hle1)) rfl

/-- Run ends suffice.  Let `x` and `θ` be nondecreasing.  If the cumulative sums of
`w * virtualValue k x w M` are at least those of `w * θ` at every run end of `x`, they are at
every index.

Proof sketch. If `i` is a run end, use `hend`.  Otherwise there is `r > i` with `x r ≤ x i`, so
`i` has an upper neighbour `j` and `x j = x i` (monotonicity).  If `θ i ≤ x i` apply
`cum_le_of_le` (the only upper neighbour is `j`); otherwise `x i < θ i ≤ θ j` and
`cum_le_of_succ_le` applies. -/
theorem cum_le_of_forall_runEnd {k : ℝ} {x w M θ : Fin N → ℝ} (hk : 0 ≤ k) (hw : ∀ i, 0 < w i)
    (hx : Monotone x) (hθ : Monotone θ)
    (hend : ∀ i : Fin N, (∀ j, i < j → x i < x j) →
      cum (fun j => w j * θ j) i ≤ cum (fun j => w j * virtualValue k x w M j) i)
    (i : Fin N) :
    cum (fun j => w j * θ j) i ≤ cum (fun j => w j * virtualValue k x w M j) i := by
  by_cases hr : ∀ j, i < j → x i < x j
  · exact hend i hr
  · push Not at hr
    obtain ⟨r, hir, hri⟩ := hr
    have hir' := Fin.lt_def.mp hir
    set j : Fin N := ⟨(i : ℕ) + 1, by omega⟩ with hjdef
    have hij : (i : ℕ) + 1 = j := by simp only [hjdef]
    have hle1 : i ≤ j := Fin.le_def.mpr (by omega)
    have hle2 : j ≤ r := Fin.le_def.mpr (by simp only [hjdef]; omega)
    have hxj : x j = x i := le_antisymm ((hx hle2).trans hri) (hx hle1)
    by_cases hθi : θ i ≤ x i
    · refine cum_le_of_le hk hw hx hθ hend ?_ hθi
      intro j' hj'
      have : j' = j := Fin.ext (by omega)
      rw [this, hxj]
    · exact cum_le_of_succ_le hk hw hx hθ hend hij hxj ((not_le.mp hθi).le.trans (hθ hle1))

/-! ### Sanity checks -/

/-- For a strictly increasing vector every index is a run end, and the statement is empty. -/
example {x : Fin N → ℝ} (hx : StrictMono x) (i : Fin N) : ∀ j, i < j → x i < x j :=
  fun _ hj => hx hj

/-- With one type the virtual value is the value. -/
example (k : ℝ) (x w M : Fin 1 → ℝ) (i : Fin 1) : virtualValue k x w M i = x i := by
  simp [virtualValue]

end FinPartnership

end Auctions
