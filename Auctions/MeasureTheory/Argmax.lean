/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib

/-!
# Measurable selection of a maximizer among finitely many measurable functions

Given finitely many measurable real functions `f b : α → ℝ`, indexed by `b : β`, there is a
measurable map `k : α → β` that picks, at every point `a`, an index maximizing `b ↦ f b a`.
This is the measurable-selection step behind the existence of a measurable efficient allocation
rule when the set of alternatives is finite.

## Main statements

* `Auctions.exists_measurable_argmax_finset`: selection inside a nonempty finset of indices.
* `Auctions.exists_measurable_argmax`: selection when the index type is finite and nonempty.
-/

open MeasureTheory Set

namespace Auctions

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- For a nonempty finset `s` of indices and measurable functions `f b`, there is a measurable
selection `k` with values in `s` such that `k a` maximizes `b ↦ f b a` over `s`; the maximal
value `a ↦ f (k a) a` is measurable as well.

Proof sketch. Induction on `s` with `Finset.Nonempty.cons_induction`.  For a singleton take the
constant map.  For `Finset.cons b s`, with `k` the selection for `s`, take
`k' a = if f (k a) a < f b a then b else k a`.  It is measurable by `Measurable.ite` and
`measurableSet_lt` (using the measurability of `a ↦ f (k a) a` from the induction hypothesis),
and `a ↦ f (k' a) a` is `fun a => if f (k a) a < f b a then f b a else f (k a) a`, measurable
for the same reason.  Maximality on `Finset.cons b s` follows by cases on the `if`
(`Finset.mem_cons`, `le_of_lt`, `not_lt`). -/
theorem exists_measurable_argmax_finset {f : β → α → ℝ} (hf : ∀ b, Measurable (f b))
    {s : Finset β} (hs : s.Nonempty) :
    ∃ k : α → β, Measurable k ∧ (Measurable fun a => f (k a) a) ∧
      ∀ a, k a ∈ s ∧ ∀ b ∈ s, f b a ≤ f (k a) a := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton b =>
    exact ⟨fun _ => b, measurable_const, hf b, fun a => ⟨Finset.mem_singleton_self b,
      fun c hc => by rw [Finset.mem_singleton.1 hc]⟩⟩
  | cons b s hb hs ih =>
    obtain ⟨k, hk, hfk, hmax⟩ := ih
    have hset : MeasurableSet {a | f (k a) a < f b a} := measurableSet_lt hfk (hf b)
    refine ⟨fun a => if f (k a) a < f b a then b else k a,
      Measurable.ite hset measurable_const hk, ?_, fun a => ?_⟩
    · have : (fun a => f (if f (k a) a < f b a then b else k a) a) =
          fun a => if f (k a) a < f b a then f b a else f (k a) a := by
        funext a; split_ifs <;> rfl
      rw [this]
      exact Measurable.ite hset (hf b) hfk
    · obtain ⟨hks, hkmax⟩ := hmax a
      dsimp only
      split_ifs with h
      · refine ⟨Finset.mem_cons_self b s, fun c hc => ?_⟩
        rcases Finset.mem_cons.1 hc with rfl | hc
        · exact le_rfl
        · exact (hkmax c hc).trans h.le
      · refine ⟨Finset.mem_cons.2 (Or.inr hks), fun c hc => ?_⟩
        rcases Finset.mem_cons.1 hc with rfl | hc
        · exact not_lt.1 h
        · exact hkmax c hc

/-- For a finite nonempty index type `β` and measurable functions `f b`, there is a measurable
selection `k` such that `k a` maximizes `b ↦ f b a`.

Proof sketch. Apply `exists_measurable_argmax_finset` to `Finset.univ` (after
`Fintype.ofFinite β`), which is nonempty by `Finset.univ_nonempty`. -/
theorem exists_measurable_argmax [Finite β] [Nonempty β] {f : β → α → ℝ}
    (hf : ∀ b, Measurable (f b)) : ∃ k : α → β, Measurable k ∧ ∀ a b, f b a ≤ f (k a) a := by
  classical
  have := Fintype.ofFinite β
  obtain ⟨k, hk, -, hmax⟩ := exists_measurable_argmax_finset hf (Finset.univ_nonempty (α := β))
  exact ⟨k, hk, fun a b => (hmax a).2 b (Finset.mem_univ b)⟩

end Auctions
