/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Scalar.Eval.Leaf

/-!
# Search for a cover of a box by leaves that the evaluator accepts

Not part of the library and not trusted: this program only proposes a subdivision.  It runs the
definitions `Scalar.checkLeaf` and `Scalar.checkAnti` of the library on a box, and bisects the
box when no test succeeds.  The result is a binary tree, printed in preorder, one node per line:

* `L kind`: a leaf accepted by the test of that kind (`o` ordered, `z` order zero, `f` first
  order, `a` the convexity test);
* `X`: a box with `B.2 < A.1`, left out in the mode `outer` (the cover of `A ≤ B`);
* `S dim num den`: a split of the coordinate `dim` (`A`, `B`, `k`; `D` for `A` and `B` together
  in the mode `diag`) at the point `num / den`, followed by the two subtrees.

`scripts/gen_cover.py` turns the trees into the files of
`Auctions/Partnership/Scalar/Cover/`, where the kernel evaluates every leaf again.

Usage: `lake env lean --run scripts/gen_cover.lean MODE P C A0 A1 B0 B1 K0 K1 MAXDEPTH`, with
`MODE` one of `outer`, `full`, `diag`, `anti` and the other arguments rationals `n/d`.
-/

open Auctions.Scalar Auctions.FixedPoint

def parseRat (s : String) : ℚ :=
  match s.splitOn "/" with
  | [n] => (n.toInt!.toNat : ℚ) * (if n.startsWith "-" then -1 else 1)
  | [n, d] => (n.toInt! : ℚ) / (d.toNat! : ℚ)
  | _ => 0

def mid (q : ℚ × ℚ) : ℚ := (q.1 + q.2) / 2

def splitBox (mode : String) (dim : Nat) (b : Box) : String × ℚ × Box × Box :=
  match dim with
  | 0 =>
    let m := mid b.A
    if mode == "diag" then ("D", m, ⟨(b.A.1, m), (b.A.1, m), b.k⟩, ⟨(m, b.A.2), (m, b.A.2), b.k⟩)
    else ("A", m, ⟨(b.A.1, m), b.B, b.k⟩, ⟨(m, b.A.2), b.B, b.k⟩)
  | 1 => let m := mid b.B; ("B", m, ⟨b.A, (b.B.1, m), b.k⟩, ⟨b.A, (m, b.B.2), b.k⟩)
  | _ => let m := mid b.k; ("k", m, ⟨b.A, b.B, (b.k.1, m)⟩, ⟨b.A, b.B, (m, b.k.2)⟩)

/-- The kind of an accepted leaf, if a test succeeds.  `cheap` leaves out the first order. -/
def tryLeaf (mode : String) (P : ℕ) (c : ℚ) (b : Box) (cheap : Bool := false) : Option String :=
  if mode == "anti" then (if checkAnti P c b then some "a" else none)
  else if checkLeaf P c .ordered b then some "o"
  else if checkLeaf P c .zero b then some "z"
  else if !cheap && checkLeaf P c .first b then some "f"
  else none

def skipped (mode : String) (b : Box) : Bool := mode == "outer" && b.B.2 < b.A.1

def score (mode : String) (P : ℕ) (c : ℚ) (b : Box) (cheap : Bool) : Nat :=
  if skipped mode b then 0 else if (tryLeaf mode P c b cheap).isSome then 1 else 0

/-- The coordinate to split. -/
def chooseDim (mode : String) (P : ℕ) (c : ℚ) (b : Box) : Nat :=
  let A := ratI P b.A
  let B := ratI P b.B
  let K := ratI P b.k
  let dims : List Nat := if mode == "diag" then [0, 2] else [0, 1, 2]
  if mode != "anti" && boxOk P A B K && preOk P (pre P A B K) then
    let g := gradBox P (Ivl.ofRat P c) A B K
    let cA := magN g.1 * radN A
    let cB := magN g.2.1 * radN B
    let cK := magN g.2.2 * radN K
    if mode == "diag" then (if cK ≤ cA + cB then 0 else 2)
    else if cA ≥ cB && cA ≥ cK then 0 else if cB ≥ cK then 1 else 2
  else
    let w : Nat → ℚ := fun d =>
      match d with
      | 0 => b.A.2 - b.A.1
      | 1 => b.B.2 - b.B.1
      | _ => b.k.2 - b.k.1
    let sc : Nat → Nat := fun d =>
      let s := splitBox mode d b
      score mode P c s.2.2.1 true + score mode P c s.2.2.2 true
    let best := dims.foldl (fun (acc : Nat × Nat × ℚ) d =>
      let s := sc d
      if s > acc.2.1 || (s == acc.2.1 && w d > acc.2.2) then (d, s, w d) else acc)
      (dims.head!, sc dims.head!, w dims.head!)
    best.1

partial def search (mode : String) (P : ℕ) (c : ℚ) (out : IO.FS.Stream) (b : Box) (depth : Nat) :
    IO Unit := do
  if skipped mode b then out.putStrLn "X"
  else match tryLeaf mode P c b with
  | some kd => out.putStrLn s!"L {kd}"
  | none =>
    if depth == 0 then
      throw <| IO.userError s!"depth exhausted at {b.A} {b.B} {b.k}"
    let d := chooseDim mode P c b
    let s := splitBox mode d b
    out.putStrLn s!"S {s.1} {s.2.1.num} {s.2.1.den}"
    search mode P c out s.2.2.1 (depth - 1)
    search mode P c out s.2.2.2 (depth - 1)

def main (args : List String) : IO UInt32 := do
  match args with
  | [mode, p, c, a0, a1, b0, b1, k0, k1, md] =>
    let out ← IO.getStdout
    search mode p.toNat! (parseRat c) out
      ⟨(parseRat a0, parseRat a1), (parseRat b0, parseRat b1), (parseRat k0, parseRat k1)⟩
      md.toNat!
    return 0
  | _ =>
    IO.eprintln "usage: MODE P C A0 A1 B0 B1 K0 K1 MAXDEPTH"
    return 1
