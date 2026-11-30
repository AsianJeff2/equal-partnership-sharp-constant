/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions

/-!
# Axiom audit of the whole library

`AxiomAudit.lean` prints the axioms behind each headline theorem.  This file checks every
declaration of every `Auctions` module: compiling it fails if any of them depends on an axiom
other than `propext`, `Classical.choice` and `Quot.sound`.  In particular it fails on `sorryAx`,
the axiom Lean inserts for an unfinished proof.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? c | continue
    let module := env.header.moduleNames[idx.toNat]!
    unless (`Auctions).isPrefixOf module do continue
    checked := checked + 1
    for a in ← collectAxioms c do
      unless allowed.contains a do bad := bad.push (c, a)
  if checked < 1000 then
    throwError "axiom audit: only {checked} declarations found; the library was not loaded"
  unless bad.isEmpty do
    throwError "axiom audit FAILED: {bad.size} uses of non-standard axioms, the first ones: {bad.toList.take 20}"
  logInfo m!"axiom audit: {checked} declarations checked, all depend only on propext, Classical.choice and Quot.sound"
