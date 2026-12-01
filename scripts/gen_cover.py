#!/usr/bin/env python3
"""Generator of the files of Auctions/Partnership/Scalar/Cover/ (not trusted).

Two steps:

  1. search:   for every region below, run scripts/gen_cover.lean (the tests of the library,
               run by the Lean interpreter) and store the tree of the subdivision in
               TREEDIR/<region>.tree;
  2. generate: turn the trees into Lean files: lists of leaves that the kernel evaluates
               (`checkLeaves P c [...] = true := by decide +kernel`) and a tree of splitting
               lemmas that ends in one statement per region.

Usage, from the root of the repository:

    python3 scripts/gen_cover.py search   TREEDIR [JOBS]
    python3 scripts/gen_cover.py generate TREEDIR

Nothing here is part of the proof: the generated files are checked by Lean like any other
file, and a wrong tree or a rejected leaf makes the build fail.
"""
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Fr

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, "Auctions", "Partnership", "Scalar", "Cover")
MOD = "Auctions.Partnership.Scalar.Cover"

BETA2 = "968582/1000000"
DIAGL = "968579669716/1000000000000"
# The box C of the convexity condition.
CA0, CA1, CK0, CK1 = "163/200", "7/8", "3/50", "1/10"

# name, mode, precision, constant (search), constant (Lean), box, title
REGIONS = [
    ("OuterLow", "outer", 56, BETA2, "beta2", ("1/2", "1", "1/2", "1", "1/32", CK0),
     "the outer cover, `k ∈ [1/32, 3/50]`"),
    ("OuterMidLeft", "outer", 56, BETA2, "beta2", ("1/2", CA0, "1/2", "1", CK0, CK1),
     "the outer cover, `k ∈ [3/50, 1/10]`, `A ∈ [1/2, 163/200]`"),
    ("OuterMidRight", "outer", 56, BETA2, "beta2", (CA1, "1", "1/2", "1", CK0, CK1),
     "the outer cover, `k ∈ [3/50, 1/10]`, `A ∈ [7/8, 1]`"),
    ("OuterMidTop", "outer", 56, BETA2, "beta2", (CA0, CA1, CA1, "1", CK0, CK1),
     "the outer cover, `k ∈ [3/50, 1/10]`, `A ∈ [163/200, 7/8]`, `B ∈ [7/8, 1]`"),
    ("OuterHighA", "outer", 56, BETA2, "beta2", ("1/2", "1", "1/2", "1", CK1, "1/8"),
     "the outer cover, `k ∈ [1/10, 1/8]`"),
    ("OuterHighB", "outer", 56, BETA2, "beta2", ("1/2", "1", "1/2", "1", "1/8", "1/4"),
     "the outer cover, `k ∈ [1/8, 1/4]`"),
    ("OuterHighC", "outer", 56, BETA2, "beta2", ("1/2", "1", "1/2", "1", "1/4", "1/2"),
     "the outer cover, `k ∈ [1/4, 1/2]`"),
    ("Diag", "diag", 64, DIAGL, "diagL", ("1/2", "1", "1/2", "1", "1/32", "1/2"),
     "the cover of the diagonal"),
    ("Conv", "anti", 48, "7/8", "(7/8)", (CA0, CA1, CA0, CA1, CK0, CK1),
     "the cover of the box of the convexity condition"),
]

MAXDEPTH = 60
LEAVES_PER_THEOREM = 8
LEAVES_PER_FILE = 240
ATOMS_PER_THEOREM = 40

HEADER = """/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
"""


def search(treedir, jobs):
    os.makedirs(treedir, exist_ok=True)

    def run(reg):
        name, mode, prec, c, _, box, _ = reg
        cmd = ["lake", "env", "lean", "--run", "scripts/gen_cover.lean", mode, str(prec), c,
               *box, str(MAXDEPTH)]
        with open(os.path.join(treedir, name + ".tree"), "w") as f:
            r = subprocess.run(cmd, cwd=ROOT, stdout=f, stderr=subprocess.PIPE, text=True)
        return name, r.returncode, r.stderr.strip()

    with ThreadPoolExecutor(max_workers=jobs) as ex:
        for name, code, err in ex.map(run, REGIONS):
            print(name, "ok" if code == 0 else "FAILED: " + err)
            if code != 0:
                sys.exit(1)


def q(x):
    """A rational as a Lean term (an argument)."""
    return str(x.numerator) if x.denominator == 1 else f"({x.numerator}/{x.denominator})"


def qi(x):
    """A rational inside a pair."""
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


class Node:
    __slots__ = ("tag", "kind", "dim", "m", "l", "r", "box", "idx", "term", "atoms")


def parse(lines, mode, box):
    """The tree, built without recursion (the trees are deep)."""
    it = iter(lines)
    root = Node()
    root.box = box
    stack = [root]
    leaves = []
    while stack:
        n = stack.pop()
        w = next(it).split()
        n.tag = w[0]
        if w[0] == "L":
            n.kind = w[1]
            n.idx = len(leaves)
            leaves.append(n)
        elif w[0] == "S":
            n.dim = w[1]
            n.m = Fr(int(w[2]), int(w[3]))
            a0, a1, b0, b1, k0, k1 = n.box
            m = n.m
            n.l, n.r = Node(), Node()
            if n.dim == "A":
                n.l.box, n.r.box = (a0, m, b0, b1, k0, k1), (m, a1, b0, b1, k0, k1)
            elif n.dim == "D":
                n.l.box, n.r.box = (a0, m, a0, m, k0, k1), (m, a1, m, a1, k0, k1)
            elif n.dim == "B":
                n.l.box, n.r.box = (a0, a1, b0, m, k0, k1), (a0, a1, m, b1, k0, k1)
            else:
                n.l.box, n.r.box = (a0, a1, b0, b1, k0, m), (a0, a1, b0, b1, m, k1)
            assert n.l.box[0] < n.l.box[1] and n.r.box[0] < n.r.box[1]
            assert n.l.box[4] < n.l.box[5] and n.r.box[4] < n.r.box[5]
            stack.append(n.r)
            stack.append(n.l)
        else:
            assert w[0] == "X" and mode == "outer" and n.box[3] < n.box[0]
    assert next(it, None) is None
    return root, leaves


KIND = {"o": ".ordered", "z": ".zero", "f": ".first"}


def box_term(b):
    a0, a1, b0, b1, k0, k1 = b
    return f"⟨({qi(a0)}, {qi(a1)}), ({qi(b0)}, {qi(b1)}), ({qi(k0)}, {qi(k1)})⟩"


def generate_region(reg, treedir):
    name, mode, prec, _, cname, box, title = reg
    box = tuple(Fr(s) for s in box)
    with open(os.path.join(treedir, name + ".tree")) as f:
        lines = [ln for ln in f.read().splitlines() if ln.strip()]
    root, leaves = parse(lines, mode, box)
    d = os.path.join(OUT, name)
    os.makedirs(d, exist_ok=True)
    for old in os.listdir(d):
        if old.endswith(".lean"):
            os.remove(os.path.join(d, old))
    anti = mode == "anti"
    check = "checkAntis" if anti else "checkLeaves"
    tail = "checkAntis_tail" if anti else "checkLeaves_tail"
    leaf = {"outer": "leafLe", "full": "leaf", "diag": "leafDiag", "anti": "leafAnti"}[mode]

    # Files of leaves.
    nfiles = (len(leaves) + LEAVES_PER_FILE - 1) // LEAVES_PER_FILE
    mods = []
    for fi in range(nfiles):
        part = leaves[fi * LEAVES_PER_FILE:(fi + 1) * LEAVES_PER_FILE]
        mod = f"Leaves{fi:02d}"
        mods.append(mod)
        s = [HEADER + f"import {MOD}.Basic\n",
             f"/-!\n# Leaves of {title}, part {fi + 1} of {nfiles}\n\n"
             f"Generated by `scripts/gen_cover.py`; do not edit.  Every theorem is one "
             f"evaluation by the kernel\nof the test of the evaluator on a list of "
             f"at most {LEAVES_PER_THEOREM} boxes, at the precision `{prec}`.\n-/\n",
             f"namespace Auctions.Scalar.Cover.{name}\n"]
        for j in range(0, len(part), LEAVES_PER_THEOREM):
            grp = part[j:j + LEAVES_PER_THEOREM]
            ci = grp[0].idx // LEAVES_PER_THEOREM
            items = []
            for n in grp:
                bt = box_term(n.box)
                items.append(bt if anti else f"({KIND[n.kind]}, {bt})")
            body = ",\n    ".join(items)
            s.append(f"theorem c{ci} : {check} {prec} {cname} [\n    {body}] = true := by\n"
                     f"  decide +kernel\n")
        s.append(f"end Auctions.Scalar.Cover.{name}\n")
        with open(os.path.join(d, mod + ".lean"), "w") as f:
            f.write("\n".join(s))

    # The tree of splitting lemmas.
    if mode == "diag":
        def stmt(b):
            return f"OnDiag {cname} {q(b[0])} {q(b[1])} {q(b[4])} {q(b[5])}"
    else:
        pred = {"outer": "GapLe", "full": "Gap", "anti": "Anti"}[mode]

        def stmt(b):
            return f"OnBox ({pred} {cname}) " + " ".join(q(x) for x in b)
    split = {"A": "splitA", "B": "splitB", "k": "splitDK" if mode == "diag" else "splitK",
             "D": "splitD"}
    thms = []

    def name_it(n):
        """Make the node a theorem of its own and refer to it."""
        if n.atoms == 1 and "\n" not in n.term:
            return
        t = f"t{len(thms)}"
        thms.append(f"theorem {t} : {stmt(n.box)} :=\n  {n.term}\n")
        n.term, n.atoms = t, 1

    # Postorder without recursion.
    order, stack = [], [root]
    while stack:
        n = stack.pop()
        order.append(n)
        if n.tag == "S":
            stack.append(n.l)
            stack.append(n.r)
    for n in reversed(order):
        if n.tag == "L":
            t = f"c{n.idx // LEAVES_PER_THEOREM}"
            for _ in range(n.idx % LEAVES_PER_THEOREM):
                t = f"({tail} {t})"
            n.term, n.atoms = f"({leaf} {t})", 1
        elif n.tag == "X":
            n.term, n.atoms = "(skipLe (by decide +kernel))", 1
        else:
            if n.l.atoms + n.r.atoms > ATOMS_PER_THEOREM:
                name_it(n.l)
                name_it(n.r)
            lt = n.l.term.replace("\n", "\n ")
            rt = n.r.term.replace("\n", "\n ")
            n.term = f"({split[n.dim]} {q(n.m)}\n {lt}\n {rt})"
            n.atoms = n.l.atoms + n.r.atoms
    final = f"theorem cover : {stmt(root.box)} :=\n  {root.term}\n"
    s = [HEADER + "".join(f"import {MOD}.{name}.{m}\n" for m in mods),
         f"/-!\n# The tree of {title}\n\n"
         f"Generated by `scripts/gen_cover.py`; do not edit.  The statement `cover` on the "
         f"whole region follows\nfrom the {len(leaves)} leaves by the splitting lemmas of "
         f"`{MOD}.Basic`.\n-/\n",
         f"namespace Auctions.Scalar.Cover.{name}\n"] + thms + [final,
         f"end Auctions.Scalar.Cover.{name}\n"]
    with open(os.path.join(d, "Tree.lean"), "w") as f:
        f.write("\n".join(s))
    kinds = {}
    for n in leaves:
        kinds[n.kind] = kinds.get(n.kind, 0) + 1
    return name, len(leaves), kinds, nfiles, [f"{MOD}.{name}.{m}" for m in mods + ["Tree"]]


def generate(treedir):
    allmods = []
    for reg in REGIONS:
        name, n, kinds, nfiles, mods = generate_region(reg, treedir)
        allmods += mods
        print(f"{name}: {n} leaves {kinds}, {nfiles} files of leaves")
    print("modules:")
    for m in allmods:
        print("import " + m)


if __name__ == "__main__":
    if len(sys.argv) >= 3 and sys.argv[1] == "search":
        search(sys.argv[2], int(sys.argv[3]) if len(sys.argv) > 3 else 6)
    elif len(sys.argv) == 3 and sys.argv[1] == "generate":
        generate(sys.argv[2])
    else:
        print(__doc__)
        sys.exit(1)
