"""Independent coverage check of the global cover (out/job_*.leaves).  Second program.

Checks, in exact Fractions:
 1. every leaf lies in one of the 16 top boxes of K = [1/2,1]^2 x [1/32,1/2]
    (k split at 1/16, 1/8, 1/4; A, B split at 3/4);
 2. inside each top box the leaves form an exact bisection partition (recursive:
    a box is either one leaf, or for some coordinate every leaf lies in one
    half of it, and both halves verify) -- so the leaves tile K with disjoint
    interiors, no gaps, no overlaps;  the 4 top boxes with A.lo >= B.hi are
    mirror boxes (dropped by symmetry);
 3. leaves marked M satisfy A.lo >= B.hi; leaves marked N lie in N';
    leaves marked C/T carry a recorded positive lower bound;
 4. every point of K with A <= B lies in a C/T/N leaf (follows from 2, 3: a leaf
    containing a point with A < B has A.lo < B.hi, so it is not M; closure).
"""
import sys, os, json, glob
from fractions import Fraction as Fr
from collections import defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cover import NA, NK

here = os.path.dirname(os.path.abspath(__file__))
ks = [(Fr(1, 32), Fr(1, 16)), (Fr(1, 16), Fr(1, 8)), (Fr(1, 8), Fr(1, 4)), (Fr(1, 4), Fr(1, 2))]
halves = [(Fr(1, 2), Fr(3, 4)), (Fr(3, 4), Fr(1))]
tops = [(a, b, k) for k in ks for a in halves for b in halves]

def partition(box, ls):
    stack = [(box, ls)]
    while stack:
        box, ls = stack.pop()
        if len(ls) == 1 and ls[0] == box:
            continue
        assert len(ls) >= 2, ("gap", box)
        ok = False
        for d in range(3):
            m = (box[d][0] + box[d][1]) / 2
            lo = [l for l in ls if l[d][1] <= m]
            hi = [l for l in ls if l[d][0] >= m]
            if len(lo) + len(hi) == len(ls) and lo and hi:
                b1 = list(box); b2 = list(box)
                b1[d] = (box[d][0], m); b2[d] = (m, box[d][1])
                stack.append((tuple(b1), lo)); stack.append((tuple(b2), hi))
                ok = True
                break
        assert ok, ("not a bisection partition", box)



def main():
    global minlb
    leaves = []
    counts = defaultdict(int)
    minlb = None
    for f in sorted(glob.glob(os.path.join(here, "out", "job_*.leaves"))):
        for line in open(f):
            parts = line.split(" ", 1)
            meth = parts[0]
            rest = parts[1]
            if meth in ("C", "T"):
                js, lb = rest.rsplit(" ", 1)
                lb = int(lb)
                assert lb > 0
                minlb = lb if minlb is None else min(minlb, lb)
            else:
                js = rest
            box = tuple(tuple(Fr(x) for x in iv) for iv in json.loads(js))
            if meth == "M":
                assert box[0][0] >= box[1][1]
            if meth == "N":
                assert NA[0] <= box[0][0] and box[0][1] <= NA[1] and NA[0] <= box[1][0] and box[1][1] <= NA[1]
                assert NK[0] <= box[2][0] and box[2][1] <= NK[1]
            leaves.append((box, meth))
            counts[meth] += 1

    bytop = defaultdict(list)
    for box, meth in leaves:
        hit = [i for i, t in enumerate(tops) if all(t[d][0] <= box[d][0] and box[d][1] <= t[d][1] for d in range(3))]
        assert len(hit) == 1, box
        bytop[hit[0]].append(box)


    mirror_tops = 0
    for i, t in enumerate(tops):
        if t[0][0] >= t[1][1]:
            assert not bytop[i]
            mirror_tops += 1
            continue
        partition(t, bytop[i])
    from ivl import ONE
    print(json.dumps({"leaves": len(leaves), "by_method": dict(counts), "mirror_top_boxes": mirror_tops,
                      "min_recorded_lb": minlb / ONE, "PASS": True}))


if __name__ == "__main__":
    main()
