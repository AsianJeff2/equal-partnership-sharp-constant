"""Box-by-box comparison with the first program's witness (../original/cover.json), using ONLY
the second program's code for the predicates:
 1. rebuild every leaf box of the witness from its path; check with this program's own partition checker that
    the leaves tile K exactly;
 2. every 'local' leaf lies in the paper's N; list its position relative to N' (local.py);
 3. every 'bound' leaf: prove F_U >= 0 on it with this program's box tests (corner/monotone, Taylor);
    if a leaf fails, bisect it (depth <= 12) and prove all pieces; record leaves that needed
    splitting, and any leaf that could not be proved.
Usage: python compare_original.py PART NPARTS  -> out/cmp_original_PART.json
"""
import sys, os, json, time
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ivl import ONE
import cover
from verify_cover import partition  # importing runs the tiling check of out/job_*.leaves too (prints PASS)

here = os.path.dirname(os.path.abspath(__file__))
ORIG = os.path.join(here, "..", "original", "cover.json")
o = json.load(open(ORIG))
root = tuple(tuple(Fr(x) for x in iv) for iv in o["root"])
assert root == ((Fr(1, 2), Fr(1)), (Fr(1, 2), Fr(1)), (Fr(1, 32), Fr(1, 2)))
NPAPER = ((Fr(845, 1000), Fr(8455, 10000)), (Fr(845, 1000), Fr(8455, 10000)), (Fr(773, 10000), Fr(778, 10000)))


def box_of(path):
    b = list(root)
    for s in range(0, len(path), 2):
        d, e = int(path[s]), int(path[s + 1])
        lo, hi = b[d]
        m = (lo + hi) / 2
        b[d] = (lo, m) if e == 0 else (m, hi)
    return tuple(b)


def prove(box, depth=0):
    """returns number of pieces used, or None if not proved"""
    if cover.corner(box) > 0:
        return 1
    lb, g = cover.taylor(box)
    if lb is not None and lb > 0:
        return 1
    if depth >= 12:
        return None
    total = 0
    for b in cover.split(box, g) if not cover.straddle_dims(box) else _plain_split(box, g):
        r = prove(b, depth + 1)
        if r is None:
            return None
        total += r
    return total


def _plain_split(box, g):
    # the witness's leaves are not aligned with N'; do not force N'-straddle splits here
    a, b, k = box
    w = [a[1] - a[0], b[1] - b[0], k[1] - k[0]]
    d = max(range(3), key=lambda i: (g[i] if g else 0) or w[i])
    lo, hi = box[d]
    m = (lo + hi) / 2
    b1 = list(box); b2 = list(box)
    b1[d] = (lo, m); b2[d] = (m, hi)
    return [tuple(b1), tuple(b2)]


if __name__ == "__main__":
    part, nparts = int(sys.argv[1]), int(sys.argv[2])
    leaves = [(box_of(p), r) for p, r in o["leaves"]]
    res = {"part": part, "nparts": nparts}
    if part == 0:
        partition(root, [b for b, _ in leaves])
        res["tiling_PASS"] = True
        loc = [b for b, r in leaves if r == "local"]
        res["local_leaves"] = len(loc)
        res["local_inside_paper_N"] = all(all(NPAPER[d][0] <= b[d][0] and b[d][1] <= NPAPER[d][1] for d in range(3)) for b in loc)
        res["local_inside_Nprime"] = all(cover.in_N(b) for b in loc)
        hull = [(min(b[d][0] for b in loc), max(b[d][1] for b in loc)) for d in range(3)]
        res["local_hull"] = [[str(x) for x in iv] for iv in hull]
        res["local_hull_float"] = [[float(x) for x in iv] for iv in hull]
    t0 = time.time()
    split_needed = []
    failed = []
    n = 0
    for i, (b, r) in enumerate(leaves):
        if r != "bound" or i % nparts != part:
            continue
        n += 1
        pcs = prove(b)
        if pcs is None:
            failed.append([[str(x) for x in iv] for iv in b])
        elif pcs > 1:
            split_needed.append(pcs)
    res.update({"bound_leaves_checked": n, "proved_whole": n - len(split_needed) - len(failed),
                "proved_after_split": len(split_needed), "max_pieces": max(split_needed) if split_needed else 1,
                "failed": failed, "secs": time.time() - t0})
    json.dump(res, open(os.path.join(here, "out", "cmp_original_%d.json" % part), "w"), indent=1)
    print(json.dumps({k: v for k, v in res.items() if k != "failed"}), "failed", len(failed), flush=True)
