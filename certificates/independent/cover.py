"""Global cover: prove F_U(A,B,k) = psi - U*D > 0 on K \\ int(N'), K = [1/2,1]^2 x [1/32,1/2].
Second program.  Exact integer interval arithmetic only (ivl.py).

Symmetry: F(A,B,k) = F(B,A,k) exactly (D = (1-k) E|V_A+V_B-1| is symmetric), so
only boxes meeting {A <= B} are needed; a box with A.lo >= B.hi lies in {A >= B}
and is the mirror image of a box of the cover (dropped, counted as 'mirror').

Box tests (each a rigorous lower bound of F_U on the closed box):
  C  corner/monotone bound:  F >= psi(Alo,Blo) - U (1-klo) E(Ahi,Bhi,khi)
     (LEMMA MONO: on K, psi is nondecreasing in A and in B, and E is
      nondecreasing in A, B, k; E(hi) = D(hi)/(1-khi).)
  T  Taylor bound around the centre zc with the interval Hessian over the box:
        F(z) >= F(zc) - sum_i |g_i(zc)| r_i - 1/2 sum_ij |H_ij|_box r_i r_j
     applied to F_ord and/or F_cont (F = min(F_ord, F_cont), LEMMA MAX; when
     x+y >= 1 on the whole box F = F_ord, when x+y <= 1 on the whole box F = F_cont).
     Requires A.hi, B.hi < 1 (so x, y < 1 and both formulas are smooth on the box).
Otherwise the box is bisected.

Usage: python cover.py JOBID NJOBS     (restartable: state in out/job_JOBID.*)
"""
import sys, os, json, time
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ivl import Iv, ONE
from model import jets, D_point, psi_exact

L = Fr(968579669716, 10**12)
U = Fr(968579669717, 10**12)
UIV = Iv.frac(U)
# N' (dyadic, contains the numerical minimizer (0.84524206, 0.84524206, 0.07755481))
NA = (Fr(3460, 4096), Fr(3464, 4096))
NK = (Fr(317, 4096), Fr(319, 4096))
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "out")


def top_boxes():
    ks = [(Fr(1, 32), Fr(1, 16)), (Fr(1, 16), Fr(1, 8)), (Fr(1, 8), Fr(1, 4)), (Fr(1, 4), Fr(1, 2))]
    halves = [(Fr(1, 2), Fr(3, 4)), (Fr(3, 4), Fr(1))]
    out = []
    for k in ks:
        for a in halves:
            for b in halves:
                if a[0] >= b[1]:
                    continue  # mirror
                out.append((a, b, k))
    return out   # 12 boxes


def iv(q):
    return Iv.exact(q)


def in_N(box):
    a, b, k = box
    return (NA[0] <= a[0] and a[1] <= NA[1] and NA[0] <= b[0] and b[1] <= NA[1]
            and NK[0] <= k[0] and k[1] <= NK[1])


def corner(box):
    a, b, k = box
    psi_lo = psi_exact(iv(a[0]), iv(b[0]))
    Dhi = D_point(iv(a[1]), iv(b[1]), iv(k[1]))
    Ehi = Dhi / (1 - iv(k[1]))
    lb = psi_lo - UIV * (1 - iv(k[0])) * Ehi
    return lb.lo


def taylor(box):
    """returns (lower bound fixed-point int or None, gradient magnitudes for split choice)"""
    a, b, k = box
    if a[1] >= 1 or b[1] >= 1:
        return None, None
    Abox, Bbox, kbox = Iv(iv(a[0]).lo, iv(a[1]).hi), Iv(iv(b[0]).lo, iv(b[1]).hi), Iv(iv(k[0]).lo, iv(k[1]).hi)
    c = [(a[0] + a[1]) / 2, (b[0] + b[1]) / 2, (k[0] + k[1]) / 2]
    r = [Iv.exact((a[1] - a[0]) / 2), Iv.exact((b[1] - b[0]) / 2), Iv.exact((k[1] - k[0]) / 2)]
    Jb = jets(Abox, Bbox, kbox, UIV, want=("ord",))
    sx = Jb["x"].v + Jb["y"].v
    if sx.lo >= ONE:
        want = ("ord",)
    else:
        want = ("ord", "cont") if sx.hi > ONE else ("cont",)
    if "cont" in want:
        Jb = jets(Abox, Bbox, kbox, UIV, want=want)
    Jc = jets(iv(c[0]), iv(c[1]), iv(c[2]), UIV, want=want)
    lbs = []
    gmag = [0, 0, 0]
    for w in want:
        f = Jc[w]
        lb = f.v
        for i in range(3):
            gi = Iv(0, max(-f.g[i].lo, f.g[i].hi))
            lb = lb - gi * r[i]
            gmag[i] = max(gmag[i], max(-Jb[w].g[i].lo, Jb[w].g[i].hi) * r[i].hi)
        from jet import IDX
        q = Iv(0, 0)
        for t, (i, j) in enumerate(IDX):
            h = Jb[w].h[t]
            hm = Iv(0, max(-h.lo, h.hi))
            term = hm * r[i] * r[j]
            q = q + (term if i == j else term * 2)
        lb = lb - q / 2
        lbs.append(lb.lo)
    return min(lbs), gmag


def straddle_dims(box):
    """dims where an endpoint of N' lies strictly inside the box, if the box meets int N'"""
    nb = (NA, NA, NK)
    if not all(box[d][0] < nb[d][1] and nb[d][0] < box[d][1] for d in range(3)):
        return []
    return [d for d in range(3) if box[d][0] < nb[d][0] < box[d][1] or box[d][0] < nb[d][1] < box[d][1]]


def split(box, gmag):
    a, b, k = box
    w = [a[1] - a[0], b[1] - b[0], k[1] - k[0]]
    sd = straddle_dims(box)
    if sd:
        d = max(sd, key=lambda i: w[i])
        lo, hi = box[d]
        m = (lo + hi) / 2
        b1 = list(box); b2 = list(box)
        b1[d] = (lo, m); b2[d] = (m, hi)
        return [tuple(b1), tuple(b2)]
    if gmag is None or max(gmag) == 0:
        d = max(range(3), key=lambda i: w[i] * (1 if i < 2 else 2))
    else:
        d = max(range(3), key=lambda i: gmag[i])
    # never split below 2^-40 width (safety)
    if w[d] < Fr(1, 2**40):
        d = max(range(3), key=lambda i: w[i])
    lo, hi = box[d]
    m = (lo + hi) / 2
    b1 = list(box); b2 = list(box)
    b1[d] = (lo, m); b2[d] = (m, hi)
    return [tuple(b1), tuple(b2)]


def ser(box):
    return [[str(x) for x in iv_] for iv_ in box]


def deser(s):
    return tuple(tuple(Fr(x) for x in iv_) for iv_ in s)


def run(job, njobs):
    os.makedirs(OUT, exist_ok=True)
    ck = os.path.join(OUT, "job_%d.ckpt.json" % job)
    leaves_path = os.path.join(OUT, "job_%d.leaves" % job)
    if os.path.exists(ck):
        st = json.load(open(ck))
        stack = [deser(s) for s in st["stack"]]
        stats = st["stats"]
        with open(leaves_path, "r+") as fh:
            fh.truncate(st["leaves_bytes"])
    else:
        stack = [b for i, b in enumerate(top_boxes()) if i % njobs == job]
        stats = {"C": 0, "T": 0, "N": 0, "mirror": 0, "split": 0, "minlb": None, "secs": 0.0}
        open(leaves_path, "w").close()
    fh = open(leaves_path, "a")
    t0 = time.time(); last = t0
    secs0 = stats["secs"]
    while stack:
        box = stack.pop()
        a, b, k = box
        if a[0] >= b[1]:
            stats["mirror"] += 1
            fh.write("M %s\n" % json.dumps(ser(box)))
            continue
        if in_N(box):
            stats["N"] += 1
            fh.write("N %s\n" % json.dumps(ser(box)))
            continue
        lb = corner(box)
        meth = "C"
        gmag = None
        if lb <= 0:
            lb, gmag = taylor(box)
            meth = "T"
        if lb is not None and lb > 0:
            stats[meth] += 1
            m = stats["minlb"]
            lbf = lb / ONE
            if m is None or lbf < m:
                stats["minlb"] = lbf
            fh.write("%s %s %d\n" % (meth, json.dumps(ser(box)), lb))
            continue
        stats["split"] += 1
        stack.extend(split(box, gmag))
        now = time.time()
        if now - last > 60:
            fh.flush()
            stats["secs"] = secs0 + now - t0
            tmp = ck + ".tmp"
            json.dump({"stack": [ser(s) for s in stack], "stats": stats,
                       "leaves_bytes": fh.tell()}, open(tmp, "w"))
            os.replace(tmp, ck)
            print(time.strftime("%H:%M:%S"), "job", job, "stack", len(stack), stats, flush=True)
            last = now
    fh.flush()
    stats["secs"] = secs0 + time.time() - t0
    json.dump({"stack": [], "stats": stats, "leaves_bytes": fh.tell(), "done": True}, open(ck, "w"))
    print("DONE job", job, stats, flush=True)


if __name__ == "__main__":
    run(int(sys.argv[1]), int(sys.argv[2]))
