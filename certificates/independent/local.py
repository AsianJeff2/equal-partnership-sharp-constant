"""Local part on N' = [3460/4096,3464/4096]^2 x [317/4096,319/4096].  Second program.

(H) For every c in [L,U] and every z in N': Hess F_c(z) >= mu I, mu = 1/8.
    N' is split into n^3 sub-boxes, then bisected adaptively.  On each leaf the
    jet (with c an interval [L,U]) gives an interval matrix [H0 - R, H0 + R] for
    the scaled Hessian D H D, D = diag(1,1,1/2) (H0 rational midpoint, R >= 0).
    For any symmetric M in it, lambda_min(M) >= lambda_min(H0) - ||M - H0||_2
    >= lambda_min(H0) - ||R||_F (Weyl).  lambda_min(H0) >= m is certified by
    H0 - m I positive definite (leading principal minors, exact Fractions,
    Sylvester).  The leaf passes if m - ceil(||R||_F) >= mu.  Then D H D >= mu I,
    so for any d, d^T H d = e^T (D H D) e >= mu |e|^2 >= mu |d|^2 with e = D^-1 d.
    On N' x + y < 1/2 is checked on every leaf, so D = D_cont (LEMMA MAX) and
    F_c is C^2 (indeed real-analytic) there.
(T) Taylor at a rational centre z0 in N': for z in N' (convex),
        F_L(z) >= F_L(z0) + g.(z - z0) + (mu/2)|z - z0|^2 >= F_L(z0) - |g|^2/(2 mu).
    The checker proves the right side > 0 with interval enclosures.
(X) x = A^(1/k) < 1/2 on N' (so the minimizer is in the diagonal family I(x,k)).
Usage: python local.py [n]   (default n = 4)
"""
import sys, os, json, time
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ivl import Iv, ONE
from jet import IDX
from model import jets
from cover import L, U, NA, NK

LIV, UIV = Iv.frac(L), Iv.frac(U)
CIV = Iv(LIV.lo, UIV.hi)


def F(iv):
    return Fr(iv.lo, ONE), Fr(iv.hi, ONE)


def sym(h):
    M = [[None] * 3 for _ in range(3)]
    for t, (i, j) in enumerate(IDX):
        M[i][j] = M[j][i] = h[t]
    return M


def pd(M):
    """exact Sylvester test for a symmetric 3x3 rational matrix"""
    d1 = M[0][0]
    d2 = M[0][0] * M[1][1] - M[0][1] ** 2
    d3 = (M[0][0] * (M[1][1] * M[2][2] - M[1][2] ** 2)
          - M[0][1] * (M[0][1] * M[2][2] - M[1][2] * M[0][2])
          + M[0][2] * (M[0][1] * M[1][2] - M[1][1] * M[0][2]))
    return d1 > 0 and d2 > 0 and d3 > 0


def isqrt_up(q):
    """rational upper bound of sqrt(q), q >= 0 Fraction"""
    import math
    n, d = q.numerator, q.denominator
    s = math.isqrt(n * d)
    if s * s < n * d:
        s += 1
    return Fr(s, d)


SCALE = Fr(1, 2)       # D = diag(1, 1, SCALE); D H D >= MU I implies H >= MU I (SCALE <= 1)
MU = Fr(1, 8)


def lam_lower(H0, lo=Fr(0), hi=Fr(16), it=24):
    """certified lower bound of lambda_min(H0) (exact Sylvester bisection)"""
    if not pd(H0):
        return None
    for _ in range(it):
        mid = (lo + hi) / 2
        if pd([[H0[p][q] - (mid if p == q else 0) for q in range(3)] for p in range(3)]):
            lo = mid
        else:
            hi = mid
    return lo


def box_hess(a, b, k, c=None, shift=Fr(0)):
    """returns (certified lower bound of lambda_min(D H D) over box, max x, R matrix)"""
    bx = [Iv(Iv.frac(t[0]).lo, Iv.frac(t[1]).hi) for t in (a, b, k)]
    J = jets(bx[0], bx[1], bx[2], CIV if c is None else c, want=("cont",))
    s = J["x"].v + J["y"].v
    assert s.hi < ONE // 2, "x+y not < 1/2 on N'"
    H = sym(J["cont"].h)
    d = [Fr(1), Fr(1), SCALE]
    H0 = [[d[p] * d[q] * ((Fr(H[p][q].lo, ONE) + Fr(H[p][q].hi, ONE)) / 2 - (shift if p == q else 0)) for q in range(3)] for p in range(3)]
    R = [[d[p] * d[q] * (Fr(H[p][q].hi, ONE) - Fr(H[p][q].lo, ONE)) / 2 for q in range(3)] for p in range(3)]
    rad = isqrt_up(sum(R[p][q] ** 2 for p in range(3) for q in range(3)))
    lam = lam_lower(H0)
    return (None if lam is None else lam - rad), Fr(J["x"].v.hi, ONE), R


def hessian_bound(n, region=None, c=None, mu=None, shift=Fr(0), part=0, nparts=1):
    """adaptive: certify lambda_min(D H D) >= mu on every leaf; returns (mu, maxx, nleaves)"""
    mu = MU if mu is None else mu
    NAr, NKr = (NA, NK) if region is None else region
    da = (NAr[1] - NAr[0]) / n
    dk = (NKr[1] - NKr[0]) / n
    stack = []
    for i in range(n):
        for j in range(n):
            for l in range(n):
                stack.append(((NAr[0] + i * da, NAr[0] + (i + 1) * da),
                              (NAr[0] + j * da, NAr[0] + (j + 1) * da),
                              (NKr[0] + l * dk, NKr[0] + (l + 1) * dk)))
    stack = [bx for i, bx in enumerate(stack) if i % nparts == part]
    leaves = 0
    maxs = Fr(0)
    worst = None
    while stack:
        a, b, k = stack.pop()
        lam, mx, R = box_hess(a, b, k, c, shift)
        maxs = max(maxs, mx)
        if lam is not None and (lam > mu if shift else lam >= mu):
            leaves += 1
            worst = lam if worst is None else min(worst, lam)
            continue
        # split the coordinate with the largest row sum of R scaled by width
        w = [a[1] - a[0], b[1] - b[0], k[1] - k[0]]
        assert min(w) > Fr(1, 2**30), "Hessian cannot be certified"
        p = max(range(3), key=lambda i: w[i] * (Fr(5, 2) if i == 2 else 1))
        box = [a, b, k]
        lo, hi = box[p]
        m = (lo + hi) / 2
        b1 = list(box); b2 = list(box)
        b1[p] = (lo, m); b2[p] = (m, hi)
        stack.append(tuple(b1)); stack.append(tuple(b2))
    return mu, maxs, leaves, worst


def refine_center():
    """Newton iteration in floating point on the symmetric minimizer of the ratio
    (only chooses z0; not part of the proof).  Without numpy, the centre recorded in
    out/z0.txt (the output of this iteration) is used."""
    try:
        import numpy as np
    except ImportError:
        here = os.path.dirname(os.path.abspath(__file__))
        a, k = open(os.path.join(here, "out", "z0.txt")).read().split()
        return Fr(a), Fr(k)
    z = np.array([0.8452420635, 0.0775548138])
    for _ in range(6):
        A, k = Fr(z[0]).limit_denominator(10**13), Fr(z[1]).limit_denominator(10**13)
        J = jets(Iv.frac(A), Iv.frac(A), Iv.frac(k), Iv.frac(L), want=("cont",))
        f = J["cont"]
        g = np.array([f.g[0].mid_float(), f.g[1].mid_float(), f.g[2].mid_float()])
        H = np.array([[0.0] * 3] * 3)
        for t, (i, j) in enumerate(IDX):
            H[i][j] = H[j][i] = f.h[t].mid_float()
        # minimise F_L over the full 3-space (stationary point of F_L ~ minimizer)
        dz = np.linalg.solve(H, -g)
        z = np.array([A + 0, k + 0], dtype=float) + np.array([(dz[0] + dz[1]) / 2, dz[2]])
    return Fr(z[0]).limit_denominator(10**12), Fr(z[1]).limit_denominator(10**12)


def taylor(z0, mu):
    A, k = z0
    assert NA[0] < A < NA[1] and NK[0] < k < NK[1]
    J = jets(Iv.frac(A), Iv.frac(A), Iv.frac(k), LIV, want=("cont",))
    # Iv.frac(A) is an enclosure of A of width <= 1 ulp; the bound below is valid for
    # every point of it, and we take z0 := any point of that (tiny) box inside N'.
    f = J["cont"]
    g2 = Iv(0, 0)
    for i in range(3):
        gi = Iv(0, max(-f.g[i].lo, f.g[i].hi))
        g2 = g2 + gi.sq()
    lb = f.v - g2 / (Iv.frac(mu) * 2)
    return f, lb


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    here = os.path.dirname(os.path.abspath(__file__))
    t0 = time.time()
    if len(sys.argv) > 3 and sys.argv[2] == "part":
        # parallel Hessian phase: python local.py n part i/m  -> out/hess_i_m.json
        i, m = map(int, sys.argv[3].split("/"))
        mu, maxx, nleaves, worst = hessian_bound(n, part=i, nparts=m)
        json.dump({"n": n, "part": i, "nparts": m, "mu": str(mu), "max_x": str(maxx), "leaves": nleaves,
                   "worst": str(worst), "secs": time.time() - t0},
                  open(os.path.join(here, "out", "hess_%d_%d.json" % (i, m)), "w"))
        print("part", i, m, "done", nleaves, float(worst), flush=True)
        sys.exit(0)
    if len(sys.argv) > 2 and sys.argv[2] == "combine":
        m = int(sys.argv[3])
        parts = [json.load(open(os.path.join(here, "out", "hess_%d_%d.json" % (i, m)))) for i in range(m)]
        assert all(p["n"] == n and p["nparts"] == m for p in parts) and sorted(p["part"] for p in parts) == list(range(m))
        mu = Fr(parts[0]["mu"]); nleaves = sum(p["leaves"] for p in parts)
        worst = min(Fr(p["worst"]) for p in parts); maxx = max(Fr(p["max_x"]) for p in parts)
    else:
        mu, maxx, nleaves, worst = hessian_bound(n)
    print("Hessian: n=%d initial split, %d leaves, certified mu = %s (worst leaf %.4f), max x on N' %.6f, %.1fs"
          % (n, nleaves, mu, float(worst), float(maxx), time.time() - t0), flush=True)
    assert mu > 0
    z0 = refine_center()
    f, lb = taylor(z0, mu)
    res = {"n": n, "hess_leaves": nleaves, "worst_leaf_lam": float(worst), "scale": str(SCALE), "mu": str(mu), "mu_float": float(mu), "max_x": float(maxx),
           "z0": [str(z0[0]), str(z0[0]), str(z0[1])],
           "F_L_z0": [f.v.lo / ONE, f.v.hi / ONE],
           "grad": [[gi.lo / ONE, gi.hi / ONE] for gi in f.g],
           "taylor_lb_lo": lb.lo / ONE, "taylor_lb_lo_exact": str(Fr(lb.lo, ONE)),
           "PASS": lb.lo > 0, "secs": time.time() - t0}
    print(json.dumps(res, indent=1))
    json.dump(res, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "out", "local.json"), "w"), indent=1)
