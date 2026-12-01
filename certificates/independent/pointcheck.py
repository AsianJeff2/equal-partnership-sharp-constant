"""Diagnostic: rigorous point values of F_U at random dyadic points of K outside N' (and of F_L
inside N'), to cross-check the cover's conclusion pointwise (not part of the proof)."""
import sys, os, random, time
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ivl import Iv, ONE
from model import D_point, psi_exact
from cover import U, L, NA, NK
random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 7)
n = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
UI, LI = Iv.frac(U), Iv.frac(L)
bad = 0; minout = None; minin = None; t0 = time.time()
for i in range(n):
    if i % 4 == 0:   # concentrate near the minimizer
        A = Fr(3462, 4096) + Fr(random.randint(-2**12, 2**12), 2**24)
        B = Fr(3462, 4096) + Fr(random.randint(-2**12, 2**12), 2**24)
        k = Fr(1270, 16384) + Fr(random.randint(-2**10, 2**10), 2**24)
    else:
        A = Fr(random.randint(2**19, 2**20), 2**20); B = Fr(random.randint(2**19, 2**20), 2**20)
        k = Fr(random.randint(2**15, 2**19), 2**20)
    Ai, Bi, ki = Iv.exact(A), Iv.exact(B), Iv.exact(k)
    D = D_point(Ai, Bi, ki); ps = psi_exact(Ai, Bi)
    inN = NA[0] <= A <= NA[1] and NA[0] <= B <= NA[1] and NK[0] <= k <= NK[1]
    if inN:
        v = (ps - LI * D).lo
        minin = v if minin is None else min(minin, v)
        bad += v <= 0
    else:
        v = (ps - UI * D).lo
        minout = v if minout is None else min(minout, v)
        bad += v <= 0
print("points", n, "bad", bad, "min F_U outside N'", minout / ONE if minout else None,
      "min F_L inside N'", minin / ONE if minin else None, "secs %.0f" % (time.time() - t0))
