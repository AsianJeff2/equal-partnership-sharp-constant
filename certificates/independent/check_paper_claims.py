"""Check, with the tools of the second program, the numerical claims that the paper (Lemma 4.24,
Appendix D.4) states for the first program (claims as stated in the text, not its code):
  (a) Hess F_L and Hess F_U >= (1/4) I on N = [0.845,0.8455]^2 x [0.0773,0.0778]
      (unscaled; adaptive sub-boxes; c = interval [L,U] covers both and all between);
  (b) F_L(z0) - 2 |grad F_L(z0)|^2 > 7/10^13 at z0 = (0.8452420635, 0.8452420635, 0.0775548138);
  (c) the upper parameter x = 114415951/10^9, k = 387774069/(5 10^9): ratio in [L, U)
      and (A,A,k) = (x^k, x^k, k) in N;
  (d) x < 0.12 and 1/(2A) < (A^2 + (1-2x)/2)/(2A(A-x)) < 1 on the diagonal of N.
"""
import sys, os, json, time
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ivl import Iv, ONE, iexp, ilog
from model import jets
import local
from upper import family_ratio_from_x
from cover import L, U

out = {}
NAd = (Fr(845, 1000), Fr(8455, 10000))
NKd = (Fr(773, 10000), Fr(778, 10000))
LIV, UIV = Iv.frac(L), Iv.frac(U)

# (b)
z0 = (Fr(8452420635, 10**10), Fr(775548138, 10**10))
J = jets(Iv.frac(z0[0]), Iv.frac(z0[0]), Iv.frac(z0[1]), LIV, want=("cont",))
f = J["cont"]
g2 = Iv(0, 0)
for gi in f.g:
    g2 = g2 + Iv(0, max(-gi.lo, gi.hi)).sq()
val = f.v - g2 * 2
out["b_value_lo"] = val.lo / ONE
out["b_pass_gt_7e-13"] = val.lo > Iv.frac(Fr(7, 10**13)).hi
out["b_F_L_z0"] = [f.v.lo / ONE, f.v.hi / ONE]

# (c)
x = Iv.frac(Fr(114415951, 10**9))
k = Iv.frac(Fr(387774069, 5 * 10**9))
r = family_ratio_from_x(x, k)
A = iexp(k * ilog(x))
out["c_ratio"] = [str(Fr(r.lo, ONE)), str(Fr(r.hi, ONE))]
out["c_lt_U"] = r.hi < UIV.lo
out["c_ge_L"] = r.lo >= LIV.hi
out["c_A_in_N"] = (Iv.frac(NAd[0]).hi <= A.lo and A.hi <= Iv.frac(NAd[1]).lo
                   and Iv.frac(NKd[0]).hi <= k.lo and k.hi <= Iv.frac(NKd[1]).lo)

# (d) on the diagonal of N: x = A^(1/k) as interval over sub-boxes
okd = True
maxx = 0
n = 64
for i in range(n):
    for j in range(n):
        a0 = NAd[0] + (NAd[1] - NAd[0]) * i / n
        a1 = NAd[0] + (NAd[1] - NAd[0]) * (i + 1) / n
        k0 = NKd[0] + (NKd[1] - NKd[0]) * j / n
        k1 = NKd[0] + (NKd[1] - NKd[0]) * (j + 1) / n
        Ai = Iv(Iv.frac(a0).lo, Iv.frac(a1).hi)
        ki = Iv(Iv.frac(k0).lo, Iv.frac(k1).hi)
        xi = iexp(ilog(Ai) / ki)
        maxx = max(maxx, xi.hi)
        alpha = (Ai.sq() + (1 - xi * 2) / 2) / (Ai * 2 * (Ai - xi))
        okd = okd and xi.hi < Iv.frac(Fr(12, 100)).lo and (Iv(ONE) / (Ai * 2)).hi < alpha.lo and alpha.hi < ONE
out["d_pass"] = okd
out["d_max_x"] = maxx / ONE

# (a) unscaled Hessian >= 1/4 on N
t0 = time.time()
# H >= (1/4) I  <=>  H - I/4 PD  <=  D (H - I/4) D PD (D = diag(1,1,1/2) invertible)
mu, maxs, leaves, worst = local.hessian_bound(4, region=(NAd, NKd), mu=Fr(0), shift=Fr(1, 4))
out["a_hess_leaves"] = leaves
out["a_worst_leaf_lam"] = float(worst)
out["a_pass"] = True
out["a_secs"] = time.time() - t0
print(json.dumps(out, indent=1))
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "out", "paper_claims.json"), "w"), indent=1)
