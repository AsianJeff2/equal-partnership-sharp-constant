"""Upper bound B(1/2) <= U.  Second program.

B(1/2) = inf_{0<x<1/2, 0<k<1} U(1/2,x,k), with (paper, Section 4, family I(x,k), q = 1/2)
  A = x^k, Ev = (A - k x)/(1-k), mu = 2 Ev - 1,
  R = (1-2x) - 2A[(1-x)^(1-k) - x^(1-k)]/(1-k) + A^2 (Jf(1-x) - Jf(x)),
  FB = mu/2 + R,  UB = (A^2 + k(1-2x)/2)/(1-k) - mu/2,  U(1/2,x,k) = UB/FB.
Two independent evaluations at one rational parameter:
 (i)  family formula above at x = A^(1/k) (interval), k rational;
 (ii) the three-parameter objective psi/D at (A, A, k) via model.D_point
      (identity: (1-k) UB = psi/2 and FB = E/2, so both are the same number).
Each is enclosed; the certificate is hi < U for both.  Also prints lo, to show
lo >= L (consistency with the lower bound; not needed for the upper bound).
Usage: python upper.py A_num/A_den k_num/k_den   (default: centre from out/local.json)
"""
import sys, os, json
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ivl import Iv, ONE, iexp, ilog
from jbeta import Jf_box
from model import D_point, psi_exact
from cover import L, U


def family_ratio_from_x(x, k):
    """x: Iv (may be an interval), k: point Iv"""
    A = iexp(k * ilog(x))
    om = 1 - k
    Ev = (A - k * x) / om
    mu = Ev * 2 - 1
    J1 = Jf_box(1 - x, k)[0]
    J0 = Jf_box(x, k)[0]
    R = (1 - x * 2) - A * (iexp(om * ilog(1 - x)) - iexp(om * ilog(x))) * 2 / om + A.sq() * (J1 - J0)
    FB = mu / 2 + R
    UB = (A.sq() + k * (1 - x * 2) / 2) / om - mu / 2
    return UB / FB


def family_ratio(A, k):
    Ai, ki = Iv.frac(A), Iv.frac(k)
    x = iexp(ilog(Ai) / ki)
    return family_ratio_from_x(x, ki)


def three_param_ratio(A, k):
    Ai, ki = Iv.frac(A), Iv.frac(k)
    # Iv.frac gives a <= 1 ulp enclosure; D_point needs point inputs, so evaluate at
    # both endpoints' hull by monotonicity is not available for the ratio; instead use
    # A, k that are exactly representable (dyadic) -- enforced here.
    Ai, ki = Iv.exact(A), Iv.exact(k)
    D = D_point(Ai, Ai, ki)
    return psi_exact(Ai, Ai) / D


def dyadic(q, bits=60):
    return Fr(round(q * 2**bits), 2**bits)


if __name__ == "__main__":
    here = os.path.dirname(os.path.abspath(__file__))
    if len(sys.argv) > 2:
        A, k = Fr(sys.argv[1]), Fr(sys.argv[2])
    else:
        z0 = json.load(open(os.path.join(here, "out", "local.json")))["z0"]
        A, k = Fr(z0[0]), Fr(z0[2])
    A, k = dyadic(A), dyadic(k)
    r1 = family_ratio(A, k)
    r2 = three_param_ratio(A, k)
    Ui = Iv.frac(U)
    Li = Iv.frac(L)
    res = {"A": str(A), "k": str(k), "x_approx": float(Fr(iexp(ilog(Iv.exact(A)) / Iv.exact(k)).lo, ONE)),
           "family_ratio": [str(Fr(r1.lo, ONE)), str(Fr(r1.hi, ONE))],
           "three_param_ratio": [str(Fr(r2.lo, ONE)), str(Fr(r2.hi, ONE))],
           "family_lt_U": r1.hi < Ui.lo, "three_lt_U": r2.hi < Ui.lo,
           "family_gt_L": r1.lo > Li.hi, "three_gt_L": r2.lo > Li.hi,
           "U_minus_ratio_hi": float(Fr(Ui.lo - max(r1.hi, r2.hi), ONE)),
           "ratio_lo_minus_L": float(Fr(min(r1.lo, r2.lo) - Li.hi, ONE))}
    print(json.dumps(res, indent=1))
    json.dump(res, open(os.path.join(here, "out", "upper.json"), "w"), indent=1)
