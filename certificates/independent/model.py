"""The objective on K = [1/2,1]^2 x [1/32,1/2].  Second program.

Notation (derived from the definitions; paper, Section 4.13 and Appendix D.4):
  a(t) = min(1, A t^-k),  b(t) = min(1, B (1-t)^-k),  x = A^(1/k), y = B^(1/k)
  E(A,B,k) = E|V_A + V_B - 1| = int_0^1 [1 - a - b + 2ab] dt
  psi = 1 - A - B + 2AB,  D = (1-k) E,  F_c = psi - c D.
Closed forms:
  D_ord  = A + B - k(x+y) - 1 + k                              (valid if x+y >= 1)
  D_cont = 1 - k + k(x+y) + A + B - 2A(1-y)^(1-k) - 2B(1-x)^(1-k)
           + 2(1-k) A B [Jf(1-y,k) - Jf(x,k)]                  (x, y < 1)
  LEMMA MAX: for x, y < 1,  D = max(D_ord, D_cont)  (D_cont - D_ord equals
  2(1-k) times the oriented integral int_x^{1-y} (1-A t^-k)(1-B(1-t)^-k) dt,
  which is >= 0 iff x <= 1-y; when x+y >= 1 the true D is D_ord).
  Hence F_c = min(F_ord, F_cont).
"""
from fractions import Fraction
from ivl import Iv, ONE, iexp, ilog
from jet import Jet, jexp, jlog, jrecip, compose2
from jbeta import Jf_box, Jf_point


def jet_Jf(z, k):
    zv, kv = z.v, k.v
    assert zv.lo > 0 and zv.hi < ONE, ("Jf argument out of (0,1)", zv)
    G, Gk, Gkk = Jf_box(zv, kv)
    q = zv * (1 - zv)
    lq = ilog(q)
    w = iexp(-(kv * lq))
    Gz = w
    Gzk = -(w * lq)
    Gzz = -(kv * w * (1 - zv * 2) / q)
    return compose2(z, k, G, Gz, Gk, Gzz, Gzk, Gkk)


def _xvar(Aj, rk, A_is_one):
    if A_is_one:
        return Jet.const(1)
    return jexp(jlog(Aj) * rk)


def jets(A, B, k, c, want=("ord", "cont")):
    """A, B, k: Iv (box ranges).  Returns dict with psi, x, y and the jets of
    F_ord and/or F_cont = psi - c*D (c an Iv)."""
    Aj, Bj, kj = Jet.var(A, 0), Jet.var(B, 1), Jet.var(k, 2)
    rk = jrecip(kj)
    x = _xvar(Aj, rk, A.lo == ONE)
    y = _xvar(Bj, rk, B.lo == ONE)
    psi = 1 - Aj - Bj + (Aj * Bj).scale(2)
    out = {"psi": psi, "x": x, "y": y}
    s = x + y
    if "ord" in want:
        Dord = Aj + Bj - kj * s - 1 + kj
        out["ord"] = psi - Dord.scale(c)
    if "cont" in want:
        om = 1 - kj
        e1 = jexp(om * jlog(1 - y))
        e2 = jexp(om * jlog(1 - x))
        H = jet_Jf(1 - y, kj) - jet_Jf(x, kj)
        Dc = (1 - kj) + kj * s + Aj + Bj - (Aj * e1).scale(2) - (Bj * e2).scale(2) \
            + (om * Aj * Bj * H).scale(2)
        out["cont"] = psi - Dc.scale(c)
    return out


# ---------------------------------------------------------------------------
# scalar point evaluation (value only) used by the monotone corner bound
def _x_point(A, k):
    if A.lo == ONE:
        return Iv(ONE, ONE)
    return iexp(ilog(A) / k)


def D_point(A, B, k):
    """Enclosure of the true D at a point (A,B,k) of K (point Ivs)."""
    x = _x_point(A, k)
    y = _x_point(B, k)
    s = x + y
    Dord = A + B - k * s - 1 + k
    if s.lo >= ONE:
        return Dord
    assert x.hi < ONE and y.hi < ONE
    om = 1 - k
    e1 = iexp(om * ilog(1 - y))
    e2 = iexp(om * ilog(1 - x))
    H = Jf_box(1 - y, k)[0] - Jf_box(x, k)[0]
    Dc = om + k * s + A + B - A * e1 * 2 - B * e2 * 2 + om * A * B * H * 2
    if s.hi <= ONE:
        return Dc
    return Iv(max(Dord.lo, Dc.lo), max(Dord.hi, Dc.hi))   # D = max(Dord, Dc)


def psi_exact(A, B):
    return 1 - A - B + 2 * A * B
