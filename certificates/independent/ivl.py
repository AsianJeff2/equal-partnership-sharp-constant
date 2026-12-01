"""Rigorous interval arithmetic on fixed-point integers (second program).

An interval Iv(lo, hi) with integers lo <= hi denotes the closed real interval
[lo * 2^-P, hi * 2^-P].  Every operation returns an interval that CONTAINS the
exact real result for every choice of real arguments in the argument intervals
(outward rounding).  Only Python integers are used: no floats, no math library.

Rounding primitives (exact integer facts):
  floor(n / 2^P) = n >> P              (Python >> floors for negative n too)
  ceil(n / 2^P)  = -((-n) >> P)
  floor(n / d)   = n // d              (Python // floors for any signs)
  ceil(n / d)    = -((-n) // d)

Enclosure lemmas for elementary functions are stated next to the code that
uses them (LEMMA EXP, LEMMA LOG).
"""
from fractions import Fraction

P = 128
ONE = 1 << P


def _cdiv(n, d):
    return -((-n) // d)


class Iv:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        if hi is None:
            hi = lo
        assert lo <= hi, (lo, hi)
        self.lo = lo
        self.hi = hi

    # ---- constructors -------------------------------------------------
    @staticmethod
    def frac(q):
        """Enclosure of the rational q (Fraction or int)."""
        q = Fraction(q)
        n, d = q.numerator << P, q.denominator
        return Iv(n // d, _cdiv(n, d))

    @staticmethod
    def exact(q):
        """q must be exactly representable (dyadic with <= P fraction bits)."""
        q = Fraction(q)
        n = q.numerator << P
        assert n % q.denominator == 0, q
        v = n // q.denominator
        return Iv(v, v)

    @staticmethod
    def hull(a, b):
        return Iv(min(a.lo, b.lo), max(a.hi, b.hi))

    # ---- queries --------------------------------------------------------
    def flo(self):
        return Fraction(self.lo, ONE)

    def fhi(self):
        return Fraction(self.hi, ONE)

    def mid_float(self):
        return (self.lo + self.hi) / 2 / ONE

    def width(self):
        return self.hi - self.lo

    def pos(self):
        return self.lo > 0

    def contains_zero(self):
        return self.lo <= 0 <= self.hi

    def absmax(self):
        return max(-self.lo, self.hi)

    def __repr__(self):
        return "Iv[%.17g, %.17g]" % (self.lo / ONE, self.hi / ONE)

    # ---- arithmetic -----------------------------------------------------
    def __add__(self, o):
        if not isinstance(o, Iv):
            o = Iv.frac(o)
        return Iv(self.lo + o.lo, self.hi + o.hi)

    __radd__ = __add__

    def __neg__(self):
        return Iv(-self.hi, -self.lo)

    def __sub__(self, o):
        if not isinstance(o, Iv):
            o = Iv.frac(o)
        return Iv(self.lo - o.hi, self.hi - o.lo)

    def __rsub__(self, o):
        return Iv.frac(o) - self

    def __mul__(self, o):
        if not isinstance(o, Iv):
            if isinstance(o, int):
                if o >= 0:
                    return Iv(self.lo * o, self.hi * o)
                return Iv(self.hi * o, self.lo * o)
            o = Iv.frac(o)
        a, b, c, d = self.lo, self.hi, o.lo, o.hi
        if a >= 0 and c >= 0:
            lo, hi = a * c, b * d
        elif b <= 0 and d <= 0:
            lo, hi = b * d, a * c
        else:
            ps = (a * c, a * d, b * c, b * d)
            lo, hi = min(ps), max(ps)
        return Iv(lo >> P, -((-hi) >> P))

    __rmul__ = __mul__

    def sq(self):
        a, b = self.lo, self.hi
        if a >= 0:
            lo, hi = a * a, b * b
        elif b <= 0:
            lo, hi = b * b, a * a
        else:
            lo, hi = 0, max(a * a, b * b)
        return Iv(lo >> P, -((-hi) >> P))

    def __truediv__(self, o):
        if not isinstance(o, Iv):
            if isinstance(o, int) and o > 0:
                return Iv(self.lo // o, _cdiv(self.hi, o))
            o = Iv.frac(o)
        assert o.lo > 0 or o.hi < 0, ("division by interval containing 0", o)
        cands_lo = []
        cands_hi = []
        for n in (self.lo << P, self.hi << P):
            for d in (o.lo, o.hi):
                cands_lo.append(n // d)
                cands_hi.append(_cdiv(n, d))
        return Iv(min(cands_lo), max(cands_hi))

    def __rtruediv__(self, o):
        return Iv.frac(o) / self

    def recip(self):
        return Iv(ONE, ONE) / self

    def widen(self, ulps):
        return Iv(self.lo - ulps, self.hi + ulps)


# ---------------------------------------------------------------------------
# LEMMA EXP.  For real v with |v| <= 1/8 and N >= 1,
#   exp(v) = sum_{n<N} v^n/n! + R,  R = exp(xi) v^N / N!  for some xi between 0
#   and v (Lagrange), hence |R| <= e^{1/8} (1/8)^N / N! < 2 (1/8)^N / N!.
# For N = 40 this is < 2^-260 < 2^-P, so widening the partial-sum enclosure by
# one ulp on each side encloses exp(v).  Then exp(u) = exp(u / 2^s)^(2^s); the
# squarings are done on positive intervals (monotone), so the result encloses
# exp(u).  Range: the code asserts |u| <= 2^20.
# ---------------------------------------------------------------------------
_EXP_N = 40


def _exp_small(v):
    """v: Iv with |v| <= 1/8. Returns enclosure of exp(v) for all v in it."""
    # evaluate at both endpoints separately (exp is increasing)
    out = []
    for e in (v.lo, v.hi):
        x = Iv(e, e)
        s = Iv(ONE, ONE)
        t = Iv(ONE, ONE)
        for n in range(1, _EXP_N):
            t = (t * x) / n
            s = s + t
        out.append(s.widen(1))
    return Iv(out[0].lo, out[1].hi)


def _exp_point(u):
    """u: integer (exact fixed-point value u/2^P). Enclosure of exp(u/2^P)."""
    au = abs(u)
    assert au <= (1 << (P + 20)), "exp argument too large"
    s = 0
    while au > (ONE >> 4):  # floor(|u|/2^s) <= 2^-4, so |v| <= 1/16 + 2^-P < 1/8
        au >>= 1
        s += 1
    # recompute exactly: v = u / 2^s, enclose with floor/ceil
    v = Iv(u >> s, -((-u) >> s))
    r = _exp_small(v)
    for _ in range(s):
        r = r.sq()
    return r


def iexp(a):
    """Interval exp: increasing, so [exp(a.lo)_low, exp(a.hi)_high]."""
    if a.lo == a.hi:
        return _exp_point(a.lo)
    return Iv(_exp_point(a.lo).lo, _exp_point(a.hi).hi)


# ---------------------------------------------------------------------------
# LEMMA LOG.  For 0 <= w < 1, atanh(w) = sum_{j>=0} w^(2j+1)/(2j+1); all terms
# are >= 0 and the tail after N terms is at most
#   sum_{j>=N} w^(2j+1)/(2N+1) = w^(2N+1) / ((2N+1)(1-w^2)).
# For q in [1,2): log q = 2 atanh(w), w = (q-1)/(q+1) in [0, 1/3); then
# (1-w^2) >= 8/9 and with N = 50 the tail is <= (9/8) 3^-101/101 < 2^-166.
# log 2 = 2 atanh(1/3).  For m = q 2^e (q in [1,2)): log m = e log 2 + log q.
# ---------------------------------------------------------------------------
_LOG_N = 50


def _atanh_frac(wnum, wden):
    """Enclosure of atanh(w) for rational 0 <= w = wnum/wden <= 1/3."""
    w = Iv.frac(Fraction(wnum, wden))
    w2 = w.sq()
    s = Iv(0, 0)
    t = w
    for j in range(_LOG_N):
        s = s + t / (2 * j + 1)
        t = t * w2
    # t now encloses w^(2N+1); tail <= (9/8) t / (2N+1)
    tail_hi = (t.hi * 9) // (8 * (2 * _LOG_N + 1)) + 1
    return Iv(s.lo, s.hi + tail_hi)


LN2 = _atanh_frac(1, 3) * 2


def _log_point(m):
    """m: positive integer (fixed-point value m/2^P). Enclosure of log(m/2^P)."""
    assert m > 0
    bl = m.bit_length()
    base = 1 << (bl - 1)  # m in [base, 2 base)
    e = (bl - 1) - P
    lq = _atanh_frac(m - base, m + base) * 2
    return LN2 * e + lq


def ilog(a):
    assert a.lo > 0, ("log of nonpositive", a)
    if a.lo == a.hi:
        return _log_point(a.lo)
    return Iv(_log_point(a.lo).lo, _log_point(a.hi).hi)


def ipow(a, b):
    """a^b = exp(b log a) for a > 0 (natural interval extension)."""
    return iexp(ilog(a) * b)
