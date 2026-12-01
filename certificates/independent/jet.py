"""Second-order interval jets in three variables (A, B, k).  Second program.

A Jet holds interval enclosures of a function's value, gradient (3) and
Hessian (6 entries: 00,01,02,11,12,22) valid simultaneously at every point of
the current box.  Correctness: by induction over the expression, if each
argument jet encloses the true value/derivatives at every point z of the box,
then the chain/product-rule formulas evaluated in interval arithmetic enclose
those of the result at z, provided every univariate function's f, f', f'' are
enclosed over the whole value-interval of its argument (interval inclusion
monotonicity).  When the box is a single point this is an ordinary rigorous
point evaluation.
"""
from ivl import Iv, ONE, iexp, ilog

IDX = ((0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2))
ZERO = Iv(0, 0)


class Jet:
    __slots__ = ("v", "g", "h")

    def __init__(self, v, g, h):
        self.v = v
        self.g = g
        self.h = h

    @staticmethod
    def const(c):
        if not isinstance(c, Iv):
            c = Iv.frac(c)
        return Jet(c, [ZERO] * 3, [ZERO] * 6)

    @staticmethod
    def var(iv, i):
        g = [ZERO] * 3
        g[i] = Iv(ONE, ONE)
        return Jet(iv, g, [ZERO] * 6)

    def __add__(self, o):
        if not isinstance(o, Jet):
            return Jet(self.v + o, self.g, self.h)
        return Jet(self.v + o.v, [a + b for a, b in zip(self.g, o.g)],
                   [a + b for a, b in zip(self.h, o.h)])

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.v, [-a for a in self.g], [-a for a in self.h])

    def __sub__(self, o):
        if not isinstance(o, Jet):
            return Jet(self.v - o, self.g, self.h)
        return Jet(self.v - o.v, [a - b for a, b in zip(self.g, o.g)],
                   [a - b for a, b in zip(self.h, o.h)])

    def __rsub__(self, o):
        return (-self) + o

    def scale(self, c):
        """multiply by a constant (Iv, int or Fraction)."""
        return Jet(self.v * c, [a * c for a in self.g], [a * c for a in self.h])

    def __mul__(self, o):
        if not isinstance(o, Jet):
            return self.scale(o)
        u, w = self, o
        v = u.v * w.v
        g = [u.g[i] * w.v + u.v * w.g[i] for i in range(3)]
        h = []
        for t, (i, j) in enumerate(IDX):
            h.append(u.h[t] * w.v + u.g[i] * w.g[j] + u.g[j] * w.g[i] + u.v * w.h[t])
        return Jet(v, g, h)

    __rmul__ = __mul__

    def apply(self, f0, f1, f2):
        """compose with univariate f; f0,f1,f2 enclose f,f',f'' over self.v."""
        g = [f1 * a for a in self.g]
        h = [f2 * (self.g[i] * self.g[j]) + f1 * self.h[t]
             for t, (i, j) in enumerate(IDX)]
        return Jet(f0, g, h)


def jexp(u):
    e = iexp(u.v)
    return u.apply(e, e, e)


def jlog(u):
    r = u.v.recip()
    return u.apply(ilog(u.v), r, -r.sq())


def jrecip(u):
    r = u.v.recip()
    r2 = r.sq()
    return u.apply(r, -r2, r2 * r * 2)


def compose2(z, k, G, Gz, Gk, Gzz, Gzk, Gkk):
    """jet of G(z(.), k(.)) given enclosures of G and its partials over the
    value ranges z.v x k.v."""
    g = [Gz * z.g[i] + Gk * k.g[i] for i in range(3)]
    h = []
    for t, (i, j) in enumerate(IDX):
        h.append(Gzz * (z.g[i] * z.g[j])
                 + Gzk * (z.g[i] * k.g[j] + z.g[j] * k.g[i])
                 + Gkk * (k.g[i] * k.g[j])
                 + Gz * z.h[t] + Gk * k.h[t])
    return Jet(G, g, h)
