"""Enclosures of Jf(z,k) = int_0^z [t(1-t)]^(-k) dt and its k-derivatives
(z held fixed), for 0 < z < 1, 0 < k < 1.  Second program.

LEMMA J (series, 0 < z <= 1/2).  For t in [0, z], (1-t)^(-k) = sum_n c_n t^n
with c_n = (k)_n / n! in (0, 1], uniformly convergent on [0, z].  Hence
  J(z,k) = sum_{n>=0} T_n,   T_n = c_n z^(n+1-k) / (n+1-k).
Let h_n = sum_{i<n} 1/(k+i), s_n = sum_{i<n} 1/(k+i)^2, m_n = -log z + 1/(n+1-k).
Then (exact identities, logarithmic differentiation)
  dT_n/dk   = T_n (h_n + m_n),
  d2T_n/dk2 = T_n [(h_n + m_n)^2 - s_n + (n+1-k)^-2].
Nonnegativity: T_n = int_0^z c_n t^(n-k) dt and c_n is a polynomial in k with
nonnegative coefficients divided by n!, so c_n', c_n'' >= 0; with -log t >= 0
both k-derivatives of every T_n are integrals of nonnegative functions, so all
tails are >= 0.  Tail bounds for n >= N (using z^(1-k) <= 1, n+1-k > n,
h_n <= 1/k + 1 + log n <= 1/k + n, m_n <= |log z| + 1, M := 1/k + |log z| + 2):
  T_n <= z^n / n,  T_n' <= z^n (M + n)/n,  T_n'' <= z^n ((M+n)^2 + 1)/n.
For z <= 1/2:  sum_{n>=N} z^n <= 2 z^N,  sum_{n>=N} n z^n <= z^N (2N + 2).
So   tail0 <= 2 z^N / N,   tail1 <= 2 z^N (M/N + 1),
and for N >= M: (M+n)^2 + 1 <= 5 n^2, tail2 <= 5 z^N (2N + 2).
Termwise k-differentiation is justified by these bounds (uniform on compact
k-sets).  For 1/2 < z < 1:  Jf(z) = 2 J(1/2) - J(1-z)  (symmetry t -> 1-t),
and the same for the k-derivatives at fixed z.
"""
from ivl import Iv, ONE, P, iexp, ilog

_half_cache = {}


def _series(z, k):
    """z, k: point Ivs (exact fixed-point), 0 < z <= 1/2, 0 < k < 1.
    Returns (J, J_k, J_kk) enclosures."""
    assert z.lo == z.hi and k.lo == k.hi
    assert 0 < z.lo and 2 * z.hi <= ONE
    assert 0 < k.lo < ONE
    logz = ilog(z)                      # negative
    zpow = iexp(logz * (1 - k))         # z^(1-k)
    # M = 1/k + |log z| + 2  (upper bound)
    M = (Iv(ONE, ONE) / k).hi + (-logz.lo) + 2 * ONE   # fixed point int
    S0 = Iv(0, 0)
    S1 = Iv(0, 0)
    S2 = Iv(0, 0)
    c = Iv(ONE, ONE)       # c_n
    zn = Iv(ONE, ONE)      # z^n
    h = Iv(0, 0)
    s = Iv(0, 0)
    nlogz = -logz
    n = 0
    target = 1 << 24       # tails must be below 2^-(P-24); a smaller margin can fail to terminate (rounded z^N stalls at ~1 ulp)
    while True:
        a = (n + 1) - k                # n+1-k
        ra = Iv(ONE, ONE) / a
        T = c * zpow * zn * ra
        m = nlogz + ra
        hm = h + m
        S0 = S0 + T
        S1 = S1 + T * hm
        S2 = S2 + T * (hm.sq() - s + ra.sq())
        # advance to n+1
        kn = k + n
        rk = Iv(ONE, ONE) / kn
        h = h + rk
        s = s + rk.sq()
        c = c * kn / (n + 1)
        zn = zn * z
        n += 1
        N = n
        if N * ONE >= M and N >= 8:
            zN = zn.hi                   # upper bound of z^N (fixed point)
            t0 = (2 * zN) // N + 1
            t1 = (2 * zN * M) // (N * ONE) + 2 * zN + 1
            t2 = 5 * zN * (2 * N + 2) + 1
            if t2 <= target:
                break
    return (Iv(S0.lo, S0.hi + t0), Iv(S1.lo, S1.hi + t1), Iv(S2.lo, S2.hi + t2))


HALF = Iv(ONE >> 1, ONE >> 1)


def J_half(k):
    key = k.lo
    r = _half_cache.get(key)
    if r is None:
        r = _series(HALF, k)
        if len(_half_cache) > 20000:
            _half_cache.clear()
        _half_cache[key] = r
    return r


def Jf_point(z, k):
    """Point enclosure of (Jf, Jf_k, Jf_kk) at exact fixed-point z in (0,1), k."""
    assert z.lo == z.hi and 0 < z.lo < ONE
    if 2 * z.lo <= ONE:
        return _series(z, k)
    h0, h1, h2 = J_half(k)
    w = Iv(ONE - z.lo, ONE - z.lo)
    r0, r1, r2 = _series(w, k)
    return (h0 * 2 - r0, h1 * 2 - r1, h2 * 2 - r2)


def Jf_box(z, k):
    """Enclosure of (Jf, Jf_k, Jf_kk) over all (z', k') in z x k (intervals),
    with 0 < z < 1, 0 < k < 1.  All three are nondecreasing in z and in k:
    integrands [t(1-t)]^-k * L^j with L = -log(t(1-t)) >= log 4 > 0 are
    positive and nondecreasing in k (d/dk multiplies by L > 0)."""
    lo = Jf_point(Iv(z.lo, z.lo), Iv(k.lo, k.lo))
    if z.lo == z.hi and k.lo == k.hi:
        return lo
    hi = Jf_point(Iv(z.hi, z.hi), Iv(k.hi, k.hi))
    return tuple(Iv(a.lo, b.hi) for a, b in zip(lo, hi))
