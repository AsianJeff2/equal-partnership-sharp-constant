"""Self-tests of the second program against independent floating-point quadrature
(diagnostic only; not part of the proof)."""
import sys, time, random, math
from fractions import Fraction as Fr
sys.path.insert(0, '.')
from ivl import Iv, ONE, iexp, ilog, LN2
from jbeta import Jf_point, Jf_box
from model import D_point, jets
from scipy.integrate import quad

def f(iv): return iv.mid_float()
# exp/log
for u in [Fr(-22), Fr(-1,3), Fr(0), Fr(5,7), Fr(10)]:
    e = iexp(Iv.frac(u)); assert e.lo/ONE <= math.exp(u)*(1+1e-14) and e.hi/ONE >= math.exp(u)*(1-1e-14), u
for m in [Fr(1,2**40), Fr(1,3), Fr(1), Fr(7,5), Fr(1000)]:
    l = ilog(Iv.frac(m)); assert abs(f(l)-math.log(m)) < 1e-14*(1+abs(math.log(m))), m
print("ln2 width", LN2.width())
# Jf vs quad
for z, k in [(Fr(1,10), Fr(1,13)), (Fr(1,2), Fr(1,3)), (Fr(9,10), Fr(1,20)), (Fr(1,2**30), Fr(1,32))]:
    t=time.time(); J, Jk, Jkk = Jf_box(Iv.frac(z), Iv.frac(k)); dt=time.time()-t
    zf, kf = float(z), float(k)
    q0 = quad(lambda t:(t*(1-t))**-kf, 0, zf, epsabs=1e-15, epsrel=1e-14, limit=400)[0]
    q1 = quad(lambda t:-math.log(t*(1-t))*(t*(1-t))**-kf, 0, zf, epsabs=1e-15, epsrel=1e-14, limit=400)[0]
    q2 = quad(lambda t:math.log(t*(1-t))**2*(t*(1-t))**-kf, 0, zf, epsabs=1e-15, epsrel=1e-14, limit=400)[0]
    print("Jf", float(z), float(k), f(J)-q0, f(Jk)-q1, f(Jkk)-q2, "widths", J.width()/ONE, Jkk.width()/ONE, "t=%.3f"%dt)
def Efloat(A,B,k):
    g=lambda t: 1-min(1,A*t**-k)-min(1,B*(1-t)**-k)+2*min(1,A*t**-k)*min(1,B*(1-t)**-k)
    x=A**(1/k); y=B**(1/k); pts=[p for p in (x,1-y) if 0<p<1]
    return quad(g,0,1,points=pts,epsabs=1e-14,epsrel=1e-14,limit=500)[0]
random.seed(1)
pts=[(Fr(1,2),Fr(1,2),Fr(1,32)),(Fr(1),Fr(1,2),Fr(1,2)),(Fr(1),Fr(1),Fr(1,4)),(Fr(845,1000),Fr(845,1000),Fr(775,10000))]
for _ in range(12):
    pts.append((Fr(random.randint(500,1000),1000),Fr(random.randint(500,1000),1000),Fr(random.randint(32,500),1000)))
worst=0
for A,B,k in pts:
    t=time.time(); Dv = D_point(Iv.frac(A),Iv.frac(B),Iv.frac(k)); dt=time.time()-t
    ef=(1-float(k))*Efloat(float(A),float(B),float(k))
    worst=max(worst,abs(f(Dv)-ef))
    print("D", float(A),float(B),float(k), "diff %.2e width %.2e t=%.3f"%(f(Dv)-ef, Dv.width()/ONE, dt))
print("worst D diff", worst)
# jets vs finite differences of D_point (point jets)
c=Iv.frac(Fr(968579669716,10**12))
for A,B,k in [(Fr(845,1000),Fr(840,1000),Fr(775,10000)),(Fr(7,10),Fr(9,10),Fr(2,10)),(Fr(9,10),Fr(95,100),Fr(45,100))]:
    t=time.time(); J=jets(Iv.frac(A),Iv.frac(B),Iv.frac(k),c); dt=time.time()-t
    xs=f(J['x'].v)+f(J['y'].v)
    key='cont' if xs<1 else 'ord'
    F=lambda a,b,kk: f(Iv.frac(1-a-b+2*a*b) - c*D_point(Iv.frac(a),Iv.frac(b),Iv.frac(kk)))
    h=Fr(1,10**5); z=[A,B,k]
    def Fz(z): return F(*z)
    for i in range(3):
        zp=list(z); zm=list(z); zp[i]+=h; zm[i]-=h
        gfd=(Fz(zp)-Fz(zm))/(2*float(h))
        print(key,"grad",i,f(J[key].g[i]),gfd)
    from jet import IDX
    for tix,(i,j) in enumerate(IDX):
        def sh(di,dj):
            zz=list(z); zz[i]+=di; zz[j]+=dj; return Fz(zz)
        hh=Fr(1,10**4)
        fd=(sh(hh,hh)-sh(hh,-hh)-sh(-hh,hh)+sh(-hh,-hh))/(4*float(hh)**2)
        print(key,"hess",i,j,"%.8f %.8f"%(f(J[key].h[tix]),fd))
    print("jet time %.3f"%dt)
