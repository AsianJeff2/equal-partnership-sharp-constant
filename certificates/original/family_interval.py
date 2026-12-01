"""Certified enclosures for psi-c(1-k)E on A,B>=1/2, 1/32<=k<=1/2."""
from intervals import I,J,S,power,ilog,iexp
from fractions import Fraction as F

N=128
ERR=I(0,F(1,1<<85))
def small_beta(z,k,partials=False):
 """J(z,k)=integral_0^z [t(1-t)]^-k dt, z in [2^-32,1/2]."""
 z,k=J(z),J(k);zz,kk=z.v,k.v
 assert zz.l>=S//(1<<33) and zz.h<=S//2
 lz=ilog(zz);c=I(1);zp=I(1);hs=I(0);ss=I(0)
 val=I(0);dk=I(0);dkk=I(0)
 for n in range(N):
  den=n+1-kk;t=c*zp/den;v=hs+1/den-lz
  val=val+t;dk=dk+t*v;dkk=dkk+t*(v*v-ss+1/(den*den))
  inv=1/(kk+n);hs=hs+inv;ss=ss+inv*inv
  c=c*(kk+n)/(n+1);zp=zp*zz
 factor=iexp((1-kk)*lz)
 val=factor*val+ERR;dk=factor*dk+ERR;dkk=factor*dkk+ERR
 dz=iexp(-kk*(lz+ilog(1-zz)))
 dzz=dz*kk*(2*zz-1)/(zz*(1-zz))
 dzk=-(lz+ilog(1-zz))*dz
 g=[dz*z.g[i]+dk*k.g[i] for i in range(3)]
 h=[[dz*z.h[i][j]+dk*k.h[i][j]+dzz*z.g[i]*z.g[j]+dzk*(z.g[i]*k.g[j]+z.g[j]*k.g[i])+dkk*k.g[i]*k.g[j] for j in range(3)] for i in range(3)]
 return (J(val,g,h),dk,dkk) if partials else J(val,g,h)

def residual(box,c,jet=True):
 a,b,k=[J.var(I(lo,hi),i) for i,(lo,hi) in enumerate(box)]
 x=power(a,1/k);y=power(b,1/k)
 psi=1-a-b+2*a*b
 if x.v.l+y.v.l>=S:
  D=a+b-k*(x+y)-1+k
  return psi-c*D,'ordered'
 # Main analytic branch, safe on a full parameter box.
 if x.v.h<=S//2 and y.v.h<=S//2:
  j0,k0,kk0=small_beta(J(F(1,2)),k,True)
  jx,kx,kkx=small_beta(x,k,True);jy,ky,kky=small_beta(y,k,True)
  H=2*j0-jx-jy;Hk=2*k0-kx-ky;Hkk=2*kk0-kkx-kky
  D=1-k+k*(x+y)+a+b-2*a*power(1-y,1-k)-2*b*power(1-x,1-k)+2*(1-k)*a*b*H
  out=psi-c*D
  aa,bb,kk,xx,yy=a.v,b.v,k.v,x.v,y.v
  fa=1+xx/aa-2*power(1-yy,1-kk)+2*(1-kk)*bb*H.v
  fb=1+yy/bb-2*power(1-xx,1-kk)+2*(1-kk)*aa*H.v
  out.g[0]=2*bb-1-c*fa;out.g[1]=2*aa-1-c*fb
  out.h[0][0]=c*(1-kk)*xx/(kk*aa*aa)*(2*bb/power(1-xx,kk)-1)
  out.h[1][1]=c*(1-kk)*yy/(kk*bb*bb)*(2*aa/power(1-yy,kk)-1)
  out.h[0][1]=out.h[1][0]=2-2*c*(1-kk)*H.v
  lx,ly=ilog(xx),ilog(yy);l1x,l1y=ilog(1-xx),ilog(1-yy)
  rx=1-2*(1-kk)*bb/power(1-xx,kk);ry=1-2*(1-kk)*aa/power(1-yy,kk)
  fak=x.g[2]/aa*rx+2*power(1-yy,1-kk)*l1y+2*bb*(-H.v+(1-kk)*Hk)
  fbk=y.g[2]/bb*ry+2*power(1-xx,1-kk)*l1x+2*aa*(-H.v+(1-kk)*Hk)
  Dk=-1+xx+yy+kk*(x.g[2]+y.g[2])+2*aa*power(1-yy,1-kk)*l1y+2*bb*power(1-xx,1-kk)*l1x+2*aa*bb*(-H.v+(1-kk)*Hk)
  Dkk=(xx*lx*lx*rx+yy*ly*ly*ry)/kk-2*(aa*power(1-yy,1-kk)*l1y*l1y+bb*power(1-xx,1-kk)*l1x*l1x)-4*aa*bb*Hk+2*(1-kk)*aa*bb*Hkk
  out.g[2]=-c*Dk;out.h[2][2]=-c*Dkk
  out.h[0][2]=out.h[2][0]=-c*fak;out.h[1][2]=out.h[2][1]=-c*fbk
  return out,'smooth' 
 # Coarse upper bound Rminus <= (1-x-y)^+ (1-A)(1-B), valid everywhere.
 length=I.raw(max(0,S-x.v.h-y.v.h),max(0,S-x.v.l-y.v.l))
 D=a.v+b.v-k.v*(x.v+y.v)-1+k.v+2*(1-k.v)*length*(1-a.v)*(1-b.v)
 return J(psi.v-c*D),'coarse'

def center(box):return [(a+b)/2 for a,b in box]
def taylor_lower(box,c):
 j,kind=residual(box,c)
 if j.v.l>=0:return j.v.l,'natural',j
 if kind=='coarse':return j.v.l,'coarse',j
 mid=center(box);p,_=residual([(v,v) for v in mid],c)
 widths=[I(-(b-a)/2,(b-a)/2) for a,b in box]
 # mean-value gradient form; rigorous even when coordinates are correlated.
 lower=p.v
 for i in range(3):lower=lower+j.g[i]*widths[i]
 best=max(j.v.l,lower.l)
 # second order centered form, retaining the center's small gradient.
 lin=p.v
 for i in range(3):lin=lin+p.g[i]*widths[i]
 hterm=I(0)
 for i in range(3):
  # square has nonnegative range
  sq=I(0,((box[i][1]-box[i][0])/2)**2)
  hterm=hterm+j.h[i][i]*sq/2
  for t in range(i):hterm=hterm+j.h[i][t]*widths[i]*widths[t]
 best=max(best,(lin+hterm).l)
 return best,'taylor',j
