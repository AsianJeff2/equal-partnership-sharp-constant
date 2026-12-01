"""Standalone lower-bound and diagonal-minimizer checker. Python standard library only.
All proof predicates use exact integer arithmetic with outward dyadic rounding.
No optimizer, other module, or generated success flag is trusted.
"""
from functools import lru_cache
from fractions import Fraction
S=1<<110
class I:
 __slots__=('l','h')
 def __init__(self,l=0,h=None,raw=False):
  if raw:self.l,self.h=l,h;return
  if isinstance(l,I):self.l,self.h=l.l,l.h;return
  l=Fraction(l);h=l if h is None else Fraction(h)
  self.l=(l*S).__floor__();self.h=(h*S).__ceil__()
 @staticmethod
 def raw(l,h):return I(l,h,True)
 def __add__(a,b):
  b=I(b);return I.raw(a.l+b.l,a.h+b.h)
 __radd__=__add__
 def __neg__(a):return I.raw(-a.h,-a.l)
 def __sub__(a,b):return a+-I(b)
 def __rsub__(a,b):return I(b)+-a
 def __mul__(a,b):
  b=I(b);p=[a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h];return I.raw(min(p)//S,-(-max(p)//S))
 __rmul__=__mul__
 def inv(a):
  assert not a.l<=0<=a.h,a.endpoints()
  return I.raw(S*S//a.h,-(-S*S//a.l))
 def __truediv__(a,b):return a*I(b).inv()
 def __rtruediv__(a,b):return I(b)*a.inv()
 def __pow__(a,n):
  assert isinstance(n,int) and n>=0
  r=I(1)
  while n:
   if n&1:r=r*a
   n//=2
   if n:a=a*a
  return r
 def magnitude(a):return max(abs(a.l),abs(a.h))
 def __repr__(a):return str(a.endpoints())
 def endpoints(a):return str(Fraction(a.l,S)),str(Fraction(a.h,S))

@lru_cache(maxsize=32768)
def log_fraction(x):
 x=Fraction(x);assert x>0
 e=0
 while x<1:x*=2;e-=1
 while x>2:x/=2;e+=1
 z=I((x-1)/(x+1));term=z;ans=I(0);zz=z*z
 for j in range(80):ans=ans+2*term/(2*j+1);term=term*zz
 # tail <= 2 z^161/(161(1-z^2)); interval accounts for all rounding.
 err=(2*term/(161*(1-zz))).h
 out=I.raw(ans.l,ans.h+err)
 return out+e*LOG2 if e else out
# Initialize log 2 without recursive range reduction.
LOG2=log_fraction(Fraction(2))
def ilog(a):
 a=I(a);assert a.l>0
 return I.raw(log_fraction(Fraction(a.l,S)).l,log_fraction(Fraction(a.h,S)).h)
def exp_point(t):
 t=I(t);assert t.l==t.h
 # Taylor at |t/1024|<=1/8; positive error bound for absolute remainder.
 assert t.magnitude()<=128*S
 z=t/1024;term=I(1);ans=I(1)
 for n in range(1,31):term=term*z/n;ans=ans+term
 # abs remainder <= 2*(1/8)^31/31! < 2^-140.
 ans=ans+I(-Fraction(1,1<<140),Fraction(1,1<<140))
 for _ in range(10):ans=ans*ans
 return ans
def iexp(a):
 a=I(a)
 return I.raw(exp_point(I.raw(a.l,a.l)).l,exp_point(I.raw(a.h,a.h)).h)

from pathlib import Path
import json,hashlib,time,sys
F=Fraction
OUT=Path(__file__).resolve().parent
C=F(968579669716,10**12);CU=F(968579669717,10**12)
Z=[F('0.8452420635'),F('0.8452420635'),F('0.0775548138')]
LOCAL=[(F('0.845'),F('0.8455')),(F('0.845'),F('0.8455')),(F('0.0773'),F('0.0778'))]

def power(a,k):
 a,k=I(a),I(k);return _power(a.l,a.h,k.l,k.h)
@lru_cache(maxsize=32768)
def _power(al,ah,kl,kh):return iexp(ilog(I.raw(al,ah))*I.raw(kl,kh))
def beta_parts(z,k):return _beta_parts(z.l,z.h,k.l,k.h)
@lru_cache(maxsize=8192)
def _beta_parts(zl,zh,kl,kh):
 z,k=I.raw(zl,zh),I.raw(kl,kh)
 assert z.l>=S//(1<<33) and z.h<=S//2
 assert k.l>=S//32 and k.h<=S//2
 logz=ilog(z);coef=I(1);zn=I(1);hs=I(0);ss=I(0)
 v=I(0);d=I(0);dd=I(0)
 for n in range(128):
  den=n+1-k;term=coef*zn/den;ell=hs+1/den-logz
  v=v+term;d=d+term*ell;dd=dd+term*(ell*ell-ss+1/(den*den))
  inv=1/(k+n);hs=hs+inv;ss=ss+inv*inv
  coef=coef*(k+n)/(n+1);zn=zn*z
 factor=power(z,1-k);err=I(0,F(1,1<<85))
 return factor*v+err,factor*d+err,factor*dd+err

def integral_parts_point(x,y,k):
 # Endpoints are exact dyadic fractions. Return the three incomplete integrals.
 if x+y>=1:return [I(0),I(0),I(0)]
 if x<=F(1,2) and y<=F(1,2):
  h=beta_parts(I(F(1,2)),I(k));u=beta_parts(I(x),I(k));v=beta_parts(I(y),I(k))
  return [2*h[i]-u[i]-v[i] for i in range(3)]
 if x>F(1,2):u=beta_parts(I(1-x),I(k));v=beta_parts(I(y),I(k))
 else:u=beta_parts(I(1-y),I(k));v=beta_parts(I(x),I(k))
 return [u[i]-v[i] for i in range(3)]

def generic_integral(x,y,k):
 lo=integral_parts_point(F(x.h,S),F(y.h,S),F(k.l,S))
 hi=integral_parts_point(F(x.l,S),F(y.l,S),F(k.h,S))
 return [I.raw(max(0,lo[i].l),max(0,hi[i].h)) for i in range(3)]

def d_upper_point(a,b,k):
 # E increases in A,B,k when A,B>=1/2; this evaluates (1-k)E at one point.
 x=power(a,1/k);y=power(b,1/k)
 if x.l+y.l>=S:return a+b-k*(x+y)-1+k
 if x.h+y.h>S:
  length=I.raw(0,max(0,S-x.l-y.l))
  return a+b-k*(x+y)-1+k+2*(1-k)*length*(1-a)*(1-b)
 H,_,_=generic_integral(x,y,k)
 return 1-k+k*(x+y)+a+b-2*a*power(1-y,1-k)-2*b*power(1-x,1-k)+2*(1-k)*a*b*H

def evaluate(box,c):
 a,b,k=[I(lo,hi) for lo,hi in box]
 alo,ahi=box[0];blo,bhi=box[1]
 psi=I(1-alo-blo+2*alo*blo,1-ahi-bhi+2*ahi*bhi)
 if (psi-c*(1-k)).l>=0:return I(0),None,None,'unit'
 x=power(a,1/k);y=power(b,1/k)
 if x.l+y.l>=S:
  # Ordered supports: psi-D=2(1-A)(1-B)+k(x+y-1)>=0.
  return I(0),None,None,'ordered'
 if x.h+y.h>S:
  # A box straddling the ordered-support surface. Monotonicity of E gives
  # a convergent corner bound, unlike a fixed coarse bound on reverse gains.
  top=[I(v,v) for _,v in box]
  eu=d_upper_point(*top)/(1-top[2])
  return psi-c*(1-k)*eu,None,None,'corner'
 if x.h<=S//2 and y.h<=S//2:
  h0,dk0,ddk0=beta_parts(I(F(1,2)),k)
  hx,dkx,ddkx=beta_parts(x,k);hy,dky,ddky=beta_parts(y,k)
  H=2*h0-hx-hy;Hk=2*dk0-dkx-dky;Hkk=2*ddk0-ddkx-ddky
 else:H,Hk,Hkk=generic_integral(x,y,k)
 D=1-k+k*(x+y)+a+b-2*a*power(1-y,1-k)-2*b*power(1-x,1-k)+2*(1-k)*a*b*H
 value=psi-c*D
 lx,ly=ilog(x),ilog(y);l1x,l1y=ilog(1-x),ilog(1-y)
 xk=-x*ilog(a)/(k*k);yk=-y*ilog(b)/(k*k)
 rx=1-2*(1-k)*b/power(1-x,k);ry=1-2*(1-k)*a/power(1-y,k)
 da=1+x/a-2*power(1-y,1-k)+2*(1-k)*b*H
 db=1+y/b-2*power(1-x,1-k)+2*(1-k)*a*H
 dk=-1+x+y+k*(xk+yk)+2*a*power(1-y,1-k)*l1y+2*b*power(1-x,1-k)*l1x+2*a*b*(-H+(1-k)*Hk)
 dak=xk/a*rx+2*power(1-y,1-k)*l1y+2*b*(-H+(1-k)*Hk)
 dbk=yk/b*ry+2*power(1-x,1-k)*l1x+2*a*(-H+(1-k)*Hk)
 dkk=(x*lx*lx*rx+y*ly*ly*ry)/k-2*(a*power(1-y,1-k)*l1y*l1y+b*power(1-x,1-k)*l1x*l1x)-4*a*b*Hk+2*(1-k)*a*b*Hkk
 grad=[2*b-1-c*da,2*a-1-c*db,-c*dk]
 hess=[[I(0) for _ in range(3)] for _ in range(3)]
 hess[0][0]=c*(1-k)*x/(k*a*a)*(2*b/power(1-x,k)-1)
 hess[1][1]=c*(1-k)*y/(k*b*b)*(2*a/power(1-y,k)-1)
 hess[0][1]=hess[1][0]=2-2*c*(1-k)*H
 hess[0][2]=hess[2][0]=-c*dak;hess[1][2]=hess[2][1]=-c*dbk;hess[2][2]=-c*dkk
 return value,grad,hess,'smooth'

def lower(box,c):
 val,grad,hess,kind=evaluate(box,c)
 if val.l>=0 or kind!='smooth':return val.l
 mid=[(l+h)/2 for l,h in box];p,pg,_,_=evaluate([(m,m) for m in mid],c)
 widths=[I(-(h-l)/2,(h-l)/2) for l,h in box]
 first=p
 for i in range(3):first=first+grad[i]*widths[i]
 second=p
 for i in range(3):second=second+pg[i]*widths[i]
 terms=I(0)
 for i in range(3):
  terms=terms+hess[i][i]*I(0,((box[i][1]-box[i][0])/2)**2)/2
  for j in range(i):terms=terms+hess[i][j]*widths[i]*widths[j]
 return max(val.l,first.l,(second+terms).l)

def inside(b,L):return all(l<=a<=v<=h for (a,v),(l,h) in zip(b,L))
def positive_definite(h):
 a=[[h[i][j]-(F(1,4) if i==j else 0) for j in range(3)] for i in range(3)]
 d2=a[0][0]*a[1][1]-a[0][1]*a[1][0]
 d3=a[0][0]*(a[1][1]*a[2][2]-a[1][2]*a[2][1])-a[0][1]*(a[1][0]*a[2][2]-a[1][2]*a[2][0])+a[0][2]*(a[1][0]*a[2][1]-a[1][1]*a[2][0])
 assert min(a[0][0].l,d2.l,d3.l)>0
 return [a[0][0].endpoints(),d2.endpoints(),d3.endpoints()]

def check_local():
 assert inside([(z,z) for z in Z],LOCAL)
 certificates=[]
 for c in [C,CU]:
  _,_,h,kind=evaluate(LOCAL,c);assert kind=='smooth';certificates.append(positive_definite(h))
 aa=I(*LOCAL[0]);kk=I(*LOCAL[2]);xx=power(aa,1/kk)
 alpha=(aa*aa+(1-2*xx)/2)/(2*aa*(aa-xx))
 assert xx.h<I(F(3,25)).l and alpha.h<S and (1/(2*aa)).h<alpha.l
 p,pg,_,_=evaluate([(z,z) for z in Z],C)
 lb=F(p.l*S-2*sum(g.magnitude()**2 for g in pg),S*S);assert lb>F(7,10**13)
 return dict(residual_lower=str(lb),hessian_lower='1/4',diagonal_edge_admissible=True,principal_minors_at_constant_endpoints=certificates)

def verify(filename='cover.json'):
 from math import factorial
 # Series tail: sum_{n>=128} 6(n+67)^2 2^-n = 6*76836*2^-128 < 2^-109 (paper, Appendix D.4).
 assert F(6*(2*195**2+4*195+6),1<<128)<F(1,1<<109)<F(1,1<<85)
 assert F(2,8**31*factorial(31))<F(1,1<<140)
 assert LOG2.h<S
 assert 0<C<CU<F(31,32)<1
 root=[(F(1,2),F(1)),(F(1,2),F(1)),(F(1,32),F(1,2))]
 o=json.loads((OUT/filename).read_text());assert F(o['constant'])==CU
 assert o['root']==[[str(a),str(b)] for a,b in root]
 local=check_local();tree={};t=time.time();last=t;counts={}
 for index,(path,reason) in enumerate(o['leaves']):
  node=tree;b=root.copy();assert len(path)%2==0
  for s in range(0,len(path),2):
   assert 'leaf' not in node
   d,e=int(path[s]),int(path[s+1]);assert d in range(3) and e in (0,1)
   if 'axis' in node:assert node['axis']==d
   node['axis']=d;node=node.setdefault(e,{})
   mid=sum(b[d])/2;b[d]=(b[d][0],mid) if e==0 else (mid,b[d][1])
  assert not node;node['leaf']=True
  if reason=='local':assert inside(b,LOCAL)
  else:assert lower(b,CU)>=0,(path,b)
  counts[reason]=counts.get(reason,0)+1
  if time.time()-last>45:print('checked',index+1,'/',len(o['leaves']),'seconds',int(time.time()-t),flush=True);last=time.time()
 def complete(n):
  if 'leaf' in n:assert len(n)==1
  else:assert set(n)=={'axis',0,1};complete(n[0]);complete(n[1])
 complete(tree)
 report=dict(PASS=True,lower=str(C),upper=str(CU),leaves=len(o['leaves']),counts=counts,local=local,sha256=hashlib.sha256((OUT/filename).read_bytes()).hexdigest(),checker_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),seconds=time.time()-t)
 (OUT/'verification_lower.json').write_text(json.dumps(report,indent=2));print(json.dumps(report,indent=2),flush=True)
 return report
if __name__=='__main__':verify(sys.argv[1] if len(sys.argv)>1 else 'cover.json')
