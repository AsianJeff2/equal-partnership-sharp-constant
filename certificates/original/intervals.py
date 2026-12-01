"""Outward dyadic intervals and second-order jets, integers only."""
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
  assert not a.l<=0<=a.h,(float(a.l/S),float(a.h/S))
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
 def __repr__(a):return '[%.16g,%.16g]'%(a.l/S,a.h/S)
 def endpoints(a):return str(Fraction(a.l,S)),str(Fraction(a.h,S))

def log_point(x):
 # Range reduction into [1,2], then atanh series, |z|<=1/3.
 assert x>0
 e=0
 while x<S:x*=2;e-=1
 while x>2*S:x=(x+1)//2;e+=1 # only used dyadic input; rounding handled below by separate exact path
 # This routine is superseded by log_fraction to avoid rounding range reduction.
 return log_fraction(Fraction(x,S))+e*LOG2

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

class J:
 __slots__=('v','g','h')
 def __init__(self,v,g=None,h=None):
  if isinstance(v,J):self.v,self.g,self.h=v.v,v.g,v.h;return
  self.v=I(v);self.g=[I(0) for _ in range(3)] if g is None else g
  self.h=[[I(0) for _ in range(3)] for _ in range(3)] if h is None else h
 @staticmethod
 def var(v,i):
  j=J(v);j.g[i]=I(1);return j
 def __add__(a,b):
  b=J(b);return J(a.v+b.v,[a.g[i]+b.g[i] for i in range(3)],[[a.h[i][j]+b.h[i][j] for j in range(3)] for i in range(3)])
 __radd__=__add__
 def __neg__(a):return J(-a.v,[-v for v in a.g],[[-v for v in row] for row in a.h])
 def __sub__(a,b):return a+-J(b)
 def __rsub__(a,b):return J(b)+-a
 def __mul__(a,b):
  b=J(b)
  return J(a.v*b.v,[a.g[i]*b.v+a.v*b.g[i] for i in range(3)],[[a.h[i][j]*b.v+a.g[i]*b.g[j]+a.g[j]*b.g[i]+a.v*b.h[i][j] for j in range(3)] for i in range(3)])
 __rmul__=__mul__
 def unary(a,v,d,dd):return J(v,[d*g for g in a.g],[[d*a.h[i][j]+dd*a.g[i]*a.g[j] for j in range(3)] for i in range(3)])
 def inv(a):return a.unary(1/a.v,-1/(a.v*a.v),2/(a.v*a.v*a.v))
 def __truediv__(a,b):return a*J(b).inv()
 def __rtruediv__(a,b):return J(b)*a.inv()
 def log(a):return a.unary(ilog(a.v),1/a.v,-1/(a.v*a.v))
 def exp(a):
  v=iexp(a.v);return a.unary(v,v,v)

def power(a,k):
 if isinstance(a,J) or isinstance(k,J):return (J(a).log()*k).exp()
 return iexp(ilog(a)*k)
