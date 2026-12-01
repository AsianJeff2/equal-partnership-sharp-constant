"""Standalone rational upper-obstruction checker (paper: Proposition 4.11, Appendix C.3; statement (C4) of Lemma 4.24).
Only standard-library integer/Fraction arithmetic enters proof predicates.
"""
from fractions import Fraction as F
from pathlib import Path
import json,time
OUT=Path(__file__).resolve().parent

# Simple outward rational interval arithmetic.
def add(x,y):return x[0]+y[0],x[1]+y[1]
def neg(x):return -x[1],-x[0]
def sub(x,y):return add(x,neg(y))
def mul(x,y):
    vv=[a*b for a in x for b in y];return min(vv),max(vv)
def div(x,y):
    assert y[0]>0
    return mul(x,(1/y[1],1/y[0]))
def point(x):return F(x),F(x)
def log_interval(x,N=240):
    # x>0; log x = 2 sum z^(2i+1)/(2i+1), z=(x-1)/(x+1).
    if x<1:
        l,h=log_interval(1/x,N);return -h,-l
    z=(x-1)/(x+1);total=F(0);term=z
    for i in range(N):total+=2*term/F(2*i+1);term*=z*z
    return total,total+2*term/(F(2*N+1)*(1-z*z))
def exp_positive(t,N=100):
    assert 0<=t<N+2
    total=term=F(1)
    for i in range(1,N+1):term=term*t/i;total+=term
    return total,total+term*t/F(N+1)/(1-t/F(N+2))
def rounded(x,D=10**45):return F((x[0]*D).__floor__(),D),F((x[1]*D).__ceil__(),D)
def power(x,k):
    L=rounded(log_interval(x));z=mul(L,point(k))
    def ex(t):
        if t<0:
            l,h=exp_positive(-t);return 1/h,1/l
        return exp_positive(t)
    return rounded((ex(z[0])[0],ex(z[1])[1]))

def verify_continuous():
    x=F(114415951,10**9);k=F(387774069,5*10**9);c=1-2*x;one=point(1)
    assert 0<x<F(1,2) and 0<k<1
    A=power(x,k);B=power(1-x,k);C=power(F(4),k)
    N=100;coef=F(1);J=F(0)
    for i in range(N):
        J+=coef*c**(2*i+1)/F(2*i+1);coef*=F(k+i,i+1)
    # For 0<k<1, all binomial coefficients (k)_i/i! <=1.
    JI=(J,J+c**(2*N+1)/(F(2*N+1)*(1-c*c)))
    Ev=div(sub(A,point(k*x)),point(1-k));mu=sub(mul(point(2),Ev),one)
    R=add(sub(point(c+2*x/(1-k)),div(mul(point(2*(1-x)/(1-k)),A),B)),mul(mul(A,A),mul(C,JI)))
    FB=add(mul(point(F(1,2)),mu),R)
    UB=sub(div(add(mul(A,A),point(k*c/2)),point(1-k)),mul(point(F(1,2)),mu))
    rat=div(UB,FB);upper=F(9685796698,10**10)
    assert rat[1]<upper
    alpha=div(add(mul(A,A),point(c/2)),mul(point(2),mul(A,sub(A,point(x)))))
    assert alpha[1]<1 and div(point(F(1,2)),A)[1]<alpha[0]
    # These bounds certify the value at this parameter, not global minimality.
    scale=10**12;lo=F((rat[0]*scale).__floor__(),scale);hi=F((rat[1]*scale).__ceil__(),scale)
    assert lo==F(968579669716,10**12) and hi==F(968579669717,10**12)
    assert rat[1]<hi
    assert F(845,1000)<A[0]<A[1]<F(8455,10000) and F(773,10000)<k<F(778,10000)
    return dict(PASS=True,parameter_ratio_lower=str(lo),parameter_ratio_upper=str(hi),universal_upper=str(hi),series_terms=N,log_terms=240,exp_terms=100)

if __name__=='__main__':
    start=time.time();out=verify_continuous();out['seconds']=time.time()-start
    (OUT/'verification_upper.json').write_text(json.dumps(out,indent=2));print(json.dumps(out,indent=2))
