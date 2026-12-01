"""Exact interval cross-check: automatic differentiation vs hand formulas.
Diagnostic verification; not a dependency of the standalone lower checker.
"""
from fractions import Fraction as F
from random import Random
from pathlib import Path
import json
import check_lower as C
from intervals import I,J,S,power
from family_interval import small_beta
OUT=Path(__file__).resolve().parent
r=Random(54008);done=0
for _ in range(1000):
 z=[F(r.randint(5000,9999),10000),F(r.randint(5000,9999),10000),F(r.randint(313,4999),10000)]
 box=[(v,v) for v in z];v,g,h,kind=C.evaluate(box,C.C)
 if kind!='smooth':continue
 a,b,k=[J.var(q,i) for i,q in enumerate(z)];x=power(a,1/k);y=power(b,1/k)
 if x.v.h<=S//2 and y.v.h<=S//2:H=2*small_beta(F(1,2),k)-small_beta(x,k)-small_beta(y,k)
 elif x.v.l>S//2:H=small_beta(1-x,k)-small_beta(y,k)
 elif y.v.l>S//2:H=small_beta(1-y,k)-small_beta(x,k)
 else:continue
 D=1-k+k*(x+y)+a+b-2*a*power(1-y,1-k)-2*b*power(1-x,1-k)+2*(1-k)*a*b*H
 j=1-a-b+2*a*b-C.C*D
 pairs=[(j.v,v)]+list(zip(j.g,g))+[(j.h[i][t],h[i][t]) for i in range(3) for t in range(3)]
 for p,q in pairs:assert max(p.l,q.l)<=min(p.h,q.h),(z,p,q)
 done+=1
 if done>=150:break
assert done==150
out=dict(PASS=True,cases=done,seed=54008,comparison='exact interval overlap, automatic differentiation versus explicit derivatives')
(OUT/'verification_derivatives.json').write_text(json.dumps(out,indent=2));print(out)
