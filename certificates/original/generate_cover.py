"""Cover discovery; the separate standalone checker replays all leaves."""
from check_lower import *

def generate():
 root=[(F(1,2),F(1)),(F(1,2),F(1)),(F(1,32),F(1,2))]
 stack=[('',root)];leaves=[];count=0;t=time.time();last=t;counts={}
 print('LOCAL PASS',check_local()['residual_lower'],flush=True)
 while stack:
  path,b=stack.pop();count+=1
  if inside(b,LOCAL):reason='local';lb=0
  else:
   lb=lower(b,CU);reason='bound'
  if lb>=0:
   leaves.append([path,reason]);counts[reason]=counts.get(reason,0)+1
  else:
   assert len(path)<160,(path,b)
   d=max(range(3),key=lambda i:b[i][1]-b[i][0]);mid=sum(b[d])/2
   left=b.copy();right=b.copy();left[d]=(b[d][0],mid);right[d]=(mid,b[d][1])
   stack.append((path+str(d)+'1',right));stack.append((path+str(d)+'0',left))
  if time.time()-last>45:
   print('progress',count,'leaves',len(leaves),'pending',len(stack),'depth',len(path)//2,'box',b,'seconds',int(time.time()-t),flush=True);last=time.time()
   (OUT/'progress.json').write_text(json.dumps(dict(count=count,leaves=len(leaves),pending=len(stack),seconds=time.time()-t)))
 result=dict(constant=str(CU),root=[[str(a),str(b)] for a,b in root],leaves=leaves,counts=counts,nodes=count,seconds=time.time()-t)
 (OUT/'cover.json').write_text(json.dumps(result,separators=(',',':')))
 print('DONE',count,len(leaves),counts,time.time()-t,flush=True)
if __name__=='__main__':generate()
