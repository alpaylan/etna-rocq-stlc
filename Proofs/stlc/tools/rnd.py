import random, sys
sys.path.insert(0,'.')
from sim import *
TY=[B,BB,F(BB,B),F(B,BB),F(BB,BB)]
def gen(ctx,t,n,r):
    vs=[i for i,u in enumerate(ctx) if u==t]
    if n<=1 or r.random()<0.12:
        if vs and r.random()<0.7: return ('V',r.choice(vs))
        if t==B: return ('B',r.random()<0.5)
    if t!=B and r.random()<0.45: return ('L',t[1],gen((t[1],)+ctx,t[2],n-1,r))
    a=r.choice(TY)
    if r.random()<0.5: return ('A',('L',a,gen((a,)+ctx,t,int(n*0.6),r)),gen(ctx,a,int(n*0.4),r))
    return ('A',gen(ctx,F(a,t),int(n*0.6),r),gen(ctx,a,int(n*0.4),r))
r=random.Random(int(sys.argv[2])); N=int(sys.argv[1])
fs,_=mk('rocq',None)
cnt={i:0 for i in (4,6,7,8,9,10)}; tot=0; wit={}
for _ in range(N):
    try: e=gen((),r.choice(TY),r.randint(5,30),r)
    except RecursionError: continue
    if typ((),e) is None: continue
    tot+=1
    of=fs(e); af=None if of is None else typ((),of)
    for i in cnt:
        sb,_=mk('rocq',MUT[i])
        if PRED[i](e): continue
        ob=sb(e); ab=None if ob is None else typ((),ob)
        if ab!=af: cnt[i]+=1; wit.setdefault(i,e)
print(tot,cnt)
for i,e in wit.items(): print(i, showR(e))
