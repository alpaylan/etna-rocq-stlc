import sys; sys.path.insert(0,'.')
from sim import *
V=BB
def I(t): return ('L', t, ('V',0))
K=('L',V,('L',B,('A',('V',1),('V',0))))
M=('A',('A',I(F(V,V)),K),('V',0))
inner=('L',V,('A',('V',0),('V',1)))
BODY=('L',B,('A',('A',I(F(V,B)),inner),('V',1)))
x=('L',V,('A',('A',I(F(V,F(B,B))),('L',V,BODY)),M))
print(show(x), showt(typ((),x)))
for i in range(1,11):
    sb,mb=mk('rocq',MUT[i]); t=typ((),x); o=sb(x)
    single = o is None or typ((),o)==t; mm=mb(40,x); multi= mm is None or typ((),mm)==t
    print(i, MUT[i], 'b=',PRED[i](x),'single',single,'multi',multi,'fuel', mm is None)
