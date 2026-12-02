import sys; sys.path.insert(0,'.')
from sim import *
def I(t): return ('L', t, ('V',0))
def K(z,w): return ('L',z,('L',w,('A',('V',1),('V',0))))
Z1=F(BB,B); K1=K(Z1,BB); K2=K(BB,B)
c1=('L',BB,('B',True))
L=('A',('A',I(F(Z1,F(BB,B))),('L',Z1,('A',('A',I(F(Z1,F(BB,B))),K1),('V',0)))),c1)
M=('A',('A',I(F(BB,BB)),K2),('V',0))
x=('L',BB,('A',L,M))
print(show(x), showt(typ((),x)))
for i in range(1,11):
    sb,mb=mk('rocq',MUT[i]); t=typ((),x); o=sb(x)
    single = o is None or typ((),o)==t; mm=mb(40,x); multi= mm is None or typ((),mm)==t
    print(i, MUT[i], 'b=',PRED[i](x),'single',single,'multi',multi,'fuel', mm is None)
