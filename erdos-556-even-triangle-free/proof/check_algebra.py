# SPDX-FileCopyrightText: 2026 Christian Hissibini
# SPDX-License-Identifier: MIT
from fractions import Fraction as Q
import sys,json
if sys.flags.optimize:raise SystemExit("Assertions must be enabled")
class P:
    def __init__(self,x=0):self.a=x if isinstance(x,dict) else {(0,0):Q(x)}
    def __add__(self,x):
        x=x if isinstance(x,P) else P(x);z=self.a.copy()
        for k,v in x.a.items():z[k]=z.get(k,0)+v
        return P({k:v for k,v in z.items() if v})
    __radd__=__add__
    def __neg__(self):return P({k:-v for k,v in self.a.items()})
    def __sub__(self,x):return self+-P(x) if not isinstance(x,P) else self+-x
    def __rsub__(self,x):return P(x)+-self
    def __mul__(self,x):
        x=x if isinstance(x,P) else P(x);z={}
        for (a,b),v in self.a.items():
            for (e,f),w in x.a.items():z[a+e,b+f]=z.get((a+e,b+f),0)+v*w
        return P({k:v for k,v in z.items() if v})
    __rmul__=__mul__
    def __pow__(self,n):
        z=P(1)
        for _ in range(n):z=z*self
        return z
    def __truediv__(self,x):return self*Q(1,x)
    def zero(self):return all(v==0 for v in self.a.values())
    def value(self,c,d):return sum(v*c**a*d**b for (a,b),v in self.a.items())

c=P({(1,0):Q(1)});d=P({(0,1):Q(1)})
r=4*c/3;T=(r+Q(1,2))**2/2
lam=c*c+c/3;J=3*c*(c+Q(1,2))**2/2
base=(r-c)*d*(d-1)/2
low=base-c*d*(2*c+1-d)/2
assert (low-lam*d+J-2*c*(d-3*(c+Q(1,2))/2)**2/3).zero()
assert (base-lam*d+J-c*(d-3*(c+Q(1,2)))**2/6).zero()
terminal=36*((c*c+2*lam-2*T)*(8*c+12)-6*J)
assert (terminal-(28*c**3+12*c*c-441*c-108)).zero()
shifted=28*(c+4)**3+12*(c+4)**2-441*(c+4)-108
assert (shifted-(112+999*c+348*c*c+28*c**3)).zero()
rows=[]
for a,expected in [(1,[254160,364320,406980,17640]),(2,[601264,986736,1229252,94192]),(3,[1259496,2233224,3006990,295704])]:
    L=4*a+2;N=8*a+13;h=N-L;B=(a+2)*(a+3);A=B+2*a*a-4
    def M(n):return 6*a*n-16*a*a+22*a+78
    def f(n):return 16*M(n)**2+6*A*n*M(n)-9*B*n*n*(n-1)
    def fp(n):return 32*M(n)*6*a+6*A*(M(n)+n*6*a)-9*B*(3*n*n-2*n)
    actual=[Q(f(L)),Q(f(L))+Q(h*fp(L),3),Q(f(N))-Q(h*fp(N),3),Q(f(N))]
    assert actual==expected and min(actual)>0
    assert Q(N*(N-1),6)-(12*a*a+26*a)==Q(78+22*a-4*a*a,3)>0
    assert M(L)>0 and B//2+a*a-2>0
    rows.append({'c':a,'interval':[L,N],'bernstein_coefficients':[int(v) for v in actual]})


print(json.dumps({"status":"PASS","scope":"POLYNOMIAL_IDENTITIES_AND_BERNSTEIN_TABLE","rows":rows},sort_keys=True))
