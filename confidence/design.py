"""Finite design. No data access. Rational upper and lower enclosures by squaring."""
from fractions import Fraction as Q
import json
K=2**22
M=8
U=24576
TOTAL=M*K
B=2**256
def enclose(x,n):
    if not (0<=x and type(n) is int and n>=0):raise ValueError
    a=int(x*B)
    b=a+int(Q(a,B)!=x)
    l=r=B
    while n:
        if n%2:l,r=l*a//B,(r*b+B-1)//B
        a,b=a*a//B,(b*b+B-1)//B
        n//=2
    return Q(l,B),Q(r,B)
def ratio(s):
    m=2*s*(s+1)
    return [p*(K+1)*Q(s+1,s)**4 for p in enclose(Q(m-1,m),K)]
def build():
    s=1
    while ratio(s+1)[1]<=1:s+=1
    if not ratio(s)[1]<1<ratio(s+1)[0]:raise ValueError('length')
    delta=Q(U,TOTAL)
    a=1-delta
    t=a*a
    c=(1+t)/(2*a)
    if (1+t)**2!=4*t*c*c:raise ValueError('smoothness')
    l,h=enclose(c,2*TOTAL)
    l1,h1=enclose(t,U)
    if not 2*h*h1<Q(1,30_000_000):raise ValueError('tail')
    return dict(positive_integer_tolerance=s,length=K,samples=M,total_deviation=U,total_length=TOTAL,
                t=str(t),c=str(c),error=str(delta),bias=str(Q(1,s)),
                failure_ceiling='1/30000000',failure_enclosure=[str(2*l*l1),str(2*h*h1)],
                size_ratio_ceiling=str(ratio(s)[1]),next_size_ratio_floor=str(ratio(s+1)[0]),
                interval_width=str(2*delta+Q(1,s)))
if __name__=='__main__':
    p=build()
    print({k:p[k] for k in p if 'ratio' not in k and 'enclosure' not in k})
    print(float(Q(p['failure_enclosure'][1])),float(Q(p['interval_width'])))
