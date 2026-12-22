"""Exact checks for the integer length test. Standard library Python 3.10+.

No edit distances are evaluated here. At k >= 1 the ratio of successive
left/right quotients is (k+2)/(k+1) * (m-1)/m. Hence the quotients first
increase (possibly with one tie), then decrease to zero. Floating-point
logs locate a trial integer. Exact integers check both sides of the crossing.
"""
from math import log, log1p

def enough(s, k):
    if type(s) is not int or s < 1 or type(k) is not int or k < 0:
        raise ValueError("positive integer s and nonnegative integer k required")
    m = 2*s*(s+1)
    return (k+1)*(s+1)**4*(m-1)**k <= s**4*m**k

def first(s):
    m = 2*s*(s+1)
    def bracket(k):
        return log1p(k) + 4*log1p(1/s) + k*log1p(-1/m) <= 0
    lo, hi = 0, m
    while not bracket(hi):
        lo, hi = hi, 2*hi
    while hi-lo > 1:
        mid = (lo+hi)//2
        if bracket(mid):
            hi = mid
        else:
            lo = mid
    while not enough(s,hi):
        hi += 1
    while enough(s,hi-1):
        hi -= 1
    if hi < m-1 or not enough(s,hi) or enough(s,hi-1):
        raise ArithmeticError("crossing")
    return hi

if __name__ == "__main__":
    print("s  k  bits_per_pair  previous  accepted")
    for s in (1,2,5,10,20,50,100):
        k = first(s)
        print(s,k,2*k,enough(s,k-1),enough(s,k))
