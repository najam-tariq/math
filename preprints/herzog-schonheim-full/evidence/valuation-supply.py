"""Exact fixed-point lower bound; no enormous alternating group is enumerated."""
from math import isqrt
P=1<<19
T=32*P
scale=10**11
s=bytearray(b'\1')*(P+1)
s[:2]=bytes(2)
for q in range(2,isqrt(P)+1):
    if s[q]:s[q*q::q]=bytes(len(s[q*q::q]))
primes=[q for q in range(3,P+1,2) if s[q]]
lower=scale
bits=0
for q in primes:
    q4=q**4
    lower=lower*(q4+q**3+q*q+q+1)//q4
    bits+=4*q.bit_length()
upper=sum((scale+k-1)//k for k in range(1,T+1,2))
# Five disjoint packets of reciprocal mass strictly between .53 and .53 + 1/T (inclusive upper bound).
assert (lower-upper)*T*100 > 5*scale*(53*T+100)
a=2*bits+5
assert T//2-1>a and T//P>5
print('scaled lower bound:',lower-upper,'/',scale,'; max dyadic exponent',a,'; guaranteed powers of two in a coordinate factor at least',T//2-1)
