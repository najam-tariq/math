"""Exact arithmetic for the finite Lie-type checks; Python 3 standard library."""
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, isqrt
from collections import Counter
from pathlib import Path
import json
TABLES=json.loads(Path(__file__).with_name("tables.json").read_text())
if not __debug__: raise RuntimeError("run without -O")

def ceil_log(x): return (x-1).bit_length()
def divisors_fs(fs):
    ds=[1]
    for p,e in fs.items(): ds=[d*p**i for d in ds for i in range(e+1)]
    return ds
@lru_cache(None)
def factor(x):
    d=2; fs=Counter()
    while d*d<=x:
        while x%d==0: fs[d]+=1; x//=d
        d=3 if d==2 else d+2
    if x>1: fs[x]+=1
    return fs
def divisors(x): return divisors_fs(factor(x))
@lru_cache(None)
def M(t):
    ds=sorted(divisors(t))
    return max(F(sum(ds[:i+1]),u) for i,u in enumerate(ds))
def primepowers():
    return [(q,*next(iter(factor(q).items()))) for q in range(2,4096) if len(factor(q))==1]
C={'L':[5,9,14,12,23,14,20,21,29,21,31],'U':[0,8,13,10,20,11,17,16,25,16,26],
   'S':[31]*11,'B':[31]*11,'+':[31]*11,'-':[31]*11}
def data(T,n,q,p,f):
    if T=='L':
        return (q if n==2 else q**(n-1)), (1 if n==2 else 2)*gcd(n,q-1)*f
    if T=='U':
        return ((q+1)*(q**3+1) if n==4 else (50 if n==3 and q==5 else q**(2*n-2)//(q+1))), 2*gcd(n,q+1)*f
    if T=='S': return (2**(n-2) if q==2 else q**(n-1)), (2 if n==4 and p==2 else gcd(2,q-1))*f
    if T=='B': return q**(n-2),2*f
    return q**(n-2),(6 if T=='+' and n==8 else 2)*gcd(4,q**(n//2)-(1 if T=='+' else -1))*f

# 3 ln ln(|S|) <= 3 times the least b with (8/3)^b >= n^2 ceil(log_2 q).
# e > 8/3, ln q < ceil(log_2 q).
def B(n,q):
    v=n*n*ceil_log(q); b=0
    while 8**b<3**b*v:b+=1
    return 3*b

def small():
    for T,N in [('L',range(2,13)),('U',range(3,13)),('S',range(4,13,2)),('B',range(7,13,2)),('+',range(8,13,2)),('-',range(8,13,2))]:
        for n in N:
            for q,p,f in primepowers():
                if (T=='B' and p==2) or (T,n,q) in [('L',2,2),('L',2,3),('U',3,2),('S',4,2)]:continue
                if (T,n,q) in [('L',2,4),('L',2,5),('L',2,9),('L',4,2),('S',4,3)]:continue # identified elsewhere
                m,t=data(T,n,q,p,f)
                if t==1:continue
                ell=C[T][n-2]+len(factor(f))
                if ell*B(n,q)*M(t)<m:continue
                yield T,n,q,p,f,m,t

def order_factors(T,n,q,p,f):
    z=n//2
    if T in ('L','U'):
        sign=1 if T=='L' else -1
        a=f*n*(n-1)//2;parts=[q**i-sign**i for i in range(2,n+1)];den=gcd(n,q-sign)
    elif T in ('S','B'):
        a=f*z*z;parts=[q**(2*i)-1 for i in range(1,z+1)];den=gcd(2,q-1)
    else:
        s=1 if T=='+' else -1
        a=f*z*(z-1);parts=[q**z-s]+[q**(2*i)-1 for i in range(1,z)];den=gcd(4,q**z-s)
    fs=Counter({p:a})
    for k in parts:fs.update(factor(k))
    fs.subtract(factor(den))
    assert min(fs.values())>=0
    return +fs
def test_small():
    pending=[]; stats=Counter()
    for T,n,q,p,f,m,t in small():
        fs=order_factors(T,n,q,p,f);ds=sorted(divisors_fs(fs));g=ds[-1];mu=M(t)
        if mu*sum(d for d in ds if d*m<=g)<g: stats['divisor']+=1;continue
        key=f"{T}{n}({q})"
        assert TABLES[key][0]==g
        v=table_bound(key,t)
        assert v<1, (key,v)
        pending.append((key,str(v)))
    print('Classical: divisor-tail passes:',stats['divisor'],'; maximal-order cases:',pending)

def table_bound(key,t):
    g,maxes=TABLES[key]
    assert maxes and all(g % a==0 and 0<a<g for a in maxes)
    return M(t)*F(sum(set().union(*(divisors(a) for a in maxes))),g)

def mid():
    hi=[]
    for n in range(13,32):
        # q=2 or uniform bound for q>=3; factor off the explicit q powers.
        for U in (False,True):
            delta=1+int(U)
            e=n*n-n-2 if U else n*(n-2)//2-2
            # |S|>=q^e. At n=13,q=2 the only nonunitary type is linear.
            for q in (2,3):
                E=n*n-n if q==2 and n==13 and not U else e
                m=n-1 if q==2 and n==13 else n-2
                k=F(3*n,2)+14*(isqrt(n)+1)+12+q
                ell=2*n**6+n*q
                a=k/F(q**m)+F(ell,q**(E-3*delta*n))
                if q==2:result=a*2*B(n,2)
                else:result=a*12*(isqrt(2*n)+1)*ceil_log(n)*q
                hi.append((result,n,U,q))
    assert max(hi)[0]<1
    print('middle:',max(hi),float(max(hi)[0]))

def exceptional():
    rows=[('Sz',4,6,1,2),('Ree',5,8,1,3),('G2',11,14,2,5),('3D4',12,29,3,9),
          ('2F4',9,28,1,10),('F4',19,52,2,15),('E6',27,78,6,16),('2E6',25,82,6,10),
          ('E7',50,133,2,20),('E8',166,248,1,30)]
    worst=(F(0),'',0)
    for T,c,r,h,a in rows:
        for q,p,f in primepowers():
            if T in ('Sz','2F4','Ree') and (p!=(3 if T=='Ree' else 2) or f<3 or f%2==0):continue
            if T=='G2' and q==2:continue
            m=q**a
            if T=='G2' and q in (3,4): m={3:351,4:416}[q]
            b=0
            while 8**b<3**b*r*ceil_log(q): b+=1
            v=F((c+ceil_log(ceil_log(q)))*3*b,m)*M(h*f)
            if T=='Sz' and q==8:
                g=q*q*(q*q+1)*(q-1)
                v=F(sum(d for d in divisors(g) if d*(q*q+1)<=g),g)*M(f)
            assert v<1,(T,q,v)
            worst=max(worst,(v,T,q))
    print('Exceptional: maximum finite bound',worst)
def alternating_six():
    # Enumerate all subgroups up to conjugacy by adjoining one generator.
    from itertools import permutations
    P=[p for p in permutations(range(6)) if sum(a>b for i,a in enumerate(p) for b in p[i+1:])%2==0]
    I={p:i for i,p in enumerate(P)}; mult=[[I[tuple(p[j] for j in q)] for q in P] for p in P]
    inv=[r.index(0) for r in mult]; Z=frozenset([0]); seen={Z}; todo=[(Z,())];orders=set()
    while todo:
        H,gens=todo.pop();orders.add(len(H))
        # Same right coset H*x generates the same extension with H.
        remaining=set(range(360))-H
        while remaining:
            x=next(iter(remaining));remaining.difference_update(mult[h][x] for h in H)
            gs=gens+(x,); K={0}; stack=[0]
            while stack:
                y=mult[stack.pop()]
                for g in gs:
                    v=y[g]
                    if v not in K:K.add(v);stack.append(v)
            K=frozenset(K)
            if K in seen:continue
            todo.append((K,gs))
            for r in range(360):seen.add(frozenset(mult[mult[r][k]][inv[r]] for k in K))
    assert len(seen)==501
    orders.remove(360)
    v=M(4)*F(sum(orders),360)
    assert v==F(77,80) and v<1;print('A6:',sorted(orders),v)
def sporadics():
    names="M12 M22 J2 HS J3 McL He Suz ON Fi22 HN F3+ 2F4(2)'".split()
    vs=[(table_bound(k,2),k) for k in names]
    assert max(vs)[0]<1;print('sporadic/Tits maximal-order bounds:',len(vs),'maximum',max(vs))
if __name__=='__main__':
    alternating_six();sporadics();test_small();exceptional();mid()
