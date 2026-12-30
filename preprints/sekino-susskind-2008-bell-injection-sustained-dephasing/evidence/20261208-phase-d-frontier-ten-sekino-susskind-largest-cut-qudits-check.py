"""Exact generalized Bell reference identity and complementary Haar moment fixture."""
from fractions import Fraction as Q
from itertools import product


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def mul(a, b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def cj(a):
    return a[0], -a[1]


def zsum(seq):
    ans = (Q(0), Q(0))
    for z in seq:
        ans = add(ans, z)
    return ans


d = 4
i_powers = ((1,0),(0,1),(-1,0),(0,-1))
vecs = []
for a, b in product(range(d), repeat=2):
    v = {(x,(x+a) % d): tuple(Q(y, 2) for y in i_powers[(x*b) % 4]) for x in range(d)}
    vecs.append(v)
for i, v in enumerate(vecs):
    for j, w in enumerate(vecs):
        assert zsum(mul(cj(v[s]), w[s]) for s in set(v)&set(w)) == (int(i == j), 0)
    for r, r1 in product(range(d), repeat=2):
        # Reference block after projecting the maximally entangled R-A
        # input and I_C/d onto this Bell outcome.
        ch = zsum(mul(cj(v.get((r,c),(0,0))), v.get((r1,c),(0,0))) for c in range(d))
        assert tuple(Q(x,d*d) for x in ch) == (Q(int(r == r1), d**3), 0)
gaps = [abs(Q(2*(i-j),d*d)) for i in range(d*d) for j in range(d*d) if i != j]
assert min(gaps) == Q(2,d*d) and max(gaps) < 2
print("All 16 generalized Bell projectors pass orthonormality, exact Choi reference pinching, and gap checks.")


def reduced(v, w, keep_a):
    return [[sum(v[2*i+c]*w[2*j+c] if keep_a else v[2*c+i]*w[2*c+j]
                 for c in range(2)) for j in range(2)] for i in range(2)]


def trprod(M, N):
    return sum(M[i][j]*N[j][i] for i,j in product(range(2), repeat=2))


# A specified isometry from dimension 2 to two qubits with rational columns.
V = ((1,0,0,0),(0,Q(3,5),Q(4,5),0))
assert all(sum(x*y for x,y in zip(v,w)) == (i == j)
           for i,v in enumerate(V) for j,w in enumerate(V))
D = len(V)
reds = []
for a in [True, False]:
    reds.append([[sum(Q(reduced(v,v,a)[i][j],D) for v in V)
                  for j in range(2)] for i in range(2)])
for a, U, C in ((True, reds[0], reds[1]), (False, reds[1], reds[0])):
    # Directly contract the two-copy Haar monomials in the specified isometry.
    direct = Q(sum(trprod(reduced(v,v,a), reduced(w,w,a)) +
                   trprod(reduced(v,w,a), reduced(w,v,a))
                   for v in V for w in V), D*(D+1))
    complement = Q(D,D+1)*(trprod(U,U)+trprod(C,C))
    assert direct == complement
    assert direct-trprod(U,U) <= trprod(C,C)
print("Direct two-copy arithmetic verifies the complementary purity identity and variance inequality.")

n = 12
m = n//2
N = n+2
assert 2*m < N <= 2*(m+1)
assert Q(d**(m+1),d**(N-m)) == Q(1,d)
assert Q(d**m,d**(N-m)) == Q(1,d*d)
assert Q(d**m,d**(n+1-m)) == Q(1,d)
print("Largest strictly sub-half cut: exact post-injection reference ratio 1/d, physical purity ratio 1/d^2.")
