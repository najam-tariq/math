"""Generate exact unitary residual rows and Lucas witnesses; Lean checks all inputs."""

import argparse
from collections import Counter
from math import gcd, isqrt, prod
from pathlib import Path

from generate_projective_residual import factors, rating, render


def cutoff(n):
    exponent = 2 * (n // 2 - 1)
    charge = 2 + n * (n + 3) - (n // 2) * (n // 2 + 3)

    def passes(q, weight):
        return any(
            exponent * d > charge and (2**c * weight**d)**2 < q**(exponent*d - charge)
            for d, c in [(32, 208), (64, 543), (96, 962), (128, 1447)]
        )

    if passes(2, 2) and passes(3, 6):
        return 2
    return next(q for q in range(3, 131) if passes(q, 6))


def rows(low=False):
    for n in (range(3, 6) if low else range(6, 36)):
        bound = {3: 4431, 4: 201, 5: 67}[n] if low else cutoff(n)
        for q in range(2, bound):
            if len(factors(q)) != 1:
                continue
            (p, f), = factors(q)
            if (n, q) == (3, 2) or (n == 3 and f == 1 and q >= 1025):
                continue
            center = gcd(n, q + 1)
            fs = Counter({p: f*n*(n-1)//2})
            for i in range(2, n + 1):
                fs.update(dict(factors(q**i - (-1)**i)))
            fs.subtract(dict(factors(center)))
            pairs = sorted((a, b) for a, b in fs.items() if b > 0)
            order = prod(a**b for a, b in pairs)
            weight = rating(2*f*center)
            sigma = prod((a**(b+1)-1)//(a-1) for a, b in pairs)
            degree = (96 if n == 6 else 2**(n-1)) if q == 2 else q**(2*(n//2-1))
            if low:
                extra = (n == 3 and q in (3, 4, 5) or n == 4 and q <= 3 or (n, q) == (5, 2))
                degree = q**(n-1) * (2 if extra else 1)
            if (n, q) in [(6, 2), (6, 3), (4, 3), (4, 5)]:
                # Use all excluded indices rather than rounding to a power of two.
                sigma -= sum(order//i for i in range(1, degree) if order % i == 0)
                depth = 0
            else:
                for depth in range(1, degree.bit_length()):
                    start = 1 if depth == 1 else 2**(depth-1)
                    sigma -= sum(order//i for i in range(start, 2**depth) if order % i == 0)
                    if sigma*weight < order:
                        break
            if sigma*weight >= order:
                raise ValueError((n, q))
            yield n, q, f, depth, pairs


def certificates(data):
    large = {p for *_, pairs in data for p, _ in pairs if p >= 10**6}
    result = {}
    while large:
        p = large.pop()
        fs = factors(p - 1)
        a = next(x for x in range(2, p) if pow(x, p-1, p) == 1 and
                 all(pow(x, (p-1)//l, p) != 1 for l, _ in fs))
        result[p] = (a, [l for l, e in fs for _ in range(e)])
        large.update(l for l, _ in fs if l >= 10**6 and l not in result)
    return result


def prime_file(certs):
    rows = [f"  ⟨{p},{a},[{','.join(map(str, fs))}]⟩" for p, (a, fs) in sorted(certs.items())]
    return """module

public import Witness.UnitLucas

@[expose] public section

namespace HS.AlmostSimple.Hermitian

def certificates : List Lucas := [
""" + ",\n".join(rows) + """]

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem certificates_valid : certificates.all (fun a => a.test certificates)=true := by
  decide +kernel

#print axioms certificates_valid
end HS.AlmostSimple.Hermitian
"""


def batches(data):
    block, cost = [], 0
    for n, q, f, k, pairs in data:
        work = 2**k + sum(2**isqrt(p).bit_length() for p, _ in pairs if p < 10**6)
        if block and (cost + work > 16000 or len(block) >= 20):
            yield block
            block, cost = [], 0
        cost += work
        ps = ",".join(f"({p},{b})" for p, b in pairs)
        block.append(f"  ⟨{n},{q},{f},{k},[{ps}]⟩")
    if block:
        yield block


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    data = list(rows())
    certs = certificates(data)
    groups = list(batches(data))
    folder = Path(__file__).resolve().parent / "Witness"
    checks = (render(groups).replace("Witness.ProjectiveResidual", "Witness.UnitRow")
              .replace("HS.AlmostSimple.FieldGeometry", "HS.AlmostSimple.Hermitian"))
    for name, text in [("UnitPrimes", prime_file(certs)), ("UnitTable", checks)]:
        dest = folder / (name + ".lean")
        if args.write:
            dest.write_bytes(text.encode())
        if dest.read_bytes() != text.encode():
            raise SystemExit(f"{name} differs from the exact reconstruction")
    print(f"Matched {len(certs)} Lucas certificates and {len(data)} rows in {len(groups)} batches.")

    data = list(rows(low=True))
    certs = certificates(data)
    groups = list(batches(data))
    checks = (render(groups).replace("Witness.ProjectiveResidual", "Witness.UnitLowPrimes\npublic import Witness.UnitLowDegree")
              .replace("HS.AlmostSimple.FieldGeometry", "HS.AlmostSimple.Hermitian.Low")
              .replace("r.Accepted", "(r.check lowPool lowMin)"))
    primes = prime_file(certs).replace("certificates", "lowPool")
    for name, text in [("UnitLowPrimes", primes), ("UnitLowTable", checks)]:
        dest = folder / (name + ".lean")
        if args.write:
            dest.write_bytes(text.encode())
        if dest.read_bytes() != text.encode():
            raise SystemExit(f"{name} differs from the exact reconstruction")
    print(f"Matched {len(certs)} low-dimensional certificates and {len(data)} rows in {len(groups)} batches.")
