"""Reproduce the orthogonal residual table; Lean checks the numbers and coverage."""

import argparse
from collections import Counter
from math import isqrt, prod
from pathlib import Path

from generate_projective_residual import factors, render


def cutoff(n):
    k = n // 2
    charge = 2 + n*(n+1) - k*(k+1)
    return next(q for q in range(2, 1604) if any(
        charge <= (n-4)*D and 2**(2*c) < 2**D * q**((n-4)*D - charge)
        for D, c in [(32, 208), (64, 543), (96, 962), (128, 1447)]
    ))


def cases():
    for d in range(3, 16):
        for s in range(3):
            for q in range(2, cutoff(2*d+s)):
                if len(factors(q)) != 1 or (s == 1 and q % 2 == 0):
                    continue
                if (d, q, s) != (3, 2, 0):  # Eight.projectiveEquiv
                    yield d, q, s


def row(d, q, s):
    fs = Counter(dict(factors([1, 2, 2*(q+1)][s])))
    for i in range(d):
        fs.update(dict(factors(q**(i+1)-1)))
        fs.update(dict(factors(q**(i+s)+1)))
        fs.update({p: a*(2*i+s) for p, a in factors(q)})
    pairs = sorted(fs.items())
    order = prod(p**a for p, a in pairs)
    bound = 2*q**(2*d+s-4)
    tail = prod((p**(a+1)-1)//(p-1) for p, a in pairs)
    for k in range(bound.bit_length()):
        if tail < order:
            return pairs, k
        tail -= sum(order // i for i in range(2**k, 2**(k+1)) if order % i == 0)
    raise ValueError((d, q, s))


def batches():
    block, cost = [], 0
    for d, q, s in cases():
        fs, k = row(d, q, s)
        extra = 2**k + sum(2**isqrt(p).bit_length() for p, _ in fs)
        if block and (len(block) >= 24 or cost + extra > 18000):
            yield block
            block, cost = [], 0
        cost += extra
        data = ",".join(f"({p},{a})" for p, a in fs)
        block.append(f"  ⟨{d},{q},{s},{k},[{data}]⟩")
    if block:
        yield block


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    groups = list(batches())
    text = (render(groups).replace("Witness.ProjectiveResidual", "Witness.QuadRow")
            .replace("HS.AlmostSimple.FieldGeometry", "HS.AlmostSimple.Quadratic"))
    dest = Path(__file__).resolve().parent / "Witness" / "QuadTable.lean"
    if args.write:
        dest.write_bytes(text.encode())
    if dest.read_bytes() != text.encode():
        raise SystemExit("QuadTable differs from the exact reconstruction")
    print(f"Matched {sum(map(len, groups))} rows in {len(groups)} batches.")
