"""Reproduce the residual PSL table from the cutoffs, using exact arithmetic.

Run from the Lean project with Python 3.10+. The default checks the saved
file byte for byte. --write regenerates it. The Lean proof verifies the rows
and coverage separately; it does not call this script.
"""

import argparse
from fractions import Fraction
from math import gcd, isqrt, prod
from pathlib import Path

CUTOFF = {3: 3200, 4: 240, 5: 70, 6: 34, 7: 21, 8: 15, 9: 12, 10: 10,
          11: 9, 12: 8, 13: 7, 14: 6, 15: 5, 16: 5}
PREVIOUS = {3: 16, 4: 5, 5: 4, 6: 3}


def is_prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def cases():
    for n in range(3, 23):
        bound = CUTOFF.get(n, 4)
        for p in range(2, bound):
            if not is_prime(p):
                continue
            q, f = p, 1
            while q < bound:
                if q > PREVIOUS.get(n, 2) and not (n == 3 and f == 1 and q >= 780):
                    yield n, q, f
                q, f = q * p, f + 1


def factors(s):
    result = []
    p = 2
    while p * p <= s:
        e = 0
        while s % p == 0:
            s //= p
            e += 1
        if e:
            result.append((p, e))
        p += 1
    if s > 1:
        result.append((s, 1))
    return result


def rating(t):
    ds = [i for i in range(1, t + 1) if t % i == 0]
    return max(Fraction(sum(d for d in ds if d <= u), u) for u in ds)


def row(n, q, f):
    order = prod(q**n - q**i for i in range(n)) // ((q - 1) * gcd(q - 1, n))
    weight = rating(2 * f * gcd(n, q - 1))
    fs = factors(order)
    tail = prod((p**(e + 1) - 1) // (p - 1) for p, e in fs)
    for k in range((q**(n - 1)).bit_length()):
        if tail * weight < order:
            return fs, k
        tail -= sum(order // i for i in range(2**k, 2**(k + 1)) if order % i == 0)
    raise ValueError(f"no depth for {(n, q, f)}")


def batches():
    # Keep expensive trial-division or long prefix checks in smaller batches.
    block, cost = [], 0
    for n, q, f in cases():
        fs, k = row(n, q, f)
        work = 2**k + sum(2**isqrt(p).bit_length() for p, _ in fs)
        if block and (len(block) >= 24 or cost + work > 18000):
            yield block
            block, cost = [], 0
        cost += work
        pairs = ",".join(f"({p},{e})" for p, e in fs)
        block.append(f"  ⟨{n},{q},{f},{k},[{pairs}]⟩")
    if block:
        yield block


def render(groups):
    s = """module

public import Witness.ProjectiveResidual

set_option backward.privateInPublic true

@[expose] public section

namespace HS.AlmostSimple.FieldGeometry

/- The generator supplies only integers. Lean checks all primes, order identities,
   truncation depths and strict inequalities before these rows can be used. -/
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000

"""
    for i, group in enumerate(groups):
        s += f"private def block{i} : List Row := [\n" + ",\n".join(group) + "]\n\n"
        s += (f"private theorem block{i}_valid : block{i}.all (fun r => decide r.Accepted)"
              " = true := by decide +kernel\n\n")
    names = [f"block{i}" for i in range(len(groups))]
    s += "def residualRows : List Row :=\n  " + " ++ ".join(names) + "\n\n"
    s += """theorem residualRows_valid (r : Row) (hr : r ∈ residualRows) : r.Accepted := by
  have h : residualRows.all (fun r => decide r.Accepted) = true := by
    simp only [residualRows,List.all_append,
      """
    s += ",\n      ".join(name + "_valid" for name in names)
    return s + """,Bool.and_self]
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

#print axioms residualRows_valid
end HS.AlmostSimple.FieldGeometry
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    target = Path(__file__).resolve().parent / "Witness" / "ProjectiveResidualData.lean"
    groups = list(batches())
    data = render(groups).encode("utf-8")
    if args.write:
        target.write_bytes(data)
    if target.read_bytes() != data:
        raise SystemExit("residual table does not match the exact reconstruction")
    print(f"Matched {sum(map(len, groups))} rows in {len(groups)} batches.")
