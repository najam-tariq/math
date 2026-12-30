"""Verify the proposed 1975 threshold at k=16 on one explicit block."""
from itertools import combinations_with_replacement

def smooth_part(n):
    remainder = n
    for p in (2, 3, 5, 7, 11, 13):
        while remainder % p == 0:
            remainder //= p
    return n // remainder

first = 22_126_933_374
parts = [smooth_part(n) for n in range(first, first + 16)]
products = [a * b for a, b in combinations_with_replacement(parts, 2)]
assert len(products) == len(set(products)) == 136
print(f"{first:,} through {first + 15:,}: {parts}")
print("136 products, 136 distinct (squares included)")
