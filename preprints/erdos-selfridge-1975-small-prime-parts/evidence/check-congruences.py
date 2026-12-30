"""Check the 16 divisors and all 136 products in manuscript 059."""
from itertools import combinations_with_replacement
from math import prod

anchors = {2: 3, 3: 4, 5: 2, 7: 8, 11: 5, 13: 1}
modulus = prod(p**9 for p in anchors)
# Reduce each power in the displayed expression modulo the common period.
n = sum(
    (p**8 - j) * pow(modulus // p**9, p**8 * (p - 1), modulus)
    for p, j in anchors.items()
) % modulus
assert all((n + j) % p**9 == p**8 for p, j in anchors.items())


def small_prime_part(x):
    remainder = x
    for p in anchors:
        while remainder % p == 0:
            remainder //= p
    return x // remainder


parts = [small_prime_part(n + i) for i in range(1, 17)]
assert parts == [
    42 * 13**8, 5**8, 2**8, 3**8, 2 * 11**8, 1, 60, 7**8,
    2, 3, 8, 5, 18, 13, 28, 33,
]
products = {a*b for a, b in combinations_with_replacement(parts, 2)}
assert len(products) == 136
print(f"n = {n} (mod {modulus})")
print(f"Small-prime parts: {parts}")
print(f"Distinct products, including squares: {len(products)}")
