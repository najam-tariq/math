# A 13-vertex counterexample to KNSV Conjecture 8.1

[Original statement](https://arxiv.org/html/2609.07728v2). The conjecture asserts that equality of the loopy polynomial, the U-polynomial, the polychromate, and the Tutte symmetric function are equivalent for simple graphs.

The graph6 strings are below. The first string contains **two literal backslashes**.

```text
G = L?`@?bG\\faA?S
H = L?`@?bGkzjaA?S
```

Both graphs are connected and simple, with 13 vertices and 24 edges. The [edge-subset implementation](check.cpp) compares their complete U-polynomial tables (584 terms in each) and finds them identical. It computes the normalized loopy polynomial at the same time, with a different coefficient for x₀⁴x₃x₅: 6471 versus 6472. The [independent vertex-partition implementation](crosscheck.cpp) confirms equality of the polychromates and reproduces the same mismatch. Each implementation uses exact integer arithmetic. The [saved output](crosscheck.txt) records both counts.

These data negate the asserted equivalence. The records for order 12 are separate partial research; the 13-vertex witness does not establish global minimality.
