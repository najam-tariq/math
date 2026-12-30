# Lean formalizations

[Scope index](docs/README.md) · [Formalization manifest](formalization.yaml) · [Comparison references](ComparatorChallenges/README.md) · [Migration notes](patches/README.md)

Each paper is paired with the exact main declaration. The [shared library](NT.lean) contains 65 entry points on Lean 4.29.1. The remaining [classification project](Classified/README.md) uses Lean 4.36.0 and a different Mathlib revision.

Twelve formalizations are conditional on external mathematical inputs: 002–006, 016–018, 021, 023–024 and 029. Each scope note names the inputs. A Lean proof checks the implication from these hypotheses; it does not establish them. The other 54 entries cover the results as stated in their scope notes, which may concern a restricted case or an obstruction.

The axiom report describes dependencies of a proof term. Mathematical inputs passed as arguments to a theorem need not appear in that report. See the [scope index](docs/README.md) for both the classification and the individual assumptions.

## Shared library

Run these commands inside `lean/`, using the pinned toolchain. Select one target to check just that family:

~~~sh
lake exe cache get
lake build +NT.MultilinearAlgebra.RealEigenvectors
~~~

For the entire shared library and a comparison against the original compiled types:

~~~sh
lake build
python3 patches/check_types.py
~~~

The numerical certificate for [047](docs/047.md) is a [local dependency](Certificates/ParameterUniversality/), included automatically. Its 5,228 files account for most of the compilation time. For [061](docs/061.md) use the [separate instructions](Classified/README.md) and [kernel replay](Classified/checks/replay.json).

## Integrity

Run `python3 verify.py` for an offline inventory, link, source-digest, and receipt check. The [shared library receipt](build-receipt.json) binds the checked declarations to their source hashes. This inspection does not replace a Lean build. The [reference modules](ComparatorChallenges/) preserve a separate copy of the original statement source for comparison. The axiom lists in [the index](docs/index.json) are taken from the compiler reports.
