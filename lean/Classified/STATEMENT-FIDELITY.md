# Statement fidelity: Theorem 1

The [source manuscript](../../preprints/herzog-schonheim-almost-simple/build/source/main.tex), Theorem 1 (label `th:main`), fixes a nonabelian finite simple group S and an arbitrary group G between S, identified with its inner automorphisms, and Aut(S). It asserts that each nontrivial coset partition of G repeats a subgroup index.

[HS.AlmostSimple.theorem_one](Bridge/Interval.lean) has exactly that input. It quantifies over a finite simple S, two witnesses of noncommutation, and a subgroup G of `MulAut S` containing the range of `MulAut.conj`. There is no index hypothesis. For every n ≥ 2, every family H of subgroups and every family t of translates, the partition premise is

```lean
∀ x : G, ∃! i : Fin n, (t i)⁻¹ * x ∈ H i
```

The goal is `∃ i j : Fin n, i ≠ j ∧ (H i).index = (H j).index`. The subgroups are not required to be distinct. A whole-group part would contradict unique coverage of any point of another part. Every coset is nonempty, so enumeration by a finite index set loses no partitions of a finite group. The companion `theorem_one_right` derives the right-coset form by inversion.

## From the manuscript to the classification

1. [AlmostSimpleBridge](Witness/AlmostSimpleBridge.lean) constructs the normal copy of S by conjugation, proves faithfulness and triviality of its centralizer, and applies the [socle theorem](Bridge/Main.lean). The latter proves the [original archive proposition](Witness/Arithmetic.lean) and its expanded version independently of the interval formulation.
2. [Classification](Bridge/Classification.lean) imports [the certified classification](https://github.com/AxiomMath/CFSG/blob/b78a4e29973b8eaa19bd9f951f597338d80ff356/CFSG/Certified/Classification.lean) as a **proved theorem** and converts it to [TauCeti's classification statement](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/GroupTheory/SpecificGroups/CFSG/Classification.lean). [Nonexceptional](Bridge/Nonexceptional.lean) dispatches the alternating, classical and sporadic groups. The cyclic case contradicts noncommutativity.
3. [Residual](Bridge/Residual.lean) handles the Tits group and small field parameters. [ExceptionalOrders](Bridge/ExceptionalOrders.lean) and [ExceptionalOuter](Bridge/ExceptionalOuter.lean) link the group models to the order and outer automorphism bounds. [PrimeTail](Bridge/PrimeTail.lean) separates off the characteristic prime in the divisor estimate.
4. The remaining cases are [Suzuki](Bridge/Suzuki.lean), [small Ree](Bridge/Ree.lean), [large Ree](Bridge/Large.lean), [G₂](Bridge/G2.lean), [F₄](Bridge/F4.lean), [E₆, E₇ and E₈](Bridge/SeriesE.lean), [triality and twisted E₆](Bridge/Twisted.lean). The [large Ree degree bound](Bridge/LargeDegree.lean), for example, comes from two independent directions acting on a common central root. Their commutators and conjugations are proved in [LargeRoots](Bridge/LargeRoots.lean) and [LargeRays](Bridge/LargeRays.lean). No minimum-degree table is an extra hypothesis of the theorem.

## Verification boundary

Lean 4.36.0 on x86-64 Linux, with the [pinned package manifest](lake-manifest.json). The [compiler receipt](build-receipt.json) covers every local Lean source. No admissions, project axioms or native decision shortcuts are used. The [reported dependencies](checks/axioms.json) of the main results are `propext`, `Classical.choice`, and `Quot.sound`. This is a proof of the finite almost-simple case, not a claim that all groups satisfy the conjecture. The registry retains the original research status, “restricted theorem”.

A separate [kernel replay](checks/replay.json) checked all 752 project modules over their declared imports. Lean accepted 15,791 declarations, including 13,028 theorems. The replay also reports 25 implementation-only declarations (unsafe or partial definitions in Lean's generated code), which Lean's replay algorithm excludes. No theorem was excluded. The replay driver uses Lean's own kernel, not an independently implemented proof checker. The CFSG and TauCeti dependency artifacts are trusted at their pinned revisions.
