# Finite almost simple groups

[Theorem 1](Bridge/Interval.lean) covers every group between a finite nonabelian simple group (identified with its inner automorphisms) and its automorphism group. Every partition into at least two cosets repeats an index. The [equivalent socle formulation](Bridge/Main.lean) uses the existing [archive proposition](Witness/Arithmetic.lean). This is the restriction in [the paper](../../preprints/herzog-schonheim-almost-simple/build/source/main.tex), not the arbitrary-group conjecture.

- [Entry point](Witness.lean) · [Statement and assumptions](STATEMENT-FIDELITY.md)
- [Build receipt](build-receipt.json) · [Commands per module](checks/modules.json) · [Axiom reports](checks/axioms.json) · [Kernel replay](checks/replay.json)

## Reproducing the residual tables

From `lean/Classified/`, run the following with Python 3.10 or later. They use the standard library and compare the generated files byte for byte with the six Lean sources in `Witness/`. No Lean installation is needed for this comparison.

~~~sh
python3 -B generate_projective_residual.py
python3 -B generate_unitary_residual.py
python3 -B generate_quadratic_residual.py
~~~

The [projective generator](generate_projective_residual.py) produces `ProjectiveResidualData.lean` and supplies common arithmetic and formatting routines. The [unitary generator](generate_unitary_residual.py) produces `UnitTable.lean`, `UnitLowTable.lean`, `UnitPrimes.lean` and `UnitLowPrimes.lean`. The [orthogonal generator](generate_quadratic_residual.py) produces `QuadTable.lean`. Pass `--write` to regenerate the corresponding files. Lean checks the resulting integer data separately from the Python reconstruction.

## Rebuild

The [Bochert source notes](Witness/Bochert/PROVENANCE.md) identify the upstream files, license and changes made for the original port.

Use x86-64 Linux, Python 3.10+ and [the pinned toolchain](lean-toolchain). The large dependencies are pinned in [Lake's manifest](lake-manifest.json). A clean restore needs substantial disk space. In this directory restore the caches for the full pinned dependency set using the [CFSGCorollary instructions](https://github.com/AxiomMath/CFSGCorollary/tree/22c642fc61d6a010107d71559357365cfc4459cf#build). An existing matching `.lake/packages` with those dependencies built can be reused. No comparator or unrelated corollary statements are imported.

```bash
ulimit -s 1048576
ulimit -Sn 262144
export RUST_MIN_STACK=1073741824
lake env python3 -B prepare.py
lake env python3 -B build.py -j 2
lake env python3 -B replay.py -j 2
```

[prepare.py](prepare.py) fills omitted TauCeti modules from the pinned source. It is a no-op with a complete cache. [build.py](build.py) checks revisions, creates a fresh project output directory and calls Lean for all reachable sources, including the numerical certificates. It rejects unreachable sources and nonstandard axiom reports. The published build used 16 concurrent modules, with two Lean threads per module. The receipts include the exact commands, source identities and working directory.

[replay.py](replay.py) uses Lean's own kernel a second time for each local module. It loads the module's full declaration data over its declared imports, following the Lean 4.36 module visibility rules. It records the theorem and declaration counts separately from compiler-only definitions skipped by the kernel. It does not recheck all transitive dependency bodies. The external classification proof enters through [Bridge.Classification](Bridge/Classification.lean) using the pinned public builds of CFSG and TauCeti.
