# Library migration

The main project preserves the principal declarations from 65 original Lean 4.29.1 projects. They used the same Mathlib revision but separate modules named `Witness`. Imports are now rooted at `NT.<Subject>.<Paper>`. No local proof is replaced with an assertion.

- Shared geometry, Kontsevich, Fock–Goncharov and graph-theory dependencies live in [Shared](../NT/Shared/). Seventeen source modules were identical across the paired dossiers.
- Qi's two conjectures share the same five tensor definitions. [Qi.lean](../NT/Shared/Qi.lean) supplies them once.
- Two versions of the bounded subadditive argument use different local dependencies. The basin-crisis development uses namespace `BasinSubadditive`, so the autonomous development retains `AutonomousStrange` without a collision.
- The 5,228 sources of family 047 are kept together under [Certificates/ParameterUniversality](../Certificates/ParameterUniversality/). The library imports this numerical certificate by a local Lake dependency.
- Family 061 remains in [Classified](../Classified/). Its compiler and classification modules are incompatible with the rest of the library.

## Compiled-type check

After building the library, run from `lean/`:

~~~sh
python3 patches/check_types.py
~~~

[ReadStatements](ReadStatements.lean) reads declarations from Lean object files. The comparison records expression structure, constants, universe parameters, binder information and de Bruijn indices, while ignoring binder names and source metadata. [Reference digests](../ComparatorChallenges/archive-types.json) were computed from the original independent builds before consolidation. This guards the type of each named result. It does not compare the bodies of imported definitions. The separate project has its own [per-module source and replay record](../Classified/checks/replay.json).

## Source maps

Each [scope note](../docs/README.md) links to a per-paper source map. The keys in `sources` are filenames from the original Lean project. Follow `file` relative to the current `lean/` directory. The current build receipt supplies the corresponding source digest. The archive digests identify earlier files before consolidation, so a changed import can give a different digest without changing the statement.

Where the archived statement note cited a module, `note_lines` records the original line numbers. The current scope note links to the cited modules directly. Several manuscripts share files. The common tensor definitions for 001 and 007 and the library entry points are described above. For 061 the source map follows the classification proof on Lean 4.36.0.
