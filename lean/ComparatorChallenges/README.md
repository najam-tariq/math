# Statement references

Each numbered [scope page](../docs/README.md) links to a Lean reference module and a JSON comparison configuration. The reference modules snapshot the source file containing the principal declaration. They keep the proof, so the challenge folder itself uses no proof holes. They are separate modules and are never imported by the candidate proofs. Do not import a solution and its corresponding reference into the same environment: the declaration names intentionally coincide.

The snapshots guard against changes to the reference declaration, not the correctness of its mathematical interpretation. They share imports with the candidate, so an independent review should check the imported definitions as well.

## Verification

1. From `lean/`, build the selected family with the command on its scope page. For 061 follow [the separate project instructions](../Classified/README.md).
2. Run `python3 verify.py` to check the source inventory and comparison configurations. After a full shared build run `python3 patches/check_types.py` to compare the 65 exported theorem types with the original compiled statements.
3. For an additional comparison using [Lean Comparator](https://github.com/leanprover/comparator), choose the JSON beside the statement. The main project targets Lean 4.29.1 and requires a compatible standalone Comparator. The [AlmostSimple](AlmostSimple.json) pair is a separate Lean 4.36.0 project. Place the reference and JSON under a temporary `ComparatorChallenges/` in a copy of that project and use the corresponding toolchain.

The JSON files identify comparison targets. Generation of a configuration is not a successful Comparator run. The compiler and separate classification replay are documented independently.
