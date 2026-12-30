# Bochert's index bound

The three Lean files in this directory are by Sebastian Pokutta, from
[Subgroups of small index in the symmetric and alternating groups](https://lemmata.iol.berlin/small-index-subgroups),
[ZIB-IOL/lemmata revision 3c18a81cda4867849f7e183a3f9a52b51d082cde](https://github.com/ZIB-IOL/lemmata/tree/3c18a81cda4867849f7e183a3f9a52b51d082cde/lean/Lemmata/SmallIndex).
The entry and its Lean source are licensed [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

This is the dependency closure of
`Lemmata.SmallIndex.Proof.factorial_le_index_of_isPreprimitive`.
The source files are `Defs.lean`, `Proof/Commutator.lean`, and
`Proof/Base.lean`. The port adds source headers and rewrites the two
local imports to the archive paths. The proof terms and statements
are otherwise unchanged. The original port targeted Lean 4.29.1 and Mathlib revision
`5e932f97dd25535344f80f9dd8da3aab83df0fe6`.

The [classification project](../../README.md) now uses Lean 4.36.0. Its build receipt and replay cover these three files.
