# Mathematics

[Overview PDF](overview.pdf) · [Overview TeX](overview.tex) · [History](history.md) · [Web edition](.github/scripts/README.md) · [Rights](LICENSE)

These 66 manuscripts cover 24 subjects. Each has a Lean declaration and a one-page explanation. Some give counterexamples to the source claim. Others prove a special case or identify why a particular argument fails. The numbered scope notes state the assumptions and the exact conclusion.

Twelve formalizations are conditional on external mathematical inputs: 002–006, 016–018, 021, 023–024 and 029. Each [scope note](lean/docs/README.md) names the inputs. A Lean proof checks the implication from these hypotheses; it does not establish them. The other 54 entries cover the results as stated in their scope notes, which may concern a restricted case or an obstruction.

- [Browse by subject](CONTENTS.md#subjects) for the questions and results.
- [Read a proof summary](reasoning_traces/README.md) and follow the links to the underlying research notes.
- [Check a formal statement](lean/docs/README.md) or [build the proofs](lean/README.md).
- [Find a paper and its citation](preprints/README.md), LaTeX source, and supporting evidence.

## Selected results

| No. | Result | Verification |
| --- | --- | --- |
| [061](preprints/herzog-schonheim-almost-simple/README.md) | Every nontrivial coset partition of a finite almost simple group repeats a subgroup index. | [Theorem and replay](lean/docs/061.md) |
| [065](preprints/mcdiarmid-penman-iliopoulos-2016-comparable-sorting/README.md) | At the balanced-chain cap, the balanced union of chains is the unique minimizer of the number of linear extensions up to isomorphism. | [Scope](lean/docs/065.md) |
| [066](preprints/minc-1983-order-nine/README.md) | For nonnegative integer matrices of order nine with every row and column sum equal to three, the minimum permanent is 42. | [Scope](lean/docs/066.md) |
| [050](preprints/sekino-susskind-2008-magnetization-pulse/README.md) | Erasing two computational basis labels does not certify erasure of arbitrary qubit states. | [Scope](lean/docs/050.md) |

## Citation and review

AI tools assisted with mathematical exploration, writing, and formalization. The research notes include exploratory arguments and automated reviews. The Lean checks apply to the named statements and their hypotheses. Run `python3 -B lean/verify.py` from the repository root for an offline check of the files, links, and recorded verification results.

Manuscript numbers follow the source catalogue and remain stable across editions. Numbers 035 and 038 are omitted here. Use the citation in each paper folder. Source publications and prior results are credited in the individual entries. Formal verification applies to the named declarations and does not establish priority or substitute for specialist review.
