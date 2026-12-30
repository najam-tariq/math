# Kauffman (1999) planar-shadow conjecture: hand audit and provenance

December 5, 2026. [Exact construction and proof](20261205-phase-c-harder-ten-kauffman-planar-shadow-disproof.md) · [eligibility and source receipt](20261205-phase-c-harder-ten-kauffman-virtual-admission.md).

**Provenance.** Constructed in the solo Phase C research chat, native thread [internal session], after screening the 1999 published statement and Silver–Williams. The idea was to prescribe the two elementary invariants by different unknot assignments to a single classical unsigned diagram, rather than virtualize an unknotting crossing of a nontrivial classical knot. The concrete braid comes from two sides of the three-strand braid relation followed by the braid \(\sigma_1\sigma_2\); the overpasses come from a descending traversal starting immediately before the fourth position of the displayed word. The nonzero flat polynomial was found by hand from the actual arrow intervals. No code sought, constructed, reduced, or checked knots. This is a second self-check, not independent verification or a formal proof assistant receipt.

## Hand check in a different representation

**Shadow and normalization.** Swap the row entries at each crossing of the classical braid, retaining top strand names. From the initial row \(123\), the rows after \(a,\ldots,h\) are \(213,231,321,312,132,123,213,231\). Reading labels down each strand yields \(abdegh,\ acdfg,\ bcefh\), respectively for strands 1, 2, 3. The cycle of the closure is \(1\to3\to2\to1\), which certifies the Gauss word in the proof by geometric realization. The transposition at each end of each changed tangle conjugates the central two-strand crossing: it acts trivially on both smoothing pairings, pairing the two boundary strands straight through or pairing the two top and the two bottom ends. Thus its contribution to each skein state is the same; the five replacements retain \((+,+,+,-,-,-,+,+)\) in braid order and give precisely the same normalized bracket as the classical unknot. The five changes do not change the unsigned word.

**Group.** Starting at position 4, the concrete over/under sequence is
\[
 O_e\,O_g\,O_h\,O_b\,O_c\,U_e\,O_f\,U_h\,O_a\,U_c\,O_d\,U_f\,U_g\,U_a\,U_b\,U_d .
\]
At each underpass the over arc already has the first meridian as its generator, so the resulting relator identifies the next generator with that meridian, including the last, which is redundant on closure. Sending the meridian to \(1\in\mathbb Z\) gives an inverse to the resulting cyclic presentation.

**Direct interval recount.** For each flat arrow list the endpoints occurring *singly* inside its oriented tail-to-head interval; the plus/minus symbols below identify those endpoints as tails/heads. Endpoints whose opposite ends also lie inside cancel. This checks the earlier pairwise interlacement sum without using its list.

| Arrow | Single endpoints within the oriented interval | Total |
|---|---|---:|
| \(a\) | \(c^-,d^-,f^+,g^-\) | \(-2\) |
| \(b\) | \(e^+,h^-,d^-,g^-\) | \(-2\) |
| \(c\) | \(e^+,f^-,h^-,a^+\) | \(0\) |
| \(d\) | \(g^+,b^+,f^-,a^+\) | \(2\) |
| \(e\) | \(h^-,c^-,g^-,b^-\) | \(-4\) |
| \(f\) | \(a^-,d^+,h^+,c^+\) | \(2\) |
| \(g\) | \(b^+,e^+,a^+,d^-\) | \(2\) |
| \(h\) | \(b^+,c^+,e^+,f^-\) | \(2\) |

All sums add to zero as they should for a flat string. The difference in multiplicities gives \(2t^2-t^4\). Turaev's [§3.1–3.2](https://arxiv.org/pdf/math/0310218#page=5) includes the unframed first move in the invariance, so the contradiction is to ambient virtual triviality. This also distinguishes the knot from any classical knot.

## Prior-art and scope recheck

- Searched the exact p. 685 wording, the planar/unsigned shadow formulation, cyclic or trivial Wirtinger group with unit Jones, descending virtual knots, classical-unknot virtualization, and the present braid/Gauss and flat-polynomial signatures. Checked the original printed pp. 684–685, Silver–Williams, and follow-up constructions of virtual knots invisible to both invariants. No prior disproof of the exact original statement or prior identification of this witness was found in the sources checked.
- The [Hrencecin–Kauffman family](https://arxiv.org/pdf/math/0112206#page=22), Table 1 and Theorems 5.8 and 5.12, is material because it also has unit Jones and cyclic group. In the published family of diagrammatic representatives the unsigned chord graph is a star, with each horizontal leaf meeting only the vertical chord. Therefore these are not planar unsigned shadow diagrams as presented, by the odd interlacement at a leaf. This does not classify all possible diagrams of their knots.
- [Dye–Kauffman's Family B](https://arxiv.org/pdf/math/0402308#page=17), Figures 17 and 19 and Theorems 4.3–4.4, also gives both elementary invariants. Its left one-strand tangle has two interlaced ordinary crossings appearing as \(A B A B\) ignoring the virtual crossing; neither interlaces any crossing outside that tangle. This gives odd interlacement, ruling out planarity of the shown code. Their Family B knots are flat-trivial, which in any event separates them from the witness here. Their separate Family A has noncyclic group. Figure 24 is a different conjectural family, not a checked earlier resolution.
- [Silver–Williams](https://doi.org/10.1142/S0218216504003196) start from nontrivial classical knots with a single unknotting crossing. Their examples fit the author’s unsigned-planarity hypothesis but their nontrivial involutory quandles exclude cyclic group, as explained in the admission. The present example instead starts from two classical unknot assignments and uses flat virtual homotopy, not that nontrivial involutory quandle mechanism.
- The modern Alexander-numberable meaning of “almost classical,” the blanket virtual version without planarity, and Jones detection of the **classical** unknot are different assertions. No result is claimed for them. Priority remains unestablished; the search does not replace an independent review or a comprehensive comparison against equivalent diagrams in unpublished or tabulated examples.
