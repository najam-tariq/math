# A planar-shadow virtual knot with cyclic group and Jones polynomial one

December 5, 2026. Solo pen-and-paper construction. This disproves the exact conjecture on [printed p. 685 of Kauffman's *Virtual Knot Theory* (1999)](https://www.math.uic.edu/~kauffman/VKT.pdf#page=23), where “almost classical” means **a planar unsigned shadow Gauss code**, as defined on [p. 684](https://www.math.uic.edu/~kauffman/VKT.pdf#page=22). The constructed knot has eight classical crossings, virtual Wirtinger group \(\mathbb Z\), Jones polynomial \(1\), and flat Turaev polynomial \(2t^2-t^4\) up to the overall sign convention. It is nontrivial under ambient virtual isotopy. [Exact source and eligibility](20261205-phase-c-harder-ten-kauffman-virtual-admission.md) · [separate hand audit, provenance and prior-art screen](20261205-phase-c-harder-ten-kauffman-planar-shadow-audit.md).

## Construction and unsigned planarity

Use the convention that \(\sigma_i\) is a positive braid crossing with the entering left strand over, and \(\tau_i\) is the corresponding virtual transposition. Read braid words top to bottom, with the usual closure connecting each bottom position to the same top position. Start from the classical diagram \(B\) given by the closure of
\[
\underbrace{\sigma_1\ \sigma_2\ \sigma_1}_{a,b,c}\
\underbrace{\sigma_2^{-1}\ \sigma_1^{-1}\ \sigma_2^{-1}}_{d,e,f}\
\underbrace{\sigma_1\ \sigma_2}_{g,h}.
\]
Its first six factors give the identity by the braid relation. The remaining closure of \(\sigma_1\sigma_2\) is an unknot, by two ordinary positive destabilizations down to one strand.

Take \(K\) to be the closure of the same word with each factor \(x=\sigma_i^{\pm1}\) at labels \(a,b,c,d,f\) replaced by \(\tau_i x\tau_i\). Leave \(e,g,h\) as they are. These are five specified local replacements, not a search rule. Each swaps the two encountering strands at the real crossing without changing the writhe sign or the permutation of the tangle on its boundary.

To specify the witness without a diagram, traverse the closed braid starting on its first top strand. Its unsigned encounter word is
\[
(a\, b\, d\, e\, g\, h)\ (b\, c\, e\, f\, h)\ (a\, c\, d\, f\, g).
\tag{1}
\]
The parentheses record the strands traversed, in order 1, 3, 2. Indeed the successive crossing pairs of original top labels are \(12,13,23,21,31,32,12,13\), and the final order in bottom positions is \((2,3,1)\). The classical diagram \(B\) has exactly (1) too, so its planar immersion realizes the full unsigned code, not merely an even-parity condition.

Number positions of (1) from 1 through 16. Here are the complete Gauss data. The fourth column can be checked by tracking the over strand in the displayed classical braid; the fifth is obtained by the stated replacements.

| Crossing | Positions in (1) | Writhe | Over position in \(B\) | Over position in \(K\) | Flat arrow in \(K\) |
|---|---|---:|---:|---:|---|
| \(a\) | 1, 12 | \(+\) | 1 | 12 | \(12\to1\) |
| \(b\) | 2, 7 | \(+\) | 2 | 7 | \(7\to2\) |
| \(c\) | 8, 13 | \(+\) | 13 | 8 | \(8\to13\) |
| \(d\) | 3, 14 | \(-\) | 3 | 14 | \(3\to14\) |
| \(e\) | 4, 9 | \(-\) | 4 | 4 | \(9\to4\) |
| \(f\) | 10, 15 | \(-\) | 15 | 10 | \(15\to10\) |
| \(g\) | 5, 16 | \(+\) | 5 | 5 | \(5\to16\) |
| \(h\) | 6, 11 | \(+\) | 6 | 6 | \(6\to11\) |

## Wirtinger group and Jones polynomial

Put the basepoint just before position 4. In this traversal each crossing is first met as an overpass: its first visits are \(e,g,h,b,c,f,a,d\). Give the starting Wirtinger arc generator \(m\). At each underpass, the overpass arc has already been visited, and the incoming underpass arc is the current arc. Induction makes both equal to \(m\), so the underpass conjugation relation makes the outgoing arc equal to \(m\) too, for either crossing sign. This eliminates all other generators. The homomorphism sending every arc generator to \(1\in\mathbb Z\) respects all relations, so the remaining generator is infinite cyclic. This uses the author's [ordinary virtual Wirtinger convention, §4](https://www.math.uic.edu/~kauffman/VKT.pdf#page=9).

[Kauffman, Lemma 7 and Figure 16](https://www.math.uic.edu/~kauffman/VKT.pdf#page=15) show that flanking a crossing by virtual crossings as above leaves its bracket contribution unchanged. In braid terms, the two bracket resolution tangles are the identity and the cap–cup; flanking either by the two virtual transpositions gives the same resolution tangle after detouring. The local crossing sign is unchanged. Applying this at the five sites gives the same bracket and writhe as \(B\), so \(V_K=V_B=1\).

## Nontriviality under ambient virtual isotopy

Forget over/under information but **keep** the orientation of the tangent pair at each double point. This gives the flat virtual string. Its arrow at a positive crossing goes from the over position to the under position, and at a negative crossing from under to over, in the chosen orientation convention. Reversing the plane-orientation convention reverses all arrows and changes the sign of the resulting polynomial; nonvanishing is independent of the convention. The last column of the table lists all eight arrows.

For a flat arrow \(i\), set \(n(i)\) to the number of other arrows whose tail is on the open oriented interval from the tail of \(i\) to its head and whose head is outside, minus the number with the reverse property. By [Turaev, *Virtual strings*, §3.1–3.2](https://arxiv.org/pdf/math/0310218#page=5), \(u(t)=\sum_{n(i)\ne0}\operatorname{sgn}(n(i))t^{|n(i)|}\) is invariant under flat homotopy. An ambient virtual isotopy would induce a flat homotopy upon forgetting overpasses. The unknot has \(u=0\).

For reproducibility, in the order \(a,b,d,e,g,h,c,f\) of first positions in (1), the flat arrows point forward with signs
\[
(-,-,+,-,+,+,+,-),
\]
where minus means backward. The entire interlacement list, showing only partners whose first position is later, is
\[
a:\ d,g,c,f;\quad b:\ d,e,g,h;\quad d:\ g,f;\quad
e:\ g,h,c;\quad g:\ \varnothing;\quad h:\ c,f;\quad c:\ f;\quad f:\ \varnothing.
\]
For each listed pair \(i,j\), add the product of the two forward signs to \(n(i)\) and subtract it from \(n(j)\). This is the defining interval test applied to \(i_1<j_1<i_2<j_2\); all other pairs give zero. The resulting entries are
\[
\begin{array}{c|rrrrrrrr}
i&a&b&d&e&g&h&c&f\\
\hline
n(i)&-2&-2&2&-4&2&2&0&2 .
\end{array}
\]
Thus \(u(t)=2t^2-t^4\ne0\). This proves nontriviality of \(K\) while (1) realizes its unsigned shadow in the plane, completing the strict negation of p. 685.

The proof makes no claim of satisfying the later Alexander-numbering definition of almost classical. No computational witness search, formal verification, independent review or claim of historical priority.
