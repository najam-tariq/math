# Weighted cubic subdivisions beat the fixed-degree Ramanujan ratio

2026-12-04. Solo pen-and-paper counterexample. [Original STOC 2009 statement and 641-citation receipt](20261204-batson-spielman-srivastava-original-source.md) · [separate prior-art search](20261204-batson-spielman-srivastava-subdivision-prior-art.md).

For the exact fixed average degree \(d=6000/2999>2\), arbitrarily large connected simple graphs with positive edge weights have condition number strictly below the conjectured \((d+2\sqrt{d-1})/(d-2\sqrt{d-1})\) by a uniform amount. This is a fixed-degree statement about the combinatorial Laplacian of a clique sparsifier.

## Construction

Take a connected cubic bipartite Ramanujan graph \(G\) from arbitrarily large orders as in [Marcus–Spielman–Srivastava, *Interlacing Families I*](https://annals.math.princeton.edu/2015/182-1/p07). In particular all adjacency eigenvalues below the top eigenvalue \(3\) are at most \(2\sqrt2\); bipartiteness and the eigenvalue \(-3\) do not cause a problem. Replace every edge of \(G\) by a path of length \(L=1000\) with new distinct internal vertices. Give the first and last edge of each path weight \(2/3\) and all other edges weight 1. Call the result \(H\).

If \(G\) has \(n\) vertices, \(H\) has \(N=(3L-1)n/2\) vertices and \(3Ln/2\) edges. Therefore its ordinary average degree is \(6L/(3L-1)=6000/2999\) exactly at every order. All weighted degrees are at most 2: the old vertices have three weights \(2/3\), and new vertices have at most two weights 1. For the combinatorial Laplacian, \(\lambda_{\max}(H)\le4\) follows from \((f(u)-f(v))^2\le2(f(u)^2+f(v)^2)\) and summing the edge energies.

## Lower bound on the spectral gap

Let \(Y\) be the unweighted \(J\)-subdivision of \(G\), where \(J=L+2=1002\). It can be obtained from \(H\) by replacing each weight-\(2/3\) edge by a path of two unit-weight edges. Extend a function on \(H\) to each new midpoint by the mean of its endpoint values. This reduces the energy on that edge from \((2/3)(f(u)-f(v))^2\) to \((1/2)(f(u)-f(v))^2\) and leaves the other energies the same. The variance \(\min_c\sum_v(f(v)-c)^2\) does not decrease when those vertices are added. The variational characterization of the spectral gap gives \(\lambda_2(H)\ge\lambda_2(Y)\).

Set \(\theta=\arccos(2\sqrt2/3)=\arcsin(1/3)\). I claim \(\lambda_2(Y)\ge2-2\cos(\theta/J)\). To prove this, suppose \(0<\lambda<2-2\cos(\theta/J)\) were an eigenvalue, and write \(\lambda=2-2\cos\alpha\), \(0<\alpha<\theta/J\). On any subdivided edge whose endpoint values are \(u,v\), the degree-two recurrence gives at the \(j\)-th vertex
\[
f_j=\frac{\sin((J-j)\alpha)\,u+\sin(j\alpha)\,v}{\sin(J\alpha)}.
\]
The denominator is nonzero, and the value vector on the old vertices is therefore nonzero. At the old vertices the degree-three eigen-equations force that vector to be an eigenvector of the adjacency matrix of \(G\), with eigenvalue
\[
\mu=\frac{(3-\lambda)\sin(J\alpha)-3\sin((J-1)\alpha)}{\sin\alpha}
=3\cos(J\alpha)+\tan(\alpha/2)\sin(J\alpha).
\]
This exceeds \(2\sqrt2\) since \(J\alpha<\theta\). It is strictly below \(3\), since \(3(1-\cos(J\alpha))=3\tan(J\alpha/2)\sin(J\alpha)>\tan(\alpha/2)\sin(J\alpha)\). Consequently it cannot be an eigenvalue of \(G\). This proves the claimed lower gap bound.

## Strict comparison, uniformly in the order of the graph

By integrating \((1-t^2)^{-1/2}\ge1+t^2/2\) from 0 to \(1/3\), \(\theta\ge55/162\), and \(\theta<1\). The elementary cosine bound \(2-2\cos x\ge x^2(1-x^2/12)\) then yields
\[
\lambda_2(H)\ \ge\ 2-2\cos(\theta/1002)\
>\left(\frac{121}{360\cdot1002}\right)^2
>\frac1{2999^2}.
\]
For the first strict inequality use \(1-\theta^2/(12\cdot1002^2)>99/100\) and \((99/100)(55/162)=121/360\). For the last use \(1002\cdot360=360720<362879=2999\cdot121\).

Consequently the condition number is uniformly bounded by a constant strictly below \(4\cdot2999^2\). But \(d-2=2/2999\), hence
\[
\frac{d+2\sqrt{d-1}}{d-2\sqrt{d-1}}
=\frac{(\sqrt{d-1}+1)^4}{(d-2)^2}>4\cdot2999^2 .
\]
On \(\mathbf 1^\perp\) the Laplacian of \(K_N\) is \(N I\). Rescaling all the weights of \(H\) by \(N/\lambda_2(H)\) therefore gives a \(\kappa\)-approximation of \(K_N\) in the original sense, with \(\kappa=\lambda_{\max}(H)/\lambda_2(H)\) strictly below the conjectured value by an amount independent of \(N\). The rescaling preserves the support and its average degree. All checks are on the specified Laplacian; they do not omit the largest eigenvalue on the grounds that the base graph is bipartite.

**Scope and provenance.** The construction is for a fixed rational degree just above 2. It does not address an integer-only variant or a claim about just the leading term as \(d\) grows. The cubic Ramanujan family is an existing theorem. Long subdivisions are a known model; the endpoint weight choice, two-edge comparison for the combinatorial Laplacian, and resulting strict condition-number inequality were worked out in this native chat. The related subdivision source was found in the subsequent prior-art search. No worker, computational witness search, independent review, or kernel check.
