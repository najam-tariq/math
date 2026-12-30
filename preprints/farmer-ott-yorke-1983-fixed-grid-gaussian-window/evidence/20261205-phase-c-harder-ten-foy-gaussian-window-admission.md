# Farmer–Ott–Yorke (1983), Conjecture 4: the specified Gaussian window

December 5, 2026 Pacific. J. Doyne Farmer, Edward Ott and James
A. Yorke, “The dimension of chaotic attractors,” *Physica D:
Nonlinear Phenomena* **7**(1–3), 153–180 (May 1983), original
peer-reviewed research article:
[Elsevier version of record](https://www.sciencedirect.com/science/article/pii/0167278983901252),
DOI [10.1016/0167-2789(83)90125-2](https://doi.org/10.1016/0167-2789(83)90125-2).
The DOI-matched [OpenAlex W2161168724](https://api.openalex.org/works/https://doi.org/10.1016/0167-2789(83)90125-2?select=id,doi,display_name,cited_by_count,publication_year,primary_location)
returned **1,260** on December 5 Pacific (December 6 UTC), with
\(1983\), *Physica D*, journal article and
\(\texttt{publishedVersion}\). No pooling with citing counts for
earlier reports, author manuscripts or neighboring publications.

The entire exact wording is in [published Conjecture 4, printed
p. 170, left column](https://courses.physics.ucsd.edu/2017/Spring/physics221a/Farmer_Dimension_Chaotic_Attractors.pdf#page=18).
Its key verbatim test is that values of \(U_i\) “sufficiently
close to the mean (in the sense of eq. (28)) approach a Gaussian
distribution.” The hypotheses are a typical chaotic attractor of
an invertible system, a natural measure \(\mu\), and fixed
Euclidean grid cubes \(C_i\), with \(U_i=\log(1/\mu(C_i))\).
By [printed p. 169, equations (25)–(28)](https://courses.physics.ucsd.edu/2017/Spring/physics221a/Farmer_Dimension_Chaotic_Attractors.pdf#page=17),
the test is probability-weighted and the specified band is
\((u-u_0)^2/\sigma^2\ll\log(1/\epsilon)\). Equation (26) is a
Gaussian density formula for interval probabilities; thus the
quantitative reading to test is Gaussian accuracy **in that
band**. An ordinary distributional central limit theorem at
bounded standardized distances is a distinct, weaker reading.

The authors' own example is the generalized baker family on
[printed pp. 164–166, equation (12)](https://courses.physics.ucsd.edu/2017/Spring/physics221a/Farmer_Dimension_Chaotic_Attractors.pdf#page=12),
with cutting fraction \(\alpha\) and two contracting widths
\(\lambda_a,\lambda_b\). The full article calls its example
typical; p. 166 expressly distinguishes the special parameters
from the general choices. Its derivation of (26) temporarily
sets the stable widths equal; the **conjecture** does not.
An open set with independently variable widths, rather than
one selected equal-width, symmetric, or grid-aligned case,
is the relevant benchmark against an exceptional-parameter
explanation. No Baire or prevalence quantifier is specified
for arbitrary maps, and none is added to the claim here.

**Independent follow-up.** [John Guckenheimer, “Dimension
estimates for attractors,” printed pp. 358 and 363](https://pi.math.cornell.edu/~gucken/PDF/Guckenheimer_DimensionEstimates_1984.pdf#page=9)
explicitly identifies the Farmer–Ott–Yorke log-normal
prediction and studies its ball-mass version using cylinder
masses and Bernoulli measures for a restricted class.
[Leplaideur–Saussol, *Stochastics and Dynamics* (2012), DOI
10.1142/S0219493712003675](https://doi.org/10.1142/S0219493712003675)
give rigorous central-scale ball-mass limit theorems for
classes of Gibbs measures in hyperbolic dynamics
([accessible manuscript](https://arxiv.org/abs/0912.3170)).
A failure inside the larger original band separates a
weak central limit picture, which can remain valid, from
relative Gaussian predictions of rare cell masses on the
full band used in the original approximation.

No prior credited work matches this title, DOI or work ID.
In particular the counted 1982 PRL on crises and 1984 paper
on strange nonchaotic attractors are different works. Earlier
unscored campaign tests of this paper remain frozen as historical
evidence, in particular the [smooth solenoid](20261205-phase-c-harder-ten-farmer-ott-yorke-smooth-solenoid.md)
whose bounded fluctuation scale did not resolve typicality.
The new test is deliberately on a diverging fluctuation
scale and the specified growing interval of standard deviations.
