import NT.MathematicalPhysics.ExternalPotentials.GraphIdentityNumeric
import NT.MathematicalPhysics.ExternalPotentials.GraphRationalProof

namespace KontsevichExternal

/-- The exact coefficients computed by the kernel discharge both rational
graph identities. -/
theorem checkedGraphRationalCertificate : GraphRationalCertificate :=
  ⟨three_rational_of_polynomial three_poly_checked,
    five_rational_of_polynomial five_poly_checked⟩

#print axioms checkedGraphRationalCertificate

end KontsevichExternal
