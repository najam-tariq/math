import NT.MathematicalPhysics.ExternalPotentials.PureWitness

namespace KontsevichExternal

open KontsevichPotential

/-- Necessary instance of Conjecture 3.1: at fixed s₂=1 with all other
potential coefficients zero, an independent external-time tau series
must match the normalized Gaussian jet and satisfy the first KdV identity. -/
def PureQuinticExternalKdVConjecture : Prop :=
  ∃ Z : MvPowerSeries ℕ ℂ, PureTauAgreement 1 Z ∧
    kdvResidual (independentTimeSlice Z)=0

theorem pureQuinticExternalKdVConjecture_false : ¬ PureQuinticExternalKdVConjecture :=
  conjecture31_fixed_pure_specialization_false

#print axioms pureQuinticExternalKdVConjecture_false
#print axioms pureJet_bilinear_residual

end KontsevichExternal
