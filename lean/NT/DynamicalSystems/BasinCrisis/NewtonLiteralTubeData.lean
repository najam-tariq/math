import NT.DynamicalSystems.BasinCrisis.NewtonCommonSeedStep

namespace BasinCrisis
namespace CoupledNewtonData

/-- Data fixed independently of the active work widths and the
size of the current residual. -/
structure NewtonLiteralTubeData (A : NewtonDeckAmbient)
    (a α L δ ε r C σ σ₂ ρ D : ℝ) : Prop where
  jets : NewtonUniformSeedJets A a α r C
  first : ∀ z ∈ fourierStrip a,
    ‖A.first (newtonSeedInput α z)-complexReferenceAxisJet L δ ε z 0‖ ≤ σ
  Hessian : NewtonSeedHessianBounds A a α L δ ε r C σ C σ₂
  shear : ∀ z ∈ fourierStrip a, ‖complexReferenceShear δ z‖ ≤ ρ
  radius_nonneg : 0 ≤ ρ
  radius_small : ρ ≤ 1/16
  room : D ≤ r
  frameRoom : D ≤ ρ
  jetRoom : σ+C*D ≤ ρ

end CoupledNewtonData
end BasinCrisis
