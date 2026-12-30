import NT.MathematicalPhysics.ExternalPotentials.MixedPotential
import NT.MathematicalPhysics.ExternalPotentials.ExternalCoefficient

namespace KontsevichExternal

open KontsevichPotential PowerSeries
open scoped BigOperators PowerSeries NNReal

noncomputable section

/-- Homogeneous specialization of the independent times T₁,T₃ under
T₁ ↦ x q, T₃ ↦ y q³ with q a formal series variable. -/
def twoTimeRay (x y : ℂ) (F : Series) : PowerSeries ℂ :=
  PowerSeries.mk fun k => ∑ j ∈ Finset.range (k/3+1),
    coefficient (k-3*j) j F*x^(k-3*j)*y^j

theorem twoTimeRay_weight_two (F : Series) (x y : ℂ) :
    coeff 2 (twoTimeRay x y F)=coefficient 2 0 F*x^2 := by
  norm_num [twoTimeRay]

theorem twoTimeRay_weight_four (F : Series) (x y : ℂ) :
    coeff 4 (twoTimeRay x y F)=coefficient 4 0 F*x^4+coefficient 1 1 F*x*y := by
  norm_num [twoTimeRay,Finset.sum_range_succ]

/-- The source arithmetic fixes T₁ = −p₁ and T₃ = −p₃/3,
where pⱼ is the jth power sum of the inverse spectrum. -/
def airyTimeRay {n : ℕ} (lam : Fin n → ℝ≥0) (F : Series) : PowerSeries ℂ :=
  twoTimeRay (-inverseTrace lam 1) (-inverseTrace lam 3/3) F

/-- Agreement with the normalized Gaussian logarithm on all positive
diagonal matrices at the only two external weights used in the first
KdV equation at T=0. No values of independent coefficients are imposed. -/
def MixedAiryJet (a u : ℂ) (F : Series) : Prop :=
  ∀ (n : ℕ) (lam : Fin n → ℝ≥0), (∀ i, 0 < lam i) → ∀ k : ℕ, k=2 ∨ k=4 →
    coeff k (airyTimeRay lam F)=coeff k (formalLog (mixedWeightTau lam a u))

/-- Explicit independent-time realization of the two relevant homogeneous
parts of the logarithm. It works at every positive diagonal precision. -/
def mixedLogJet (a u : ℂ) : Series :=
  PowerSeries.mk fun i => PowerSeries.mk fun j => if i=1 ∧ j=1 then 3*a^3*u/2 else 0

theorem mixedLogJet_agreement (a u : ℂ) : MixedAiryJet a u (mixedLogJet a u) := by
  intro n lam hl k hk
  rcases hk with rfl | rfl
  · rw [airyTimeRay,twoTimeRay_weight_two,mixed_freeEnergy_weight_two]
    simp [coefficient,mixedLogJet]
  · rw [airyTimeRay,twoTimeRay_weight_four,mixed_freeEnergy_weight_four lam hl]
    simp [coefficient,mixedLogJet]
    ring

private theorem inverseTrace_identity (n k : ℕ) :
    inverseTrace (fun _ : Fin n => 1) k = n := by
  simp [inverseTrace,inversePrecision]

theorem mixed_airy_jet_coefficients {a u : ℂ} {F : Series} (h : MixedAiryJet a u F) :
    coefficient 2 0 F=0 ∧ coefficient 4 0 F=0 ∧ coefficient 1 1 F=3*a^3*u/2 := by
  have h2 := h 1 (fun _ => 1) (fun _ => by norm_num) 2 (Or.inl rfl)
  rw [airyTimeRay,twoTimeRay_weight_two,mixed_freeEnergy_weight_two,inverseTrace_identity] at h2
  norm_num at h2
  have h1 := h 1 (fun _ => 1) (fun _ => by norm_num) 4 (Or.inr rfl)
  have h4 := h 2 (fun _ => 1) (fun _ => by norm_num) 4 (Or.inr rfl)
  rw [airyTimeRay,twoTimeRay_weight_four,mixed_freeEnergy_weight_four _ (fun _ => by norm_num),
    inverseTrace_identity,inverseTrace_identity] at h1 h4
  norm_num at h1 h4
  refine ⟨h2,?_,?_⟩
  · linear_combination (1/12:ℂ)*h4-(1/3:ℂ)*h1
  · linear_combination 4*h1-(1/4:ℂ)*h4

/-- The first KdV identity at the origin only uses these three
coefficients of the independent-time logarithm. -/
theorem external_constant_residual (F : Series) :
    coefficient 0 0 (logKdvResidual F) =
      24*coefficient 4 0 F+24*(coefficient 2 0 F)^2-4*coefficient 1 1 F := by
  simp only [logKdvResidual,coefficient_add_zero,coefficient_sub_zero,
    coefficient_scalar_mul_zero,coefficient_mul_zero,coefficient_dx_zero,coefficient_dy_zero]
  norm_num
  ring

/-- The exact second counterexample, for all choices of the two potentials. -/
theorem mixed_airy_residual {a u : ℂ} {F : Series} (h : MixedAiryJet a u F) :
    coefficient 0 0 (logKdvResidual F) = -6*a^3*u := by
  obtain ⟨h2,h40,h11⟩ := mixed_airy_jet_coefficients h
  rw [external_constant_residual,h2,h40,h11]
  ring

/-- Already the weaker requirement that a Gaussian-compatible slice of the
independent-time free energy obey the first KdV identity for any fixed
potentials is false. The fixed counterexample sets s₀=s₂=1. -/
theorem external_mixed_kdv_impossible :
    ¬ ∀ a u : ℂ, ∃ F : Series, MixedAiryJet a u F ∧ logKdvResidual F=0 := by
  rintro h
  obtain ⟨F,hF,h0⟩ := h 1 1
  have h6 := mixed_airy_residual hF
  simp [h0,coefficient] at h6

#print axioms mixedLogJet_agreement
#print axioms mixed_airy_residual
#print axioms external_mixed_kdv_impossible

end
end KontsevichExternal
