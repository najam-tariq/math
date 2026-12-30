import NT.MathematicalPhysics.ExternalPotentials.ExternalBridge
import NT.MathematicalPhysics.ExternalPotentials.WeightFivePolynomial

namespace KontsevichExternal

open KontsevichPotential MvPolynomial

noncomputable section

/-- If the quintic square moment has the source's stated homogeneous
odd-trace polynomial representation, its coefficients are forced by
the checked Gaussian evaluations, without differentiating at fixed N. -/
theorem identify_oddTraceMoment {P : MvPolynomial (Fin 3) ℂ}
    (hP : P.IsWeightedHomogeneous oddWeights 5)
    (h : ∀ n : ℕ, 0 < n → eval (fun _ => (n:ℂ)) P=traceMoment n [5,5]) :
    P=oddWeightFivePoly 180 600 165 := by
  have hshape := oddWeightFive_shape hP
  let a := P.coeff p1Five
  let b := P.coeff p1TwoP3
  let c := P.coeff p5Once
  have hfit (n : ℕ) (hn : 0 < n) :
      a*(n:ℂ)^5+b*(n:ℂ)^3+c*n=traceMoment n [5,5] := by
    have he := h n hn
    conv at he => lhs; rw [hshape,oddWeightFive_eval_common]
    exact he
  have h₁ := hfit 1 (by decide)
  have h₂ := hfit 2 (by decide)
  have h₃ := hfit 3 (by decide)
  rw [traceMoment_fifth_square] at h₁ h₂ h₃
  norm_num at h₁ h₂ h₃
  have he₂ : 32*a+8*b+2*c=10890 := by linear_combination h₂
  have he₃ : 243*a+27*b+3*c=60435 := by linear_combination h₃
  obtain ⟨ha,hb,hc⟩ := weight_five_recovery h₁ he₂ he₃
  change P=oddWeightFivePoly a b c at hshape
  simpa only [ha,hb,hc] using hshape

/-- In external variables of weights 1 and 3, the exponent for x^i y^j has
zero third coordinate (the T₅ variable has been set to zero). -/
def externalExponent (i j : ℕ) : Fin 3 →₀ ℕ := Finsupp.single 0 i+Finsupp.single 1 j

/-- Interface to the source's homogeneous coefficient theorem and its
identification with the independent external-time free energy. -/
structure SourceWeightFive (u : ℂ) (F : Series) where
  P : MvPolynomial (Fin 3) ℂ
  weight : P.IsWeightedHomogeneous oddWeights 5
  identityPrecision : ∀ n : ℕ, 0 < n → eval (fun _ => (n:ℂ)) P=traceMoment n [5,5]
  lowerWeights : ∀ i j, i+3*j<5 → coefficient i j F=0
  specialization : ∀ i j, i+3*j=5 → coefficient i j F =
    coeff (externalExponent i j) (aeval externalSub (C (-u^2/800)*P))

theorem source_external_weightFive {u : ℂ} {F : Series} (S : SourceWeightFive u F) :
    aeval externalSub (C (-u^2/800)*S.P) =
      C (u^2/800)*(C 180*X (0:Fin 3)^5+
        C 1800*X (0:Fin 3)^2*X (1:Fin 3)+C 825*X (2:Fin 3)) := by
  rw [identify_oddTraceMoment S.weight S.identityPrecision]
  exact signed_external_weight_five u

theorem external_linear_residual_of_source {u : ℂ} {F : Series} (S : SourceWeightFive u F) :
    coefficient 1 0 (logKdvResidual F)=9*u^2 := by
  have H := source_external_weightFive S
  have hM : C (180:ℂ)*X (0:Fin 3)^5+C 1800*X (0:Fin 3)^2*X (1:Fin 3)+C 825*X (2:Fin 3) =
      oddWeightFivePoly 180 1800 825 := by
    have h₀ : C (180:ℂ)*X (0:Fin 3)^5=monomial p1Five (180:ℂ) :=
      C_mul_X_pow_eq_monomial
    have h₁ : C (1800:ℂ)*X (0:Fin 3)^2*X (1:Fin 3)=monomial p1TwoP3 (1800:ℂ) := by
      rw [C_mul_X_pow_eq_monomial,X,monomial_mul,mul_one]
      rfl
    have h₂ : C (825:ℂ)*X (2:Fin 3)=monomial p5Once (825:ℂ) := C_mul_X_eq_monomial
    rw [h₀,h₁,h₂,oddWeightFivePoly]
  rw [hM] at H
  have hx : coefficient 5 0 F=180*u^2/800 := by
    rw [S.specialization 5 0 (by decide),H,
      show externalExponent 5 0=p1Five by simp [externalExponent,p1Five],coeff_C_mul]
    simp [oddWeightFivePoly,Ne.symm p1Five_ne_p1TwoP3,Ne.symm p1Five_ne_p5Once]
    ring
  have hxy : coefficient 2 1 F=1800*u^2/800 := by
    rw [S.specialization 2 1 (by decide),H,show externalExponent 2 1=p1TwoP3 from rfl,coeff_C_mul]
    simp [oddWeightFivePoly,p1Five_ne_p1TwoP3,Ne.symm p1TwoP3_ne_p5Once]
    ring
  rw [external_linear_residual,S.lowerWeights 2 0 (by decide),S.lowerWeights 3 0 (by decide),hx,hxy]
  ring

end

#print axioms identify_oddTraceMoment
#print axioms source_external_weightFive
#print axioms external_linear_residual_of_source

end KontsevichExternal
