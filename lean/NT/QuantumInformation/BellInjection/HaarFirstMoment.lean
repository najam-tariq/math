import NT.QuantumInformation.BellInjection.HaarFourthMoment

open Finset Matrix MeasureTheory
open scoped Classical BigOperators Matrix
namespace FastScramblers
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

lemma complexHaarInput_oneCopy_integrable (i j : X) :
    Integrable (fun ξ : ComplexUnitSphere X =>
      outer (sphereCoordinates X ξ) (sphereCoordinates X ξ) i j) (complexHaarInput X) := by
  letI : CompactSpace (ComplexUnitSphere X) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hc : Continuous (fun ξ : ComplexUnitSphere X =>
      outer (sphereCoordinates X ξ) (sphereCoordinates X ξ) i j) :=
    (continuous_sphereCoordinate X i).mul (continuous_sphereCoordinate X j).star
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma haarFirst_eq_sum_fourth (i j : X) :
    (∫ ξ,outer (sphereCoordinates X ξ) (sphereCoordinates X ξ) i j ∂complexHaarInput X)
      = ∑ k : X,haarFourth i j k k := by
  unfold haarFourth
  rw [← integral_finset_sum _ (fun k _ => fourthMonomial_integrable i j k k)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ξ => by
    let a := sphereCoordinates X ξ
    change a i * star (a j) = ∑ k : X,(a i * star (a j))*(a k * star (a k))
    rw [← Finset.mul_sum,show (∑ k : X,a k * star (a k))=1 from sphereCoordinates_mass ξ,mul_one]

/-- The one-copy expectation is the unit-trace scalar identity.
This is the partial trace of the checked two-copy expectation. -/
theorem complexHaar_oneCopyMoment :
    matrixMean (complexHaarInput X) (fun ξ =>
      outer (sphereCoordinates X ξ) (sphereCoordinates X ξ)) =
        (Fintype.card X:ℂ)⁻¹ • (1 : Matrix X X ℂ) := by
  ext i j
  change (∫ ξ,outer (sphereCoordinates X ξ) (sphereCoordinates X ξ) i j ∂complexHaarInput X)
    = (Fintype.card X:ℂ)⁻¹*(1 : Matrix X X ℂ) i j
  rw [haarFirst_eq_sum_fourth]
  have hf (k : X) : haarFourth i j k k =
      (haarDenominator X)⁻¹ *
        ((if i=j then 1 else 0)+(if j=k ∧ i=k then 1 else 0)) := by
    have h := congrArg (fun M : Matrix (X×X) (X×X) ℂ => M (i,k) (j,k))
      (complexHaar_twoCopyMoment (X := X))
    change haarFourth i j k k = (haarDenominator X)⁻¹ *
      ((1 : Matrix (X×X) (X×X) ℂ) (i,k) (j,k)+copySwap X (i,k) (j,k)) at h
    simpa [Matrix.one_apply,copySwap,Prod.swap,eq_comm] using h
  simp_rw [hf]
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Matrix.one_apply]
  by_cases h : i=j
  · subst j
    simp only [if_true,and_self,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
    unfold haarDenominator
    have hD : (Fintype.card X:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hS : ((Fintype.card X+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    rw [← Nat.cast_one (R := ℂ),← Nat.cast_add]
    field_simp [hD,hS]
  · have h' (k : X) : ¬(j=k ∧ i=k) := fun e => h (e.2.trans e.1.symm)
    simp [h,h']

variable {A B : Type*} [Fintype A] [Fintype B]

lemma traceOutRight_matrixMean {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (M : Ω → Matrix (A×B) (A×B) ℂ)
    (hM : ∀ i j, Integrable (fun ξ => M ξ i j) μ) :
    matrixMean μ (fun ξ => traceOutRight (M ξ)) = traceOutRight (matrixMean μ M) := by
  ext i j
  change (∫ ξ,∑ k : B,M ξ (i,k) (j,k) ∂μ) = ∑ k : B,∫ ξ,M ξ (i,k) (j,k) ∂μ
  exact integral_finset_sum _ (fun k _ => hM (i,k) (j,k))

/-- The mean on the reduced actual reservoir outputs is the cut of the
maximally mixed average of the same injection. -/
theorem complexHaar_mean_cut_output (W : Matrix (A×B) X ℂ) :
    matrixMean (complexHaarInput X) (fun ξ => traceOutRight
      (outer (W *ᵥ sphereCoordinates X ξ) (W *ᵥ sphereCoordinates X ξ))) =
        traceOutRight (averageIsometryOutput W) := by
  simp_rw [outer_output]
  rw [traceOutRight_matrixMean _ _ (sandwich_entry_integrable _ _ _ _
    (complexHaarInput_oneCopy_integrable (X := X)))]
  rw [matrixMean_sandwich _ _ _ _ (complexHaarInput_oneCopy_integrable (X := X)),
    complexHaar_oneCopyMoment,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
  rfl

#print axioms complexHaar_oneCopyMoment
#print axioms complexHaar_mean_cut_output

end
end FastScramblers
