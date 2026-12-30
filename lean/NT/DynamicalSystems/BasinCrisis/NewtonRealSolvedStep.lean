import NT.DynamicalSystems.BasinCrisis.NewtonAssembledReality

namespace BasinCrisis
namespace CoupledNewtonData

open Set Metric
open scoped ComplexConjugate
noncomputable section

theorem NewtonRealCoefficients.restrict {R s : ℝ} {B : CoupledNewtonData (NewtonAnalytic R)}
    (hB : NewtonRealCoefficients B) (hs : s ≤ R) :
    NewtonRealCoefficients (B.map (newtonRestrict hs)) :=
  ⟨newtonStripReal_restrict hs hB.U,newtonStripReal_restrict hs hB.T,newtonStripReal_restrict hs hB.D,
    newtonStripReal_restrict hs hB.fm,newtonStripReal_restrict hs hB.fv,newtonStripReal_restrict hs hB.sm,
    newtonStripReal_restrict hs hB.sv,newtonStripReal_restrict hs hB.tm,newtonStripReal_restrict hs hB.tv,
    newtonStripReal_restrict hs hB.fastRhs,newtonStripReal_restrict hs hB.slowRhs,
    newtonStripReal_restrict hs hB.tangentRhs⟩

namespace NewtonOldState

variable {R s α T H S : ℝ} {I : NewtonAdmissiblePath R} {h : s < R}

/-- A solution of the actual sampled four rows can be made real
without changing the size estimates of the complex solver. -/
theorem realSolvedRows (X : NewtonOldState I h α) (hI : I.Real) (hlog : NewtonStripReal X.scaleLog)
    (hT : T ≤ s) (hH : H ≤ s) (hHT : H < T) (hS : 0 < S) (hSH : S ≤ H)
    (p : NewtonDirections (NewtonAnalytic T)) (η : NewtonAnalytic S)
    (htop : (X.coefficients.map (newtonRestrict hT)).NewtonTopRows
      (newtonFast α (newtonRestrict hT X.input.fastDiagonal)) (newtonCohomology T α) p)
    (hmean : newtonMean hS η = 0)
    (hscale : newtonCohomology S α η +
      newtonRestrict hSH ((X.logInputs hT hH).response hHT p) =
      newtonRestrict (hSH.trans hH) X.coefficients.heightRhs) :
    let pr := newtonRealDirection p
    let ηr := newtonRealAverage η
    NewtonDirectionReal pr ∧ NewtonStripReal ηr ∧
      (X.coefficients.map (newtonRestrict hT)).NewtonTopRows
        (newtonFast α (newtonRestrict hT X.input.fastDiagonal)) (newtonCohomology T α) pr ∧
      newtonMean hS ηr = 0 ∧
      newtonCohomology S α ηr + newtonRestrict hSH ((X.logInputs hT hH).response hHT pr) =
        newtonRestrict (hSH.trans hH) X.coefficients.heightRhs ∧
      newtonDirectionSize pr ≤ newtonDirectionSize p ∧ ‖ηr.val‖ ≤ ‖η.val‖ := by
  obtain ⟨hB,hΛ,hg⟩ := X.rows_real hI hlog
  exact newton_real_correction hS hSH (hB.restrict hT) (newtonStripReal_restrict hT hΛ)
    ((X.logInputs hT hH).response hHT) (X.logResponse_reflect hI hlog hT hH hHT)
    (newtonStripReal_restrict hH hg) p η htop hmean hscale

set_option maxHeartbeats 1000000 in
/-- The same quantitative budget now gives real directions for the
physical solve. The work strips and the pivot bounds are unchanged. -/
theorem realCorrection_of_budget (X : NewtonOldState I h α) (hI : I.Real)
    (hlog : NewtonStripReal X.scaleLog) (hT : T ≤ s) (hH : H ≤ s) (hHT : H < T)
    {γ τ K E : ℝ} (hS : 0 < S) (hSH : S < H) (hδ : H-S ≤ 1)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ)
    {n : ℕ} (hn : τ ≤ n) (hK : 2 ≤ K) (hE : 0 ≤ E) (hGap : newtonGapCost H S n γ ≤ K)
    (p0 pq : NewtonDirections (NewtonAnalytic T))
    (htop : ∀ q : ℂ, (X.coefficients.map (newtonRestrict hT)).NewtonTopRows
      (newtonFast α (newtonRestrict hT X.input.fastDiagonal)) (newtonCohomology T α) (p0+q • pq))
    (hp0 : newtonDirectionSize p0 ≤ K^26*E) (hpq : newtonDirectionSize pq ≤ K^16)
    (hJ : ∀ p, ‖((X.logInputs hT hH).response hHT p).val‖ ≤ K*newtonDirectionSize p)
    (hg : ‖(newtonRestrict hH X.coefficients.heightRhs).val‖ ≤ E)
    (hPivot : K⁻¹ ≤ ‖newtonMean (hS.trans hSH) ((X.logInputs hT hH).response hHT pq)‖) :
    ∃ (p : NewtonDirections (NewtonAnalytic T)) (η : NewtonAnalytic S),
      NewtonDirectionReal p ∧ NewtonStripReal η ∧
      (X.coefficients.map (newtonRestrict hT)).NewtonTopRows
        (newtonFast α (newtonRestrict hT X.input.fastDiagonal)) (newtonCohomology T α) p ∧
      newtonMean hS η = 0 ∧
      newtonCohomology S α η + newtonRestrict hSH.le ((X.logInputs hT hH).response hHT p) =
        newtonRestrict (hSH.le.trans hH) X.coefficients.heightRhs ∧
      newtonDirectionSize p ≤ K^46*E ∧ ‖η.val‖ ≤ K^48*E := by
  obtain ⟨q,η,ht,hm,hs,_,hp,hη⟩ := analytic_coupled_newton_finish_budget
    hS hSH hδ hγ hα hn hK hE hGap _ _ p0 pq htop hp0 hpq _ hJ _ hg hPivot
  have hr := X.realSolvedRows hI hlog hT hH hHT hS hSH.le (p0+q • pq) η ht hm hs
  exact ⟨newtonRealDirection (p0+q • pq),newtonRealAverage η,
    hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2.1,
    hr.2.2.2.2.2.1.trans hp,hr.2.2.2.2.2.2.trans hη⟩

/-- The canonical corrected admissible path is real with the same
ambient tube and derivative bounds already used in its construction. -/
theorem correctedAdmissiblePath_real (X : NewtonOldState I h α) (hI : I.Real)
    (hlog : NewtonStripReal X.scaleLog) (hT : T ≤ s)
    {p : NewtonDirections (NewtonAnalytic T)} (hp : NewtonDirectionReal p) {r C₁ C₂ : ℝ}
    (hball : ∀ z : fourierStrip T, closedBall (newtonLiftPath I.k I.μ I.ν z) r ⊆ I.ambient.tube)
    (hinc : ∀ z : fourierStrip T,
      ‖((newtonVectorEval (X.correctionVector hT p) z,p.2.2.2.1,p.2.2.2.2):NewtonParameterizedState)‖ ≤ r)
    (hD : ∀ u ∈ I.ambient.tube, ‖I.ambient.first u‖ ≤ C₁)
    (hJ : ∀ u ∈ I.ambient.tube, ‖I.ambient.second u‖ ≤ C₂) :
    (X.correctedAdmissiblePath hT p hball hinc hD hJ).Real := by
  have hm : conj p.2.2.2.1 = p.2.2.2.1 :=
    congrArg (fun q : NewtonDirections (NewtonAnalytic T) => q.2.2.2.1) hp
  have hv : conj p.2.2.2.2 = p.2.2.2.2 :=
    congrArg (fun q : NewtonDirections (NewtonAnalytic T) => q.2.2.2.2) hp
  refine ⟨hI.ambient,?_,?_,?_⟩
  · exact newtonVectorReal_add (newtonVectorReal_restrict (hT.trans h.le) hI.embedding)
      (newtonEmbeddingDirection_real (newtonVectorReal_restrict hT (newtonLiftTangent_real h hI.embedding))
        (newtonStripReal_restrict hT (X.slowFrame.slope_real (X.slowFrame_real hI)))
        (newtonStripReal_restrict hT (newtonStripReal_exp hlog)) hp)
  · change conj (I.μ+p.2.2.2.1) = I.μ+p.2.2.2.1
    rw [map_add,hI.height,hm]
  · change conj (I.ν+p.2.2.2.2) = I.ν+p.2.2.2.2
    rw [map_add,hI.angle,hv]

#print axioms realSolvedRows
#print axioms realCorrection_of_budget
#print axioms correctedAdmissiblePath_real

end NewtonOldState
end
end CoupledNewtonData
end BasinCrisis
