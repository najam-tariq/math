import NT.DynamicalSystems.BasinCrisis.NewtonActiveNeighborhood
import NT.DynamicalSystems.BasinCrisis.NewtonSampledReality

namespace BasinCrisis

open Set
noncomputable section

namespace NewtonAdmissiblePath
variable {R T U : ℝ}

/-- Restrict an admitted analytic path without changing its physical
map, parameters, or any of its pointwise values on the smaller strip. -/
def restrict (I : NewtonAdmissiblePath R) (hT : T ≤ R) : NewtonAdmissiblePath T := by
  let k := newtonAnalyticVectorRestrict hT I.k
  have hval (z : fourierStrip T) :
      newtonLiftPath k I.μ I.ν z = newtonLiftPath I.k I.μ I.ν z := by
    unfold newtonLiftPath
    rw [CoupledNewtonData.newtonLiftEmbedding_restrict_value hT I.k z]
  refine ⟨I.ambient,k,I.μ,I.ν,?_,I.firstBound,I.secondBound,?_,?_⟩
  · intro z hz
    rw [show newtonLiftPath k I.μ I.ν z = newtonLiftPath I.k I.μ I.ν z from hval ⟨z,hz⟩]
    exact I.inTube (lt_of_lt_of_le hz hT)
  · intro z hz
    rw [show newtonLiftPath k I.μ I.ν z = newtonLiftPath I.k I.μ I.ν z from hval ⟨z,hz⟩]
    exact I.firstLe z (lt_of_lt_of_le hz hT)
  · intro z hz
    rw [show newtonLiftPath k I.μ I.ν z = newtonLiftPath I.k I.μ I.ν z from hval ⟨z,hz⟩]
    exact I.secondLe z (lt_of_lt_of_le hz hT)

theorem restrict_real {I : NewtonAdmissiblePath R} (hI : I.Real) (hT : T ≤ R) :
    (I.restrict hT).Real :=
  ⟨hI.ambient,newtonVectorReal_restrict hT hI.embedding,hI.height,hI.angle⟩

theorem restrict_conjugacyDefect (I : NewtonAdmissiblePath R) (hT : T ≤ R)
    (α : ℝ) (z : fourierStrip T) :
    let J := I.restrict hT
    newtonLiteralConjugacyDefect J.ambient J.k J.μ J.ν α z =
      newtonLiteralConjugacyDefect I.ambient I.k I.μ I.ν α z := by
  let w := stripTranslation T α z
  change I.ambient.G (newtonLiftPath (newtonAnalyticVectorRestrict hT I.k) I.μ I.ν z) -
    newtonLiftEmbedding (newtonAnalyticVectorRestrict hT I.k) (w:ℂ) = _
  simp only [newtonLiteralConjugacyDefect,newtonLiftPath,
    CoupledNewtonData.newtonLiftEmbedding_restrict_value hT I.k z,
    CoupledNewtonData.newtonLiftEmbedding_restrict_value hT I.k w]
  rfl

end NewtonAdmissiblePath

namespace CoupledNewtonData

theorem newtonLiftTangent_restrict_source {R T U : ℝ} (hT : T ≤ R) (hU : U < T)
    (k : NewtonAnalyticVector R) :
    newtonLiftTangent hU (newtonAnalyticVectorRestrict hT k) =
      newtonLiftTangent (lt_of_lt_of_le hU hT) k := by
  unfold newtonLiftTangent newtonAnalyticVectorRestrict
  simp only [newtonDerivative_restrict_source]

/-- Reset the outer path width after a step without changing the
active state on the next inner work strip. -/
theorem newtonActiveSample_restrict_source {R T U : ℝ} (hT : T ≤ R) (hU : U < T)
    (k : NewtonAnalyticVector R) (u : NewtonAnalytic U) (μ ν : ℂ) :
    newtonActiveSample hU (newtonAnalyticVectorRestrict hT k) u μ ν =
      newtonActiveSample (lt_of_lt_of_le hU hT) k u μ ν := by
  unfold newtonActiveSample
  rw [newtonLiftTangent_restrict_source]
  rfl

#print axioms newtonActiveSample_restrict_source

end CoupledNewtonData

#print axioms NewtonAdmissiblePath.restrict_conjugacyDefect
#print axioms NewtonAdmissiblePath.restrict_real

end
end BasinCrisis
