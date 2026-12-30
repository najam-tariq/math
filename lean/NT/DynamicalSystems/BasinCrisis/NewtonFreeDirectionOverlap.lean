import NT.DynamicalSystems.BasinCrisis.CoupledNewtonFreeTransfer

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- The two normalized cohomology solves defining a free direction.
The inhomogeneous slow response does not enter its free tangent datum. -/
structure NewtonFreeOverlapSolution {R V T α : ℝ}
    (B : CoupledNewtonData (NewtonAnalytic R))
    (S : NewtonSlowReduction (NewtonAnalytic R)) (hVR : V ≤ R) (hTV : T ≤ V)
    (hT : 0 < T) where
  slow : NewtonAnalytic V
  tangent : NewtonAnalytic T
  slowMean : newtonMean (hT.trans_le hTV) slow = 0
  slowEq : newtonCohomology V α slow = newtonRestrict hVR S.slowv
  tangentMean : newtonMean hT tangent = 0
  tangentEq : newtonCohomology T α tangent = newtonRestrict hTV
    (((B.map (newtonRestrict hVR)).reduceTangent (newtonMean (hT.trans_le hTV))
      (mapSlow (newtonRestrict hVR) S) 0 slow).tangentq)

namespace NewtonFreeOverlapSolution

variable {R V T α : ℝ} {B : CoupledNewtonData (NewtonAnalytic R)}
    {S : NewtonSlowReduction (NewtonAnalytic R)} {hVR : V ≤ R} {hTV : T ≤ V} {hT : 0 < T}

def reduction (F : NewtonFreeOverlapSolution (α:=α) B S hVR hTV hT) :
    NewtonTangentReduction (NewtonAnalytic V) :=
  (B.map (newtonRestrict hVR)).reduceTangent (newtonMean (hT.trans_le hTV))
    (mapSlow (newtonRestrict hVR) S) 0 F.slow

def direction (F : NewtonFreeOverlapSolution (α:=α) B S hVR hTV hT) :
    NewtonDirections (NewtonAnalytic T) :=
  directionq (mapSlow (newtonRestrict (hTV.trans hVR)) S)
    (mapTangent (newtonRestrict hTV) F.reduction) (newtonRestrict hTV F.slow) F.tangent

theorem restrict_slow_mean {U : ℝ} (hU : 0 < U) (hUV : U ≤ V)
    (F : NewtonFreeOverlapSolution (α:=α) B S hVR hTV hT) :
    newtonMean hU (newtonRestrict hUV F.slow) = 0 := by
  rw [newtonRestrict_mean hUV hU (hT.trans_le hTV),F.slowMean]

theorem restrict_slow_eq {U : ℝ} (hUV : U ≤ V)
    (F : NewtonFreeOverlapSolution (α:=α) B S hVR hTV hT) :
    newtonCohomology U α (newtonRestrict hUV F.slow) =
      newtonRestrict (hUV.trans hVR) S.slowv := by
  rw [← newtonRestrict_cohomology,F.slowEq]
  rfl

theorem restrict_tangent_mean {U : ℝ} (hU : 0 < U) (hUT : U ≤ T)
    (F : NewtonFreeOverlapSolution (α:=α) B S hVR hTV hT) :
    newtonMean hU (newtonRestrict hUT F.tangent) = 0 := by
  rw [newtonRestrict_mean hUT hU hT,F.tangentMean]

private theorem restrict_reduction {U : ℝ} (hU : 0 < U) (hUV : U ≤ V)
    (F : NewtonFreeOverlapSolution (α:=α) B S hVR hTV hT) :
    mapTangent (newtonRestrict hUV) F.reduction =
      (B.map (newtonRestrict (hUV.trans hVR))).reduceTangent (newtonMean hU)
        (mapSlow (newtonRestrict (hUV.trans hVR)) S) 0 (newtonRestrict hUV F.slow) := by
  have hr := map_tangent_reduction (newtonRestrict hUV) (B.map (newtonRestrict hVR))
    (newtonMean (hT.trans_le hTV)) (newtonMean hU) (fun _ => newtonRestrict_mean hUV hU _ _)
    (mapSlow (newtonRestrict hVR) S) (0:NewtonAnalytic V) F.slow
  rw [map_zero] at hr
  exact hr.symm

theorem restrict_tangent_eq {U : ℝ} (hU : 0 < U) (hUT : U ≤ T)
    (F : NewtonFreeOverlapSolution (α:=α) B S hVR hTV hT) :
    newtonCohomology U α (newtonRestrict hUT F.tangent) =
      ((B.map (newtonRestrict ((hUT.trans hTV).trans hVR))).reduceTangent (newtonMean hU)
        (mapSlow (newtonRestrict ((hUT.trans hTV).trans hVR)) S) 0
        (newtonRestrict (hUT.trans hTV) F.slow)).tangentq := by
  rw [← newtonRestrict_cohomology,F.tangentEq]
  exact congrArg NewtonTangentReduction.tangentq (F.restrict_reduction hU (hUT.trans hTV))

/-- Two fixed or active free directions agree on their common
comparison strip, regardless of which of their work widths is larger. -/
theorem direction_on_overlap {U V' T' γ τ : ℝ} {hV'R : V' ≤ R} {hT'V' : T' ≤ V'} {hT' : 0 < T'}
    (F : NewtonFreeOverlapSolution (α:=α) B S hVR hTV hT)
    (G : NewtonFreeOverlapSolution (α:=α) B S hV'R hT'V' hT')
    (hU : 0 < U) (hUT : U ≤ T) (hUT' : U ≤ T') (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) :
    newtonDirectionRestrict hUT F.direction = newtonDirectionRestrict hUT' G.direction := by
  let hUV := hUT.trans hTV
  let hUV' := hUT'.trans hT'V'
  have hy : newtonRestrict hUV F.slow = newtonRestrict hUV' G.slow := by
    apply newton_cohomology_normalized_unique hU hγ hα
    · rw [F.restrict_slow_eq hUV,G.restrict_slow_eq hUV']
    · rw [F.restrict_slow_mean hU hUV,G.restrict_slow_mean hU hUV']
  have ht : newtonRestrict hUT F.tangent = newtonRestrict hUT' G.tangent := by
    apply newton_cohomology_normalized_unique hU hγ hα
    · rw [F.restrict_tangent_eq hU hUT,G.restrict_tangent_eq hU hUT',hy]
    · rw [F.restrict_tangent_mean hU hUT,G.restrict_tangent_mean hU hUT']
  unfold direction
  rw [directionq_restrict,directionq_restrict]
  change directionq (mapSlow (newtonRestrict (hUV.trans hVR)) S)
    (mapTangent (newtonRestrict hUV) F.reduction) (newtonRestrict hUV F.slow) (newtonRestrict hUT F.tangent) =
    directionq (mapSlow (newtonRestrict (hUV'.trans hV'R)) S)
      (mapTangent (newtonRestrict hUV') G.reduction) (newtonRestrict hUV' G.slow) (newtonRestrict hUT' G.tangent)
  rw [F.restrict_reduction hU hUV,G.restrict_reduction hU hUV',hy,ht]

#print axioms direction_on_overlap

end NewtonFreeOverlapSolution
end
end CoupledNewtonData
end BasinCrisis
