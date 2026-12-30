import NT.DynamicalSystems.BasinCrisis.NewtonConstructedConjugacy
import NT.DynamicalSystems.BasinCrisis.CoupledNewtonFreeTransfer

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

theorem newtonTopRows_restrict {T t α : ℝ} (h : t ≤ T)
    {B : CoupledNewtonData (NewtonAnalytic T)} {Λ : NewtonAnalytic T}
    {p : NewtonDirections (NewtonAnalytic T)}
    (hp : B.NewtonTopRows (newtonFast α Λ) (newtonCohomology T α) p) :
    (B.map (newtonRestrict h)).NewtonTopRows (newtonFast α (newtonRestrict h Λ))
      (newtonCohomology t α) (newtonDirectionRestrict h p) := by
  rcases hp with ⟨hf,hs,ht⟩
  have h₁ := congrArg (newtonRestrict h) hf
  have h₂ := congrArg (newtonRestrict h) hs
  have h₃ := congrArg (newtonRestrict h) ht
  simp only [map_add,map_mul,map_smul,newtonRestrict_fast,newtonRestrict_cohomology] at h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

def NewtonFrameSamples.restrict {s t : ℝ} (X : NewtonFrameSamples s) (h : t ≤ s) :
    NewtonFrameSamples t :=
  ⟨fun z => X.tangent (stripInclusion h z),fun z => X.tangent_ne (stripInclusion h z),
    fun z => X.derivative (stripInclusion h z),fun z => X.tilt (stripInclusion h z),
    fun z => X.tiltShift (stripInclusion h z),fun z => X.scaleLog (stripInclusion h z),
    fun z => X.scaleLogShift (stripInclusion h z),fun z => X.heightParameter (stripInclusion h z),
    fun z => X.angleParameter (stripInclusion h z)⟩

theorem ReadsRetainedNewtonRows.restrict {s t : ℝ} {B : CoupledNewtonData (NewtonAnalytic s)}
    {Λ : NewtonAnalytic s} {X : NewtonFrameSamples s} {E : fourierStrip s → NewtonFrameVec}
    (hRead : ReadsRetainedNewtonRows B Λ X E) (h : t ≤ s) :
    ReadsRetainedNewtonRows (B.map (newtonRestrict h)) (newtonRestrict h Λ) (X.restrict h)
      (fun z => E (stripInclusion h z)) := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · exact fun z => hRead.coeff.U (stripInclusion h z)
  · exact fun z => hRead.coeff.T (stripInclusion h z)
  · exact fun z => hRead.coeff.D (stripInclusion h z)
  · exact fun z => hRead.coeff.height (stripInclusion h z)
  · exact fun z => hRead.coeff.angle (stripInclusion h z)
  · exact fun z => hRead.fastDiagonal (stripInclusion h z)
  · exact fun z => hRead.defect (stripInclusion h z)

namespace NewtonOldState

variable {R s α T t : ℝ} {I : NewtonAdmissiblePath R} {h : s < R}

/-- At a narrower residual width keep the correction that was actually
constructed on the direction strip. Only the row coefficients and
direction evaluations are restricted. -/
def conjugacyDataAt (X : NewtonOldState I h α) (hT : T ≤ s) (ht : t ≤ T)
    (μ ν : ℝ) (p : NewtonDirections (NewtonAnalytic T)) : NewtonConjugacyData t α μ ν :=
  ⟨I.ambient.G,I.ambient.first,newtonLiftEmbedding I.k,
    newtonLiftEmbedding (X.correctedDisplacement hT p),X.samples.restrict (ht.trans hT),
    X.coefficients.map (newtonRestrict (ht.trans hT)),newtonRestrict (ht.trans hT) X.input.fastDiagonal,
    newtonDirectionRestrict ht p⟩

private theorem scaleGraph_at (X : NewtonOldState I h α) (z : fourierStrip s) :
    let N := newtonNormalBlock (X.samples.derivative z) (X.samples.tangent z) (X.samples.tangent_ne z)
    N.lam*X.samples.tilt z+N.b =
      X.samples.tiltShift z*(N.a+N.c*X.samples.tilt z) := by
  have hq := (slow_graph_triangularization X.slowFrame.large X.slowFrame.near X.slowFrame.small
    X.slowFrame.graph z).1
  let N := stripNormalAt X.slowFrame.N.stripValues z
  change N.lam*(X.slowFrame.P.val z)+N.b =
    X.slowFrame.P.val (stripTranslation s α z)*(N.a+N.c*X.slowFrame.P.val z) at hq
  dsimp only [N] at hq
  rw [X.normal_eval z] at hq
  exact hq

private theorem coupledFrame_congr_tangent {a b : NewtonFrameVec} (e : a = b)
    (ha : a.1 ≠ 0) (hb : b.1 ≠ 0) (P u : ℂ) :
    newtonCoupledFrame a ha P u = newtonCoupledFrame b hb P u := by
  subst b
  rfl

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 3000 in
theorem conjugacyDataAt_reads (X : NewtonOldState I h α) (hT : T ≤ s) (ht : t ≤ T)
    {μ ν : ℝ} (hμ : I.μ = (μ:ℂ)) (hν : I.ν = (ν:ℂ)) (p : NewtonDirections (NewtonAnalytic T)) :
    NewtonConjugacyReads (X.conjugacyDataAt hT ht μ ν p) := by
  let J := X.conjugacyDataAt hT ht μ ν p
  let ψ := stripInclusion (ht.trans hT)
  have hu (z : ℂ) : J.bareOld z = newtonLiftPath I.k I.μ I.ν z := by
    change (newtonLiftEmbedding I.k z,(μ:ℂ),(ν:ℂ)) = _
    rw [hμ,hν]
    rfl
  have he (z : ℂ) : J.oldDefect z = newtonLiteralConjugacyDefect I.ambient I.k I.μ I.ν α z := by
    change I.ambient.G (J.bareOld z)-newtonLiftEmbedding I.k (z+(α:ℂ)) = _
    rw [hu]
    rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change ReadsRetainedNewtonRows J.coeff J.fast J.samples (fun z => J.oldDefect z)
    simp only [he]
    exact X.reads.restrict (ht.trans hT)
  · intro z
    change _ = (newtonStatePartial (I.ambient.first (J.bareOld z))).toLinearMap
    rw [hu]
    rfl
  · intro z
    change _ = newtonHeightParameterColumn (I.ambient.first (J.bareOld z))
    rw [hu]
    rfl
  · intro z
    change _ = newtonAngleParameterColumn (I.ambient.first (J.bareOld z))
    rw [hu]
    rfl
  · exact fun z => newtonSampledColumns_tangent I h α (ψ z)
  · exact fun _ => rfl
  · exact fun _ => rfl
  · exact fun z => X.scaleGraph_at (ψ z)
  · intro z
    change ‖newtonFrameSlowMultiplier (X.samples.derivative (ψ z)) (X.samples.tangent (ψ z))
      (X.samples.tangent_ne (ψ z)) (X.samples.tilt (ψ z))-1‖ ≤ _
    rw [← X.oldMultiplier_eval]
    exact X.slowFrame.slowNear _
  · intro z
    let w := stripInclusion ht z
    have htEq := X.tangent_unshift_eval (ψ z)
    have htne : (newtonVectorEval
        (newtonAnalyticVectorRestrict hT (newtonLiftTangent h I.k)) w).1 ≠ 0 := by
      change (newtonVectorEval (newtonLiftTangent h I.k) (ψ z)).1 ≠ 0
      rw [← htEq]
      exact X.samples.tangent_ne _
    change newtonLiftEmbedding (X.correctedDisplacement hT p) (w:ℂ) =
      newtonLiftEmbedding I.k w + J.currentFrame z (newtonDirectionAt J.p z)
    unfold correctedDisplacement
    rw [newtonLiftEmbedding_add_periodic,newtonLiftEmbedding_restrict_value,X.correctionVector_frame hT p w htne]
    have hframe :
        newtonCoupledFrame (newtonVectorEval (newtonLiftTangent h I.k) (ψ z)) htne
          (X.slowFrame.P.val (ψ z)) (X.scaleLog.val (ψ z))
          (newtonDirectionAt p w) = J.currentFrame z (newtonDirectionAt J.p z) := by
      have hM := coupledFrame_congr_tangent htEq.symm htne
        (X.samples.tangent_ne (stripTranslation s (-α) (ψ z)))
        (X.slowFrame.P.val (ψ z)) (X.scaleLog.val (ψ z))
      exact congrArg (fun frame : NewtonFrameVec ≃ₗ[ℂ] NewtonFrameVec => frame (newtonDirectionAt p w)) hM
    exact congrArg (newtonLiftEmbedding I.k w + ·) hframe

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 3000 in
theorem conjugacyDataAt_top (X : NewtonOldState I h α) (hT : T ≤ s) (ht : t ≤ T)
    (μ ν : ℝ) {p : NewtonDirections (NewtonAnalytic T)}
    (hp : (X.coefficients.map (newtonRestrict hT)).NewtonTopRows
      (newtonFast α (newtonRestrict hT X.input.fastDiagonal)) (newtonCohomology T α) p) :
    let J := X.conjugacyDataAt hT ht μ ν p
    J.coeff.NewtonTopRows (newtonFast α J.fast) (newtonCohomology t α) J.p :=
  newtonTopRows_restrict (B:=X.coefficients.map (newtonRestrict hT))
    (Λ:=newtonRestrict hT X.input.fastDiagonal) (p:=p) ht hp

#print axioms conjugacyDataAt_reads
#print axioms conjugacyDataAt_top

end NewtonOldState

#print axioms newtonTopRows_restrict

end
end CoupledNewtonData
end BasinCrisis
