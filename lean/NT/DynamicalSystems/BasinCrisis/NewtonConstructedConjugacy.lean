import NT.DynamicalSystems.BasinCrisis.NewtonSampledUpdate
import NT.DynamicalSystems.BasinCrisis.NewtonUniformConjugacy

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

namespace NewtonOldState

variable {R s α : ℝ} {I : NewtonAdmissiblePath R} {h : s < R}

theorem tangent_unshift_eval (X : NewtonOldState I h α) (z : fourierStrip s) :
    X.samples.tangent (stripTranslation s (-α) z) = newtonVectorEval (newtonLiftTangent h I.k) z := by
  change newtonVectorEval (newtonVectorShift s α (newtonLiftTangent h I.k))
    (stripTranslation s (-α) z) = _
  rw [newtonVectorShift_eval]
  have he : stripTranslation s α (stripTranslation s (-α) z) = z := by
    apply Subtype.ext
    change (z:ℂ)+((-α:ℝ):ℂ)+(α:ℂ) = (z:ℂ)
    rw [Complex.ofReal_neg]
    ring
  rw [he]

/-- The normal block of the sampled ambient derivative is exactly the
analytic normal block fed to the slow graph solve. -/
theorem normal_eval (X : NewtonOldState I h α) (z : fourierStrip s) :
    stripNormalAt X.slowFrame.N.stripValues z =
      newtonNormalBlock (X.samples.derivative z) (X.samples.tangent z) (X.samples.tangent_ne z) := by
  let Y := X.input
  have hk : Y.k.val z = (Y.raw.tangent.1.val z)⁻¹ := newtonAnalyticReciprocal_apply _ _ _ _
  have ht : Y.raw.tangent.1.val z ≠ 0 := X.raw.tangent_nonzero X.tangentLower z
  have hf : newtonVectorEval Y.fastRead z = X.samples.fastColumn z := by
    unfold NewtonCoefficientInput.fastRead
    rw [newtonBaseReadAnalytic_eval _ _ _ _ ht hk]
    have hu : newtonVectorEval Y.raw.fast z = X.samples.derivative z newtonFastUnit :=
      I.sampleFirst_eval h.le ambientFastDirection z
    rw [hu]
    rfl
  have hg : newtonVectorEval Y.slowRead z = X.samples.slowColumn z := by
    unfold NewtonCoefficientInput.slowRead
    rw [newtonBaseReadAnalytic_eval _ _ _ _ ht hk]
    have hu : newtonVectorEval Y.raw.slow z = X.samples.derivative z newtonSlowUnit :=
      I.sampleFirst_eval h.le ambientSlowDirection z
    rw [hu]
    rfl
  change (⟨Y.fastRead.2.1.val z,Y.slowRead.2.1.val z,Y.fastRead.2.2.val z,Y.slowRead.2.2.val z⟩ :
    NormalBlock ℂ) = ⟨(X.samples.fastColumn z).2.1,(X.samples.slowColumn z).2.1,
      (X.samples.fastColumn z).2.2,(X.samples.slowColumn z).2.2⟩
  rw [show Y.fastRead.2.1.val z=(X.samples.fastColumn z).2.1 from
        congrArg (fun u : NewtonFrameVec => u.2.1) hf,
    show Y.slowRead.2.1.val z=(X.samples.slowColumn z).2.1 from
        congrArg (fun u : NewtonFrameVec => u.2.1) hg,
    show Y.fastRead.2.2.val z=(X.samples.fastColumn z).2.2 from
        congrArg (fun u : NewtonFrameVec => u.2.2) hf,
    show Y.slowRead.2.2.val z=(X.samples.slowColumn z).2.2 from
        congrArg (fun u : NewtonFrameVec => u.2.2) hg]

/-- Construct the old and updated ambient conjugacy data from the
sampled state. The updated embedding is the lifted periodic
correction, and all coefficient reads use the same ambient map. -/
def conjugacyData (X : NewtonOldState I h α) (μ ν : ℝ)
    (p : NewtonDirections (NewtonAnalytic s)) : NewtonConjugacyData s α μ ν :=
  ⟨I.ambient.G,I.ambient.first,newtonLiftEmbedding I.k,
    newtonLiftEmbedding (X.correctedDisplacement (le_refl s) p),
    X.samples,X.coefficients,X.input.fastDiagonal,p⟩

set_option maxHeartbeats 1400000 in
theorem conjugacyData_reads (X : NewtonOldState I h α) {μ ν : ℝ}
    (hμ : I.μ = (μ:ℂ)) (hν : I.ν = (ν:ℂ))
    (p : NewtonDirections (NewtonAnalytic s)) :
    NewtonConjugacyReads (X.conjugacyData μ ν p) := by
  let J := X.conjugacyData μ ν p
  have hu (z : ℂ) : J.bareOld z = newtonLiftPath I.k I.μ I.ν z := by
    change (newtonLiftEmbedding I.k z,(μ:ℂ),(ν:ℂ)) = _
    rw [hμ,hν]
    rfl
  have hE (z : ℂ) : J.oldDefect z = newtonLiteralConjugacyDefect I.ambient I.k I.μ I.ν α z := by
    change I.ambient.G (J.bareOld z)-newtonLiftEmbedding I.k (z+(α:ℂ)) = _
    rw [hu]
    rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change ReadsRetainedNewtonRows X.coefficients X.input.fastDiagonal X.samples (fun z => J.oldDefect z)
    simp only [hE]
    exact X.reads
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
  · exact newtonSampledColumns_tangent I h α
  · intro z
    rfl
  · intro z
    rfl
  · intro z
    have hq := (slow_graph_triangularization X.slowFrame.large X.slowFrame.near X.slowFrame.small
      X.slowFrame.graph z).1
    let N := stripNormalAt X.slowFrame.N.stripValues z
    change N.lam*(X.slowFrame.P.val z)+N.b =
      X.slowFrame.P.val (stripTranslation s α z)*(N.a+N.c*X.slowFrame.P.val z) at hq
    dsimp only [N] at hq
    rw [X.normal_eval z] at hq
    exact hq
  · intro z
    change ‖newtonFrameSlowMultiplier (X.samples.derivative z) (X.samples.tangent z)
      (X.samples.tangent_ne z) (X.samples.tilt z)-1‖ ≤ _
    rw [← X.oldMultiplier_eval]
    exact X.slowFrame.slowNear z
  · intro z
    change newtonLiftEmbedding (X.correctedDisplacement (le_refl s) p) z =
      newtonLiftEmbedding I.k z + J.currentFrame z (newtonDirectionAt p z)
    unfold correctedDisplacement
    rw [newtonLiftEmbedding_add_periodic,newtonLiftEmbedding_restrict_value]
    let w := stripTranslation s (-α) z
    have ht := X.samples.tangent_ne w
    have ht' : (newtonVectorEval (newtonAnalyticVectorRestrict (le_refl s)
        (newtonLiftTangent h I.k)) z).1 ≠ 0 := by
      change (newtonVectorEval (newtonLiftTangent h I.k) z).1 ≠ 0
      rw [← X.tangent_unshift_eval]
      exact ht
    have hf := X.correctionVector_frame (le_refl s) p z ht'
    congr 1
    rw [hf]
    change newtonCoupledFrame (newtonVectorEval (newtonLiftTangent h I.k) z) ht'
        (X.slowFrame.P.val z) (X.scaleLog.val z) (newtonDirectionAt p z) =
      newtonCoupledFrame (X.samples.tangent w) ht
        (X.slowFrame.P.val z) (X.scaleLog.val z) (newtonDirectionAt p z)
    -- Use congruence in the vector-valued dependent frame constructor.
    have he := X.tangent_unshift_eval z
    have he' : (⟨X.samples.tangent w,ht⟩ : {v : NewtonFrameVec // v.1 ≠ 0}) =
        ⟨newtonVectorEval (newtonLiftTangent h I.k) z,ht'⟩ := Subtype.ext he
    exact (congrArg (fun t : {v : NewtonFrameVec // v.1 ≠ 0} =>
      newtonCoupledFrame t.val t.property (X.slowFrame.P.val z) (X.scaleLog.val z)
        (newtonDirectionAt p z)) he').symm

#print axioms tangent_unshift_eval
#print axioms normal_eval
#print axioms conjugacyData_reads

end NewtonOldState
end
end CoupledNewtonData
end BasinCrisis
