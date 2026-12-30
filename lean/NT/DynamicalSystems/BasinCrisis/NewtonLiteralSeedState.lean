import NT.DynamicalSystems.BasinCrisis.NewtonLiteralTubeData

namespace BasinCrisis
namespace CoupledNewtonData

open Set Metric
open scoped ComplexConjugate
noncomputable section

theorem newtonLiftEmbedding_zero (R : ℝ) (z : ℂ) :
    newtonLiftEmbedding (0:NewtonAnalyticVector R) z = newtonReferenceCircle z := by
  classical
  have he : stripExtend (0:StripFunction R) z = 0 := by
    by_cases hz : z ∈ fourierStrip R
    · rw [stripExtend_apply _ hz]
      rfl
    · simp [stripExtend,hz]
  change (z+stripExtend (0:StripFunction R) z,stripExtend (0:StripFunction R) z,
    stripExtend (0:StripFunction R) z) = (z,0,0)
  rw [he,add_zero]

/-- Initialize the exact reference embedding in the actual perturbed
ambient tube. Only the value and jet of the ambient map are perturbed. -/
def newtonLiteralSeedPath {R a α r C : ℝ} (A : NewtonDeckAmbient)
    (jets : NewtonUniformSeedJets A a α r C) (hRa : R ≤ a) : NewtonAdmissiblePath R := by
  have he (z : ℂ) : newtonLiftPath (0:NewtonAnalyticVector R) 0 (α:ℂ) z = newtonSeedInput α z := by
    unfold newtonLiftPath newtonSeedInput
    rw [newtonLiftEmbedding_zero]
  refine ⟨A,0,0,(α:ℂ),?_,C,C,?_,?_⟩
  · intro z hz
    rw [he]
    exact jets.tube z (hz.le.trans hRa) (mem_closedBall_self jets.radius)
  · intro z hz
    rw [he]
    exact jets.first z (hz.le.trans hRa) _ (mem_closedBall_self jets.radius)
  · intro z hz
    rw [he]
    exact jets.second z (hz.le.trans hRa) _ (mem_closedBall_self jets.radius)

theorem newtonLiteralSeedPath_real {R a α r C : ℝ} {A : NewtonDeckAmbient}
    (hA : NewtonAmbientReal A) (jets : NewtonUniformSeedJets A a α r C) (hRa : R ≤ a) :
    (newtonLiteralSeedPath A jets hRa).Real :=
  ⟨hA,⟨newtonReflect_zero R,newtonReflect_zero R,newtonReflect_zero R⟩,map_zero _,Complex.conj_ofReal α⟩

private theorem seed_normBlock_tangent_eq (A : NewtonFrameVec →ₗ[ℂ] NewtonFrameVec)
    {t : NewtonFrameVec} (h : t = newtonTangentUnit) (ht : t.1 ≠ 0) :
    newtonNormalBlock A t ht = newtonNormalBlock A newtonTangentUnit newtonSeedTangentNonzero := by
  subst t
  rfl

set_option maxHeartbeats 1850000 in
set_option maxRecDepth 3500 in
/-- The initial analytic state is literal and real. Its defect
budget comes from the original reference value and jet comparison,
and the slow graph used for the initial logarithmic norm is exactly
the graph chosen by the later solver. -/
theorem literal_seed_old_state {R s a α L δ ε r C σ σ₂ ρ D η : ℝ}
    (A : NewtonDeckAmbient) (hA : NewtonAmbientReal A)
    (B : NewtonLiteralTubeData A a α L δ ε r C σ σ₂ ρ D)
    (hRa : R ≤ a) (h : s < R) (hL : 3 ≤ L) (hσ : 0 ≤ σ) (hσ₁ : σ ≤ 1/8) (hσρ : σ ≤ ρ)
    (hValue : ∀ z ∈ fourierStrip R, ‖A.G (newtonSeedInput α z) -
      complexLiteralReference L δ ε η (newtonSeedInput α z)‖ ≤ σ) :
    let I := newtonLiteralSeedPath A B.jets hRa
    ∃ X : NewtonOldState I h α, X.L = L ∧ X.scaleLog = 0 ∧ I.Real ∧ NewtonStripReal X.scaleLog ∧
      newtonActiveSample h I.k X.scaleLog I.μ I.ν = newtonActiveSeed s α ∧
      (∀ z ∈ fourierStrip R, ‖newtonLiteralConjugacyDefect I.ambient I.k I.μ I.ν α z‖ ≤ σ) ∧
      ‖(newtonSampleScaleDefect X.slowFrame X.scaleLog).val‖ ≤ 2*σ := by
  let I := newtonLiteralSeedPath A B.jets hRa
  have hSeed : newtonActiveSample h I.k 0 I.μ I.ν = newtonActiveSeed s α :=
    newtonActiveSample_seed h α
  have hdist : dist (newtonActiveSample h I.k 0 I.μ I.ν) (newtonActiveSeed s α) ≤ 0 := by rw [hSeed,dist_self]
  have hNearData := NewtonLiteralFrameNeighborhood.of_active_distance (I:=I) (h:=h)
    (B.jets.seedTube B.first) (h.le.trans hRa) B.jets.radius B.radius_nonneg B.radius_nonneg
    B.radius_small (by simpa using hσρ) (0:NewtonAnalytic s) hdist B.shear
  have hD (z : ℂ) (hz : z ∈ fourierStrip R) :
      ‖newtonLiteralConjugacyDefect I.ambient I.k I.μ I.ν α z‖ ≤ σ := by
    change ‖A.G (newtonLiftPath (0:NewtonAnalyticVector R) 0 (α:ℂ) z) -
      newtonLiftEmbedding (0:NewtonAnalyticVector R) (z+(α:ℂ))‖ ≤ _
    rw [newtonLiftPath,newtonLiftEmbedding_zero,newtonLiftEmbedding_zero]
    have e := hValue z hz
    rw [newtonSeedInput,complexLiteralReference_carries_circle] at e
    exact e
  let X := NewtonOldState.ofLiteralNeighborhood hNearData.1 hL 0 σ hD
  refine ⟨X,rfl,rfl,newtonLiteralSeedPath_real hA B.jets hRa,newtonReflect_zero s,hSeed,hD,?_⟩
  let N := X.slowFrame.N.stripValues
  have hNh : HolomorphicStripNormal N :=
    ⟨X.slowFrame.N.lam.property.1,X.slowFrame.N.b.property.1,
      X.slowFrame.N.c.property.1,X.slowFrame.N.a.property.1⟩
  have hRead (z : fourierStrip s) :
      stripNormalAt N z =
        newtonNormalBlock (newtonStatePartial (fderiv ℂ A.G (newtonSeedInput α z))).toLinearMap
          newtonTangentUnit newtonSeedTangentNonzero := by
    have tEq : X.samples.tangent z = newtonTangentUnit := by
      have ht := congrArg (fun q : NewtonLimitState s => q.2.1 (stripTranslation s α z)) hSeed
      exact ht
    have dEq : X.samples.derivative z =
        (newtonStatePartial (fderiv ℂ A.G (newtonSeedInput α z))).toLinearMap := by
      change (newtonStatePartial (fderiv ℂ A.G
        (newtonLiftPath (0:NewtonAnalyticVector R) 0 (α:ℂ) z))).toLinearMap = _
      rw [newtonLiftPath,newtonLiftEmbedding_zero]
      rfl
    have e := X.normal_eval z
    rw [dEq] at e
    exact e.trans (seed_normBlock_tangent_eq _ tEq _)
  have hσR (z : fourierStrip s) : ‖fderiv ℂ A.G (newtonSeedInput α z) -
      complexReferenceAxisJet L δ ε z 0‖ ≤ σ :=
    B.first z (lt_of_lt_of_le z.property (h.le.trans hRa))
  obtain ⟨P,hP,_,hPh,hPg,_,hLog⟩ := perturbed_seed_two_residuals hL hσ hσ₁ A.G
    (fun z => hValue z (lt_trans z.property h)) hσR N hNh hRead
  obtain ⟨q,_,huniq⟩ := holomorphic_slow_graph α N hL X.slowFrame.near hNh
  have he : P = X.slowFrame.P.val := (huniq P ⟨hP,hPh,hPg⟩).trans
    (huniq X.slowFrame.P.val ⟨X.slowFrame.small,X.slowFrame.P.property.1,X.slowFrame.graph⟩).symm
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro z
  rw [newtonSampleScaleDefect_eval]
  have hzero : X.scaleLog = 0 := rfl
  simp only [hzero,Subalgebra.coe_zero,BoundedContinuousFunction.coe_zero,Pi.zero_apply,add_zero,sub_zero]
  rw [he] at hLog
  exact hLog z

#print axioms newtonLiteralSeedPath_real
#print axioms literal_seed_old_state

end
end CoupledNewtonData
end BasinCrisis
