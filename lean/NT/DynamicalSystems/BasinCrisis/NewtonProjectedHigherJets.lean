import NT.DynamicalSystems.BasinCrisis.NewtonUniformSeedJets

namespace BasinCrisis

open Set Metric
open scoped Topology

noncomputable section

def NewtonDeckAmbient.projectedHessian (A : NewtonDeckAmbient)
    (w x : NewtonParameterizedState) : NewtonParameterizedState →L[ℂ] NewtonFrameVec :=
  (A.second x).flip w

theorem NewtonDeckAmbient.projectedHessian_analytic (A : NewtonDeckAmbient)
    (w : NewtonParameterizedState) : AnalyticOnNhd ℂ (A.projectedHessian w) A.tube := by
  let P := ContinuousLinearMap.apply ℂ NewtonFrameVec w
  let E := ContinuousLinearMap.compL ℂ NewtonParameterizedState
    (NewtonParameterizedState →L[ℂ] NewtonFrameVec) NewtonFrameVec P
  intro p hp
  exact (E.analyticAt (A.second p)).comp (A.second_analytic p hp)

def NewtonDeckAmbient.projectedThirdJet (A : NewtonDeckAmbient) (w x : NewtonParameterizedState) :
    NewtonParameterizedState →L[ℂ] NewtonParameterizedState →L[ℂ] NewtonFrameVec :=
  fderiv ℂ (A.projectedHessian w) x

theorem NewtonDeckAmbient.projectedThirdJet_eval (A : NewtonDeckAmbient)
    (w u v : NewtonParameterizedState) {x : NewtonParameterizedState} (hx : x ∈ A.tube) :
    A.projectedThirdJet w x u v = fderiv ℂ (A.hessianEntry v w) x u := by
  have h := ((A.projectedHessian_analytic w) x hx).differentiableAt.hasFDerivAt
  have he := h.clm_apply (hasFDerivAt_const v x)
  rw [ContinuousLinearMap.comp_zero,zero_add] at he
  change HasFDerivAt (A.hessianEntry v w) ((A.projectedThirdJet w x).flip v) x at he
  exact (congrArg (fun T : NewtonParameterizedState →L[ℂ] NewtonFrameVec => T u) he.fderiv).symm

private theorem seedInput_deck (α : ℝ) (z : ℂ) :
    newtonSeedInput α (z+1) = newtonSeedInput α z+newtonAmbientDeck := by
  simp [newtonSeedInput,newtonReferenceCircle,newtonAmbientDeck,newtonTangentUnit,Prod.mk_add_mk]

private theorem ambient_fderiv_deck {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : NewtonDeckAmbient) {f : NewtonParameterizedState → E}
    (h : AnalyticOnNhd ℂ f A.tube)
    (hdeck : ∀ x ∈ A.tube, f (x+newtonAmbientDeck) = f x)
    {x : NewtonParameterizedState} (hx : x ∈ A.tube) :
    fderiv ℂ f (x+newtonAmbientDeck) = fderiv ℂ f x := by
  have hd := (h x hx).differentiableAt.hasFDerivAt
  have hd' := (h _ (A.deckTube hx)).differentiableAt.hasFDerivAt
  have ht : HasFDerivAt (fun y : NewtonParameterizedState => y+newtonAmbientDeck)
      (ContinuousLinearMap.id ℂ NewtonParameterizedState) x := by
    simpa only [id_eq] using (hasFDerivAt_id x).add_const newtonAmbientDeck
  have hf : HasFDerivAt (fun y => f (y+newtonAmbientDeck)) (fderiv ℂ f (x+newtonAmbientDeck)) x := by
    simpa only [Function.comp_def,ContinuousLinearMap.comp_id] using hd'.comp x ht
  have he : (fun y => f (y+newtonAmbientDeck)) =ᶠ[𝓝 x] f := by
    filter_upwards [A.openTube.mem_nhds hx] with y hy
    exact hdeck y hy
  exact (hf.congr_of_eventuallyEq he.symm).unique hd

set_option maxHeartbeats 1350000 in
set_option synthInstance.maxHeartbeats 175000 in
/-- The third derivative after projection onto any fixed ambient
direction has a uniform norm and a uniform Lipschitz bound on the
same seed balls. The fourth derivative is bounded only after further
evaluation on the ambient basis, avoiding a triply-curried norm. -/
theorem NewtonDeckAmbient.uniform_projected_higher_jets (A : NewtonDeckAmbient)
    {W a α r : ℝ} (ha : a < W) (w : NewtonParameterizedState)
    (hBall : ∀ z ∈ fourierStrip W, closedBall (newtonSeedInput α z) r ⊆ A.tube) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |z.im| ≤ a →
      (∀ x ∈ closedBall (newtonSeedInput α z) r,
        HasFDerivAt (A.projectedHessian w) (A.projectedThirdJet w x) x ∧
        ‖A.projectedThirdJet w x‖ ≤ 25*C) ∧
      (∀ x ∈ closedBall (newtonSeedInput α z) r, ∀ y ∈ closedBall (newtonSeedInput α z) r,
        ‖A.projectedThirdJet w x-A.projectedThirdJet w y‖ ≤ (25*C)*‖x-y‖) := by
  classical
  let f (i : Fin 5) := A.hessianEntry (newtonAmbientBasis i) w
  let d (i : Fin 5) := fderiv ℂ (f i)
  let b (x : NewtonParameterizedState) (i : Fin 5) := (d i x,fderiv ℂ (d i) x)
  have hb : ContinuousOn b A.tube := continuousOn_pi.2 fun i =>
    ((A.hessianEntry_analytic _ _).fderiv.continuousOn).prodMk
      ((A.hessianEntry_analytic _ _).fderiv.fderiv.continuousOn)
  have hbd (p : NewtonParameterizedState) (hp : p ∈ A.tube) : b (p+newtonAmbientDeck) = b p := by
    funext i
    exact Prod.ext (A.hessianEntry_fderiv_deck _ _ hp)
      (ambient_fderiv_deck A (A.hessianEntry_analytic _ _).fderiv
        (fun _ hx => A.hessianEntry_fderiv_deck _ _ hx) hp)
  let X (p : ℂ × NewtonParameterizedState) := newtonSeedInput α p.1+p.2
  have hmap : MapsTo X (fourierStrip W ×ˢ closedBall 0 r) A.tube := by
    rintro ⟨z,p⟩ ⟨hz,hp⟩
    apply hBall z hz
    change dist (newtonSeedInput α z+p) (newtonSeedInput α z) ≤ r
    rw [dist_eq_norm,add_sub_cancel_left]
    simpa only [mem_closedBall,dist_zero_right] using hp
  have hX : Continuous X := by
    unfold X newtonSeedInput newtonReferenceCircle
    fun_prop
  obtain ⟨C,hC,hBl⟩ := periodic_parameter_substrip_norm_bound ha (f:=b ∘ X)
    (isCompact_closedBall (0:NewtonParameterizedState) r) (hb.comp hX.continuousOn hmap)
    (fun z hz p hp => by
      change b (newtonSeedInput α (z+1)+p) = b (newtonSeedInput α z+p)
      rw [seedInput_deck,add_right_comm]
      exact hbd _ (hmap (show (z,p) ∈ fourierStrip W ×ˢ closedBall (0:NewtonParameterizedState) r from ⟨hz,hp⟩)))
  refine ⟨C,hC,fun z hz => ?_⟩
  have hc (x : NewtonParameterizedState) (hx : x ∈ closedBall (newtonSeedInput α z) r) (i : Fin 5) :
      ‖d i x‖ ≤ C ∧ ‖fderiv ℂ (d i) x‖ ≤ C := by
    have hx' : x-newtonSeedInput α z ∈ closedBall (0:NewtonParameterizedState) r := by
      rw [mem_closedBall,dist_zero_right,← dist_eq_norm]
      exact hx
    have hxB := hBl z hz _ hx'
    change ‖b (newtonSeedInput α z+(x-newtonSeedInput α z))‖ ≤ C at hxB
    rw [add_sub_cancel] at hxB
    exact max_le_iff.mp ((norm_le_pi_norm (b x) i).trans hxB)
  have hT := hBall z (hz.trans_lt ha)
  constructor
  · intro x hx
    refine ⟨(A.projectedHessian_analytic w x (hT hx)).differentiableAt.hasFDerivAt,?_⟩
    refine newtonAmbient_hessian_opNorm_basis _ hC (fun i j => ?_)
    rw [A.projectedThirdJet_eval _ _ _ (hT hx)]
    exact (((d j x).le_opNorm _).trans_eq (by rw [newtonAmbientBasis_norm,mul_one])).trans (hc x hx j).1
  · intro x hx y hy
    have hh (j : Fin 5) : ‖d j x-d j y‖ ≤ C*‖x-y‖ :=
      (convex_closedBall _ _).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun u hu => ((A.hessianEntry_analytic _ _).fderiv u (hT hu)).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
        (fun u hu => (hc u hu j).2) hy hx
    have hz' := mul_nonneg hC (norm_nonneg (x-y))
    refine (newtonAmbient_hessian_opNorm_basis _ hz' (fun i j => ?_)).trans_eq (by ring)
    simp only [ContinuousLinearMap.sub_apply,A.projectedThirdJet_eval _ _ _ (hT hx),
      A.projectedThirdJet_eval _ _ _ (hT hy)]
    change ‖d j x (newtonAmbientBasis i)-d j y (newtonAmbientBasis i)‖ ≤ _
    have hh' := (d j x-d j y).le_opNorm (newtonAmbientBasis i)
    rw [newtonAmbientBasis_norm,mul_one] at hh'
    exact hh'.trans (hh j)

#print axioms NewtonDeckAmbient.projectedThirdJet_eval
#print axioms NewtonDeckAmbient.uniform_projected_higher_jets

end
end BasinCrisis
