import NT.DynamicalSystems.BasinCrisis.NewtonUniformScaleColumnError

namespace BasinCrisis
namespace CoupledNewtonData

open Set Metric
open scoped Topology

noncomputable section

private theorem seed_deck_add (α : ℝ) (z : ℂ) :
    newtonSeedInput α (z+1) = newtonSeedInput α z+newtonAmbientDeck := by
  simp [newtonSeedInput,newtonReferenceCircle,newtonAmbientDeck,newtonTangentUnit,Prod.mk_add_mk]

/-- Select a single deck-periodic field bound on a compact angle set
and the closed seed balls of a strictly interior strip. -/
theorem uniform_deck_seed_field_on_angles {E : Type*} [NormedAddCommGroup E]
    (A : NewtonDeckAmbient) {W a r : ℝ} {S : Set ℝ} (ha : a < W) (hS : IsCompact S)
    (hBall : ∀ θ ∈ S, ∀ z ∈ fourierStrip W, closedBall (newtonSeedInput θ z) r ⊆ A.tube)
    {f : NewtonParameterizedState → E} (hcont : ContinuousOn f A.tube)
    (hdeck : ∀ p ∈ A.tube, f (p+newtonAmbientDeck) = f p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ ∈ S, ∀ z, |z.im| ≤ a →
      ∀ p ∈ closedBall (newtonSeedInput θ z) r, ‖f p‖ ≤ C := by
  let D : Set (ℝ × NewtonParameterizedState) := S ×ˢ closedBall 0 r
  let map (p : ℂ × (ℝ × NewtonParameterizedState)) := newtonSeedInput p.2.1 p.1+p.2.2
  have hMap : MapsTo map (fourierStrip W ×ˢ D) A.tube := by
    rintro ⟨z,⟨θ,u⟩⟩ ⟨hz,hθu⟩
    apply hBall θ hθu.1 z hz
    change dist (newtonSeedInput θ z+u) (newtonSeedInput θ z) ≤ r
    rw [dist_eq_norm,add_sub_cancel_left]
    simpa only [mem_closedBall,dist_zero_right] using hθu.2
  have hMapC : Continuous map := by
    unfold map newtonSeedInput newtonReferenceCircle
    fun_prop
  obtain ⟨C,hC,hbound⟩ := periodic_parameter_substrip_norm_bound ha
    (hS.prod (isCompact_closedBall (0:NewtonParameterizedState) r))
    (hcont.comp hMapC.continuousOn hMap) (fun z hz p hp => by
      change f (newtonSeedInput p.1 (z+1)+p.2) = f (newtonSeedInput p.1 z+p.2)
      rw [seed_deck_add,add_right_comm]
      exact hdeck _ (hMap (show (z,p) ∈ fourierStrip W ×ˢ D from ⟨hz,hp⟩)))
  refine ⟨C,hC,?_⟩
  intro θ hθ z hz x hx
  have hxo : x-newtonSeedInput θ z ∈ closedBall (0:NewtonParameterizedState) r := by
    rw [mem_closedBall,dist_zero_right,← dist_eq_norm]
    exact hx
  have hx' := hbound z hz (θ,x-newtonSeedInput θ z) ⟨hθ,hxo⟩
  change ‖f (newtonSeedInput θ z+(x-newtonSeedInput θ z))‖ ≤ C at hx'
  simpa only [add_sub_cancel] using hx'

private theorem fderiv_deck_on_tube {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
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
set_option synthInstance.maxHeartbeats 150000 in
theorem uniform_projected_column_on_angles (A : NewtonDeckAmbient) {W a r : ℝ} {S : Set ℝ}
    (ha : a < W) (hS : IsCompact S) (w : NewtonParameterizedState)
    (hBall : ∀ θ ∈ S, ∀ z ∈ fourierStrip W, closedBall (newtonSeedInput θ z) r ⊆ A.tube) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ ∈ S, ∀ z : fourierStrip a,
      (∀ x ∈ closedBall (newtonSeedInput θ z) r, ‖A.projectedThirdJet w x‖ ≤ C) ∧
      (∀ x ∈ closedBall (newtonSeedInput θ z) r, ∀ y ∈ closedBall (newtonSeedInput θ z) r,
        ‖A.projectedThirdJet w x-A.projectedThirdJet w y‖ ≤ C*‖x-y‖) := by
  let f (i : Fin 5) := A.hessianEntry (newtonAmbientBasis i) w
  let d (i : Fin 5) := fderiv ℂ (f i)
  let b (x : NewtonParameterizedState) (i : Fin 5) := (d i x,fderiv ℂ (d i) x)
  have hb : ContinuousOn b A.tube := continuousOn_pi.2 fun i =>
    ((A.hessianEntry_analytic _ _).fderiv.continuousOn).prodMk
      ((A.hessianEntry_analytic _ _).fderiv.fderiv.continuousOn)
  have hbd (p : NewtonParameterizedState) (hp : p ∈ A.tube) : b (p+newtonAmbientDeck) = b p := by
    funext i
    exact Prod.ext (A.hessianEntry_fderiv_deck _ _ hp)
      (fderiv_deck_on_tube A (A.hessianEntry_analytic _ _).fderiv
        (fun _ hx => A.hessianEntry_fderiv_deck _ _ hx) hp)
  obtain ⟨C,hC,hB⟩ := uniform_deck_seed_field_on_angles A ha hS hBall hb hbd
  refine ⟨25*C,by positivity,fun θ hθ z => ?_⟩
  have hz : |(z:ℂ).im| ≤ a := z.property.le
  have hc (x : NewtonParameterizedState) (hx : x ∈ closedBall (newtonSeedInput θ z) r) (i : Fin 5) :
      ‖d i x‖ ≤ C ∧ ‖fderiv ℂ (d i) x‖ ≤ C :=
    max_le_iff.mp ((norm_le_pi_norm (b x) i).trans (hB θ hθ z hz x hx))
  have hT := hBall θ hθ z (hz.trans_lt ha)
  constructor
  · intro x hx
    refine newtonAmbient_hessian_opNorm_basis _ hC (fun i j => ?_)
    rw [A.projectedThirdJet_eval _ _ _ (hT hx)]
    exact (((d j x).le_opNorm _).trans_eq (by rw [newtonAmbientBasis_norm,mul_one])).trans (hc x hx j).1
  · intro x hx y hy
    have hh (j : Fin 5) : ‖d j x-d j y‖ ≤ C*‖x-y‖ :=
      (convex_closedBall _ _).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun u hu => ((A.hessianEntry_analytic _ _).fderiv u (hT hu)).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
        (fun u hu => (hc u hu j).2) hy hx
    refine (newtonAmbient_hessian_opNorm_basis _ (mul_nonneg hC (norm_nonneg (x-y))) (fun i j => ?_)).trans_eq (by ring)
    simp only [ContinuousLinearMap.sub_apply,A.projectedThirdJet_eval _ _ _ (hT hx),
      A.projectedThirdJet_eval _ _ _ (hT hy)]
    change ‖d j x (newtonAmbientBasis i)-d j y (newtonAmbientBasis i)‖ ≤ _
    exact (((d j x-d j y).le_opNorm (newtonAmbientBasis i)).trans_eq
      (by rw [newtonAmbientBasis_norm,mul_one])).trans (hh j)

theorem uniform_projected_scale_jets_on_angles (A : NewtonDeckAmbient) {W a r : ℝ} {S : Set ℝ}
    (ha : a < W) (hS : IsCompact S)
    (hBall : ∀ θ ∈ S, ∀ z ∈ fourierStrip W, closedBall (newtonSeedInput θ z) r ⊆ A.tube) :
    ∃ C, 0 ≤ C ∧ ∀ θ ∈ S, NewtonProjectedScaleJets A a θ r C := by
  obtain ⟨C₁,hC₁,hF⟩ := uniform_projected_column_on_angles A ha hS ambientFastDirection hBall
  obtain ⟨C₂,_,hG⟩ := uniform_projected_column_on_angles A ha hS ambientSlowDirection hBall
  let C := max C₁ C₂
  have hC := hC₁.trans (le_max_left C₁ C₂)
  refine ⟨C,hC,fun θ hθ => ⟨hC,?_,?_⟩⟩
  · intro z d hd x hx
    rcases hd with rfl | rfl
    · exact ((hF θ hθ z).1 x hx).trans (le_max_left _ _)
    · exact ((hG θ hθ z).1 x hx).trans (le_max_right _ _)
  · intro z d hd x hx y hy
    rcases hd with rfl | rfl
    · exact ((hF θ hθ z).2 x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · exact ((hG θ hθ z).2 x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- Together with the higher projected jets, the ordinary jets in
the one-angle seed construction may use one common constant. -/
theorem uniform_seed_and_scale_jets_on_angles (A : NewtonDeckAmbient) {W a r : ℝ} {S : Set ℝ}
    (ha : a < W) (hr : 0 ≤ r) (hS : IsCompact S)
    (hBall : ∀ θ ∈ S, ∀ z ∈ fourierStrip W, closedBall (newtonSeedInput θ z) r ⊆ A.tube) :
    ∃ C, 0 ≤ C ∧ ∀ θ ∈ S, NewtonUniformSeedJets A a θ r C ∧ NewtonProjectedScaleJets A a θ r C := by
  let f (p : NewtonParameterizedState) (ij : Fin 5 × Fin 5) :=
    fderiv ℂ (A.hessianEntry (newtonAmbientBasis ij.1) (newtonAmbientBasis ij.2)) p
  have hf : ContinuousOn f A.tube := continuousOn_pi.2 fun ij =>
    ((A.hessianEntry_analytic _ _).fderiv).continuousOn
  have hfd (p : NewtonParameterizedState) (hp : p ∈ A.tube) : f (p+newtonAmbientDeck) = f p := by
    funext ij
    exact A.hessianEntry_fderiv_deck _ _ hp
  obtain ⟨C₁,h₁,hD⟩ := uniform_deck_seed_field_on_angles A ha hS hBall A.first_analytic.continuousOn
    (fun _ hp => A.first_deck hp)
  obtain ⟨C₂,_,hJ⟩ := uniform_deck_seed_field_on_angles A ha hS hBall A.second_analytic.continuousOn
    (fun _ hp => A.second_deck hp)
  obtain ⟨C₃,_,hF⟩ := uniform_deck_seed_field_on_angles A ha hS hBall hf hfd
  obtain ⟨C₄,_,hH⟩ := uniform_projected_scale_jets_on_angles A ha hS hBall
  let C := max C₁ (max C₂ (max C₃ C₄))
  have hC : 0 ≤ C := h₁.trans (le_max_left C₁ _)
  have h2 : C₂ ≤ C := le_max_of_le_right (le_max_left _ _)
  have h3 : C₃ ≤ C := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have h4 : C₄ ≤ C := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  refine ⟨C,hC,fun θ hθ => ⟨⟨hr,hC,fun z hz => hBall θ hθ z (hz.trans_lt ha),
    fun z hz p hp => (hD θ hθ z hz p hp).trans (le_max_left _ _),
    fun z hz p hp => (hJ θ hθ z hz p hp).trans h2,
    fun z hz p hp i j => (norm_le_pi_norm (f p) (i,j)).trans ((hF θ hθ z hz p hp).trans h3)⟩,
    (hH θ hθ).mono h4⟩⟩

#print axioms uniform_deck_seed_field_on_angles
#print axioms uniform_projected_column_on_angles
#print axioms uniform_seed_and_scale_jets_on_angles

end
end CoupledNewtonData
end BasinCrisis
