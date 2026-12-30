import NT.DynamicalSystems.BasinCrisis.NewtonTubeCauchyJets

namespace BasinCrisis
namespace CoupledNewtonData

open Set Function Filter Metric
open scoped Topology
noncomputable section

set_option maxSynthPendingDepth 38
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 2200000

private def projectSecondCLM (w : NewtonParameterizedState) :
    (NewtonParameterizedState→L[ℂ] NewtonParameterizedState→L[ℂ] NewtonFrameVec) →L[ℂ]
      NewtonParameterizedState→L[ℂ] NewtonFrameVec :=
  ContinuousLinearMap.compL ℂ NewtonParameterizedState (NewtonParameterizedState→L[ℂ] NewtonFrameVec)
    NewtonFrameVec (ContinuousLinearMap.apply ℂ NewtonFrameVec w)

private theorem projectSecondCLM_norm {w : NewtonParameterizedState} (hw : ‖w‖≤1) :
    ‖projectSecondCLM w‖≤1 := by
  let P := ContinuousLinearMap.apply ℂ NewtonFrameVec w
  have hP : ‖P‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul]
    exact (v.le_opNorm w).trans (mul_le_of_le_one_right (norm_nonneg _) hw)
  unfold projectSecondCLM
  exact ((ContinuousLinearMap.compL ℂ NewtonParameterizedState
    (NewtonParameterizedState→L[ℂ] NewtonFrameVec) NewtonFrameVec).le_opNorm P).trans
    (mul_le_one₀ (ContinuousLinearMap.norm_compL_le _ _ _ _) (norm_nonneg _) hP)

private theorem projected_hessian_jet_le (A : NewtonDeckAmbient) {p : NewtonParameterizedState}
    (hp : p∈A.tube) {w : NewtonParameterizedState} (hw : ‖w‖≤1) (j : ℕ) :
    ‖iteratedFDeriv ℂ j (A.projectedHessian w) p‖ ≤ ‖iteratedFDeriv ℂ (j+2) A.G p‖ := by
  have he : A.projectedHessian w = projectSecondCLM w ∘ A.second := by
    funext q
    apply ContinuousLinearMap.ext
    intro v
    rfl
  rw [he]
  refine ((projectSecondCLM w).norm_iteratedFDeriv_comp_left
    ((A.second_analytic _ hp).contDiffAt (n:=(j:WithTop ℕ∞))) le_rfl).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) (projectSecondCLM_norm hw)).trans ?_
  change ‖iteratedFDeriv ℂ j (fderiv ℂ (fderiv ℂ A.G)) p‖ ≤ _
  rw [norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]

/-- Positive ordinary derivatives through order four uniformly
control the complete seed bundle and the two projected jet
bounds used by the paired Newton steps. -/
theorem newton_seed_bundles_of_positive_jets (A : NewtonDeckAmbient) {a α r C : ℝ}
    (hr : 0≤r) (hC : 0≤C)
    (hTube : ∀ z, |z.im|≤a → closedBall (newtonSeedInput α z) r⊆A.tube)
    (hRaw : ∀ z, |z.im|≤a → ∀ p∈closedBall (newtonSeedInput α z) r, ∀ j : ℕ,
      1≤j → j≤4 → ‖iteratedFDeriv ℂ j A.G p‖≤C) :
    NewtonUniformSeedJets A a α r C ∧ NewtonProjectedScaleJets A a α r C := by
  have hProj (z : ℂ) (hz : |z.im|≤a) (p) (hp : p∈closedBall (newtonSeedInput α z) r)
      (w : NewtonParameterizedState) (hw : ‖w‖≤1) : ‖A.projectedThirdJet w p‖≤C := by
    have h := projected_hessian_jet_le A (hTube z hz hp) hw 1
    rw [norm_iteratedFDeriv_one] at h
    exact h.trans (hRaw z hz p hp 3 (by decide) (by decide))
  refine ⟨⟨hr,hC,hTube,?_,?_,?_⟩,⟨hC,?_,?_⟩⟩
  · intro z hz p hp
    simpa only [NewtonDeckAmbient.first,norm_iteratedFDeriv_one] using
      hRaw z hz p hp 1 (by decide) (by decide)
  · intro z hz p hp
    have h := hRaw z hz p hp 2 (by decide) (by decide)
    rw [←norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at h
    exact h
  · intro z hz p hp i j
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro u
    rw [←A.projectedThirdJet_eval _ _ _ (hTube z hz hp)]
    have h := ((A.projectedThirdJet (newtonAmbientBasis j) p) u).le_opNorm (newtonAmbientBasis i)
    rw [newtonAmbientBasis_norm,mul_one] at h
    exact h.trans (((A.projectedThirdJet _ _).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hProj z hz p hp _ (newtonAmbientBasis_norm _).le) (norm_nonneg _)))
  · intro z w hw p hp
    have hw' : ‖w‖≤1 := by
      rcases hw with rfl|rfl <;>
        norm_num [ambientSlowDirection,ambientFastDirection,newtonSlowUnit,newtonFastUnit,Prod.norm_def]
    exact hProj z z.property.le p hp w hw'
  · intro z w hw p hp q hq
    have hw' : ‖w‖≤1 := by
      rcases hw with rfl|rfl <;>
        norm_num [ambientSlowDirection,ambientFastDirection,newtonSlowUnit,newtonFastUnit,Prod.norm_def]
    apply (convex_closedBall _ _).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x hx => (((A.projectedHessian_analytic w).fderiv _ (hTube z z.property.le hx)).differentiableAt)
        |>.hasFDerivAt |>.hasFDerivWithinAt) _ hq hp
    intro x hx
    have h := projected_hessian_jet_le A (hTube z z.property.le hx) hw' 2
    rw [←norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at h
    exact h.trans (hRaw z z.property.le x hx 4 (by decide) (by decide))

#print axioms newton_seed_bundles_of_positive_jets

end
end CoupledNewtonData
end BasinCrisis
