import NT.DynamicalSystems.BasinCrisis.NewtonGaugeCorrectedRead
import NT.DynamicalSystems.BasinCrisis.NewtonGaugeRestoredReadUniform

namespace BasinCrisis
namespace CoupledNewtonData

open Set
open scoped Topology BoundedContinuousFunction
noncomputable section

/-- One bound on the phase coefficient for the whole compact
parameter window, before fixing the corrected tangent distance. -/
theorem uniform_gauge_slow_phase_factor {m : ℝ} (hm : 1 < m)
    (δ s : ℝ) {S : Set ℝ} (hS : IsCompact S) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {t α : ℝ} {x : NewtonLimitState s} (Y : x.AnalyticRead),
      t ≤ s → x.Real → Y.criticalAngleParameter ∈ S →
      dist x (newtonActiveSeed s α) ≤ 1 →
      ∀ {P : NewtonAnalytic t}, ‖P.val‖ ≤ 1 →
      ∀ z ∈ fourierStrip t,
        ‖gaugeSlowPhaseFactor m δ x.2.2.2.2 (newtonLiftEmbedding Y.k) (stripExtend P.val) z‖ ≤ M := by
  obtain ⟨A,hA,hSlope⟩ := uniform_reference_slope_on_real_parameters hm δ (s+1) hS
  let f := fun z : ℂ => Complex.cos (gaugeCircleFrequency*z)
  have hF : Continuous f := by unfold f; fun_prop
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hF.continuousOn
  let B' := max B 0
  let M := max (A*B') 1
  refine ⟨M,le_max_right _ _,fun {t α x} Y hts hY hν hNear {P} hP z hz => ?_⟩
  let p := newtonLiftEmbedding Y.k z
  have hz' : z ∈ fourierStrip s := hz.trans_le hts
  have hDist : ‖p-newtonReferenceCircle z‖ ≤ 1 := by
    have hh := x.tracePath_seed_dist hNear (⟨z,hz'⟩ : fourierStrip s)
    rw [dist_eq_norm] at hh
    unfold p
    rw [Y.lift _ hz']
    exact (norm_fst_le (x.tracePath z-newtonSeedInput α z)).trans hh
  have hθ : ‖p.1-z‖ ≤ 1 := (norm_fst_le (p-newtonReferenceCircle z)).trans hDist
  have hFast : ‖p.2.1‖ ≤ 1 := by
    have h := ((norm_fst_le (p-newtonReferenceCircle z).2).trans
      (norm_snd_le (p-newtonReferenceCircle z))).trans hDist
    change ‖p.2.1-0‖ ≤ 1 at h
    simpa only [sub_zero] using h
  have hIm : |p.1.im| ≤ s+1 := by
    have h := (Complex.abs_im_le_norm (p.1-z)).trans hθ
    rw [Complex.sub_im] at h
    have hA' := (abs_sub_abs_le_abs_sub p.1.im z.im).trans h
    have hzI : |z.im| ≤ s := hz'.le
    linarith only [hA',hzI]
  have hcast : (Y.criticalAngleParameter:ℂ)=x.2.2.2.2 := by
    have hi := Complex.conj_eq_iff_im.mp hY.2.2.2.2
    exact Complex.ext rfl (by simpa only [Complex.ofReal_im] using hi.symm)
  have hA' : ‖referenceGaugeSlope m δ x.2.2.2.2 p.1‖ ≤ A :=
    hcast ▸ hSlope _ hν _ hIm
  have hB' : ‖Complex.cos (gaugeCircleFrequency*p.2.1)‖ ≤ B' :=
    (hB _ (by simpa only [Metric.mem_closedBall,dist_zero_right] using hFast)).trans (le_max_left _ _)
  have hP' : ‖stripExtend P.val z‖ ≤ 1 := by
    rw [stripExtend_apply _ hz]
    exact (P.val.norm_coe_le_norm ⟨z,hz⟩).trans hP
  rw [gaugeSlowPhaseFactor,norm_mul,norm_mul]
  change ‖referenceGaugeSlope m δ x.2.2.2.2 p.1‖*‖Complex.cos (gaugeCircleFrequency*p.2.1)‖*
    ‖stripExtend P.val z‖ ≤ M
  exact (mul_le_of_le_one_right (by positivity) hP').trans
    ((mul_le_mul hA' hB' (norm_nonneg _) hA).trans (le_max_left _ _))

#print axioms uniform_gauge_slow_phase_factor

end
end CoupledNewtonData
end BasinCrisis
