import NT.DynamicalSystems.BasinCrisis.NewtonActualScaleFrameBudget

namespace BasinCrisis
namespace CoupledNewtonData

open Set Metric

noncomputable section

private theorem scale_raw_width_cost_le {K D α β a m : ℝ}
    (hK : 2 ≤ K) (hD : 0 ≤ D) (hg : 1/((a-m)/2) ≤ K) :
    newtonRawPairWidthCost K D α β a m ≤ K^12*(D+|α-β|) := by
  have hK₀ : 0 ≤ K := by linarith
  have hK₁ : 1 ≤ K := by linarith
  have hd : 0 ≤ D+|α-β| := add_nonneg hD (abs_nonneg _)
  have hc : K/((a-m)/2) ≤ K^2 := by
    rw [show K/((a-m)/2)=K*(1/((a-m)/2)) by ring,pow_two]
    exact mul_le_mul_of_nonneg_left hg hK₀
  have h : (1+K+K^2) ≤ K^3 := by
    calc
      _ ≤ 2*K^2 := by nlinarith [sq_nonneg (K-2)]
      _ ≤ K*K^2 := mul_le_mul_of_nonneg_right hK (sq_nonneg _)
      _ = _ := by ring
  unfold newtonRawPairWidthCost
  exact mul_le_mul_of_nonneg_right ((add_le_add (le_refl _) hc).trans (h.trans
    (pow_le_pow_right₀ hK₁ (by decide)))) hd

/-- The actual phase tangent stays close enough to the seed to
bound both transverse tangent components in the normal Taylor read. -/
theorem literal_stage_shifted_tangent_normals_small
    {A : NewtonDeckAmbient} {s w α L e ρ U : ℝ} {hw : 0 < w} {i : ℕ}
    (X : NewtonLiteralStage A s w α L e hw i) (hU : U ≤ newtonFiveWork s w i 0)
    (hX : dist X.view (newtonActiveSeed (newtonFiveWork s w i 0) α) ≤ ρ) :
    ‖(X.old.raw.restrict hU).tangent.2.1.val‖ ≤ ρ ∧
      ‖(X.old.raw.restrict hU).tangent.2.2.val‖ ≤ ρ := by
  let h := newtonMeasuredActive_lt s hw i
  let u := newtonLiftTangent h X.path.k
  have hρ := dist_nonneg.trans hX
  have ht := (newtonActiveSample_seed_bounds h X.path.k X.old.scaleLog X.path.μ X.path.ν α hX).2.1
  have hF : ‖u.2.1.val‖ ≤ ρ := (BoundedContinuousFunction.norm_le hρ).2 fun z => by
    have hh := ((le_max_left _ _).trans (le_max_right _ _)).trans (ht z)
    change ‖u.2.1.val z-0‖ ≤ ρ at hh
    simpa only [sub_zero] using hh
  have hS : ‖u.2.2.val‖ ≤ ρ := (BoundedContinuousFunction.norm_le hρ).2 fun z => by
    have hh := ((le_max_right _ _).trans (le_max_right _ _)).trans (ht z)
    change ‖u.2.2.val z-0‖ ≤ ρ at hh
    simpa only [sub_zero] using hh
  exact ⟨(newtonRestrict_val_norm_le hU _).trans ((stripShift_norm_le α _).trans hF),
    (newtonRestrict_val_norm_le hU _).trans ((stripShift_norm_le α _).trans hS)⟩

set_option maxHeartbeats 1850000 in
set_option maxRecDepth 3900 in
/-- The raw old frame inputs at the actual scale response strip have
uniform absolute and mixed bounds from the two literal old stages. -/
theorem literal_saved_old_scale_frames
    {A : NewtonDeckAmbient} {s w α β L e e' f f' δ ε ρ K₀ D r a C K : ℝ}
    {hw : 0 < w} {i : ℕ}
    {X : NewtonLiteralStage A s w α L e hw i} {X' : NewtonLiteralStage A s w α L e' hw (i+1)}
    {Y : NewtonLiteralStage A s w β L f hw i} {Y' : NewtonLiteralStage A s w β L f' hw (i+1)}
    (P : NewtonLiteralStepWitness X X' δ ε ρ K₀) (Q : NewtonLiteralStepWitness Y Y' δ ε ρ K₀)
    (ha : newtonFiveWork s w i 0 ≤ a) (hPair : literalCenteredPairSize X Y ≤ D)
    (hXseed : dist X.view (newtonActiveSeed (newtonFiveWork s w i 0) α) ≤ ρ)
    (hYseed : dist Y.view (newtonActiveSeed (newtonFiveWork s w i 0) β) ≤ ρ)
    (hρ : ρ ≤ 1/16) (hRoom : ρ+D+|α-β| ≤ r)
    (jets : NewtonUniformSeedJets A a β r C) (hCK : C ≤ K) (hK : 2 ≤ K)
    (hCauchy : ∀ k, 1/((newtonFiveWork s w i k-newtonFiveWork s w i (k+1))/2) ≤ K) :
    MovingFrameBound P.scaleTaylorData.X K ∧ MovingFrameBound Q.scaleTaylorData.X K ∧
      MovingFrameBound (P.scaleTaylorData.X.delta Q.scaleTaylorData.X) (K^12*(D+|α-β|)) := by
  let U := newtonFiveWork s w i 4
  let m := newtonFiveWork s w i 1
  let q := newtonMeasuredActive_lt s hw i
  let hS := P.residualWidth.le.trans P.directionWidth
  have hD : 0 ≤ D := dist_nonneg.trans hPair
  have hK₀ : 0 ≤ K := by linarith
  have hm : m < newtonFiveWork s w i 0 := newtonFiveWork_lt hw i 0
  have h₂ : newtonFiveWork s w i 2 < m := newtonFiveWork_lt hw i 1
  have hU : U < m := P.residualWidth.trans h₂
  have hg : 1/((m-U)/2) ≤ K :=
    (one_div_le_one_div_of_le (half_pos (sub_pos.mpr h₂)) (by linarith [P.residualWidth])).trans (hCauchy 1)
  have hTX := (stage_tangent_size_of_seed_radius X hXseed).trans (show 1+ρ ≤ K by linarith)
  have hTY := (stage_tangent_size_of_seed_radius Y hYseed).trans (show 1+ρ ≤ K by linarith)
  have hLX := (newtonActiveSample_seed_bounds q X.path.k X.old.scaleLog X.path.μ X.path.ν α hXseed).2.2.1.trans hρ
  have hLY := (newtonActiveSample_seed_bounds q Y.path.k Y.old.scaleLog Y.path.μ Y.path.ν β hYseed).2.2.1.trans hρ
  obtain ⟨hBall,h₁,h₂nd,_,hX,hY,_⟩ := literal_stage_pair_seed_ball_data X Y hm.le (hm.le.trans ha) hPair hYseed hRoom jets
  have hSecond (z : fourierStrip m) (x : NewtonParameterizedState)
      (hx : x ∈ closedBall (newtonSeedInput β z) r) := (h₂nd z x hx).trans hCK
  have hFirst (z : fourierStrip m) := (h₁ z _ (hY z)).trans hCK
  obtain ⟨read,rawY,rawDiff⟩ := literal_stage_frame_comparison X Y hm hU hPair hK hTX hTY hLX hLY
    (fun z => newtonSeedInput β z) hBall hSecond hFirst hX hY
  have hCost := newtonFramePairWidthCost_power (α:=α) (β:=β) hK hD hm hU (hCauchy 0) hg
  have hR := scale_raw_width_cost_le (α:=α) (β:=β) hK hD (hCauchy 0)
  obtain ⟨_,hAt,_,_,hXat,_,_⟩ := literal_stage_pair_seed_ball_data X Y hS (hS.trans ha) hPair hYseed hRoom jets
  have hD1 (z : fourierStrip U) : ‖X.path.ambient.first (newtonLiftPath X.path.k X.path.μ X.path.ν z)‖ ≤ K := by
    rw [X.map_eq]
    exact (hAt z _ (hXat z)).trans hCK
  have he := newtonSampledColumns_restrict_width X.path q hS α
  have hFX : newtonVectorSup (X.old.raw.restrict hS).fast ≤ K := by
    change newtonVectorSup ((newtonSampledColumns X.path q α).restrict hS).fast ≤ K
    rw [← he]
    exact newton_sampleFirst_basis_size _ _ _ (newtonAmbientBasis_norm (1:Fin 5)) hK₀ hD1
  have hGX : newtonVectorSup (X.old.raw.restrict hS).slow ≤ K := by
    change newtonVectorSup ((newtonSampledColumns X.path q α).restrict hS).slow ≤ K
    rw [← he]
    exact newton_sampleFirst_basis_size _ _ _ (newtonAmbientBasis_norm (2:Fin 5)) hK₀ hD1
  refine ⟨newtonFrameStripValues_bound read.tangentNew hFX hGX,
    newtonFrameStripValues_bound read.tangentOld rawY.fast rawY.slow,?_⟩
  change MovingFrameBound ((newtonFrameStripValues (X.old.raw.restrict hS).tangent
    (X.old.raw.restrict hS).fast (X.old.raw.restrict hS).slow).delta
    (newtonFrameStripValues (Y.old.raw.restrict hS).tangent
      (Y.old.raw.restrict hS).fast (Y.old.raw.restrict hS).slow)) _
  rw [newtonFrameStripValues_delta]
  exact newtonFrameStripValues_bound (read.tangentDiff.trans hCost)
    (rawDiff.fast.trans hR) (rawDiff.slow.trans hR)

#print axioms literal_saved_old_scale_frames
#print axioms literal_stage_shifted_tangent_normals_small

end
end CoupledNewtonData
end BasinCrisis
