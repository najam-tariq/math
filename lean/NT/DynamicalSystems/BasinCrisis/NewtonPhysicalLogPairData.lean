import NT.DynamicalSystems.BasinCrisis.NewtonAmbientLogPairBudget
import NT.DynamicalSystems.BasinCrisis.NewtonRetainedInputsFromSeedTube

namespace BasinCrisis
namespace CoupledNewtonData

open Set Metric

noncomputable section

/-- Compare the physical corrections represented by the same
coordinates in the two old moving frames. -/
theorem newton_same_direction_physical_powers
    {T K d P : ℝ}
    (t u : NewtonAnalyticVector T) (p q a b : NewtonAnalytic T)
    (v : NewtonDirections (NewtonAnalytic T)) (hK : 2 ≤ K) (hd : 0 ≤ d) (hP : 0 ≤ P)
    (hv : newtonDirectionSize v ≤ P)
    (ht : newtonVectorSup t ≤ K) (hu : newtonVectorSup u ≤ K)
    (hp : ‖p.val‖ ≤ K) (hq : ‖q.val‖ ≤ K) (ha : ‖a.val‖ ≤ K) (hb : ‖b.val‖ ≤ K)
    (hdt : newtonVectorSup (t-u) ≤ K^12*d) (hdp : ‖(p-q).val‖ ≤ K^12*d)
    (hda : ‖(a-b).val‖ ≤ K^12*d) :
    newtonPhysicalVariationSize (newtonPhysicalVariationMap u q b v) ≤ K^3*P ∧
      newtonPhysicalVariationSize (newtonPhysicalVariationMap t p a v-newtonPhysicalVariationMap u q b v) ≤
        K^15*d*P := by
  have hK₀ : 0 ≤ K := by linarith
  have hK₁ : 1 ≤ K := by linarith
  have hK₂ : 1+K ≤ K^2 := by nlinarith [sq_nonneg (K-2)]
  have hK₃ : (3:ℝ) ≤ K^2 := by nlinarith [sq_nonneg (K-2)]
  have hSize := newtonPhysicalVariationMap_norm_le u q b hK₁ hu hq hb v
  have hChange := newton_physical_direction_variation t u p q a b v v hK₁ ht hp ha hb
    hdt hdp hda hv (E:=0) (by simp [newtonDirectionSize])
  constructor
  · calc
      _ ≤ (1+K+K^2)*P := hSize.trans (mul_le_mul_of_nonneg_left hv (by positivity))
      _ ≤ (2*K^2)*P := mul_le_mul_of_nonneg_right (by linarith) hP
      _ ≤ (K*K^2)*P := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (by positivity)) hP
      _ = _ := by ring
  · simp only [mul_zero,zero_add] at hChange
    calc
      _ ≤ (1+2*K)*(K^12*d)*P := hChange
      _ ≤ (3*K)*(K^12*d)*P := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hP
      _ = (3*K^13)*d*P := by ring
      _ ≤ (K^2*K^13)*d*P := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK₃ (by positivity)) hd) hP
      _ = _ := by ring

set_option maxHeartbeats 720000 in
/-- Size of each predicted ambient normal column from its actual
Hessian evaluation and physical direction. -/
theorem NewtonOldState.predicted_normal_columns_size
    {R a T H α C P : ℝ} {I : NewtonAdmissiblePath R} {h : a < R}
    (X : NewtonOldState I h α) (hT : T ≤ a) (hHT : H < T)
    (p : NewtonDirections (NewtonAnalytic T))
    (hC : 0 ≤ C) (hP : 0 ≤ P)
    (hSecond : ∀ z : fourierStrip H, ‖I.ambient.second (newtonLiftPath I.k I.μ I.ν z)‖ ≤ C)
    (hPhys : newtonPhysicalVariationSize ((X.logInputs hT (hHT.le.trans hT)).phys p) ≤ P) :
    let F := X.logInputs hT (hHT.le.trans hT)
    newtonVectorSup (F.deltaFast hHT p) ≤ C*P ∧ newtonVectorSup (F.deltaSlow hHT p) ≤ C*P := by
  let F := X.logInputs hT (hHT.le.trans hT)
  have hv (z : fourierStrip H) (w : NewtonParameterizedState) (hw : ‖w‖ = 1) :
      ‖I.ambient.second (newtonLiftPath I.k I.μ I.ν z)
        (newtonPhysicalVariationEval (F.phys p) (stripInclusion hHT.le z)) w‖ ≤ C*P := by
    let D := I.ambient.second (newtonLiftPath I.k I.μ I.ν z)
    let u := newtonPhysicalVariationEval (F.phys p) (stripInclusion hHT.le z)
    have he := (D u).le_opNorm w
    rw [hw,mul_one] at he
    exact (he.trans (D.le_opNorm u)).trans
      (mul_le_mul (hSecond z) ((newtonPhysicalVariationEval_norm_le _ _).trans hPhys) (norm_nonneg _) hC)
  constructor
  · apply newtonVectorSup_le_of_eval (mul_nonneg hC hP)
    intro z
    rw [(X.literal_predicted_normal_columns_actual hT hHT p z).1]
    exact hv z ambientFastDirection (newtonAmbientBasis_norm (1:Fin 5))
  · apply newtonVectorSup_le_of_eval (mul_nonneg hC hP)
    intro z
    rw [(X.literal_predicted_normal_columns_actual hT hHT p z).2]
    exact hv z ambientSlowDirection (newtonAmbientBasis_norm (2:Fin 5))

/-- The two actual physical paths fit the older seed tube, and their
distance on the working strip is controlled by the centered metric
plus the bare angle difference. -/
theorem literal_stage_pair_seed_ball_data
    {A : NewtonDeckAmbient} {s w α β L e₁ e₂ D t r ρ a C : ℝ} {hw : 0 < w} {i : ℕ}
    (X : NewtonLiteralStage A s w α L e₁ hw i) (Y : NewtonLiteralStage A s w β L e₂ hw i)
    (ht : t ≤ newtonFiveWork s w i 0) (ha : t ≤ a)
    (hPair : literalCenteredPairSize X Y ≤ D)
    (hYseed : dist Y.view (newtonActiveSeed (newtonFiveWork s w i 0) β) ≤ ρ)
    (hRoom : ρ+D+|α-β| ≤ r) (jets : NewtonUniformSeedJets A a β r C) :
    let c := fun z : fourierStrip t => newtonSeedInput β z
    (∀ z, closedBall (c z) r ⊆ A.tube) ∧
    (∀ z x, x ∈ closedBall (c z) r → ‖A.first x‖ ≤ C) ∧
    (∀ z x, x ∈ closedBall (c z) r → ‖A.second x‖ ≤ C) ∧
    (∀ z x, x ∈ closedBall (c z) r → ∀ i j,
      ‖fderiv ℂ (A.hessianEntry (newtonAmbientBasis i) (newtonAmbientBasis j)) x‖ ≤ C) ∧
    (∀ z, newtonLiftPath X.path.k X.path.μ X.path.ν z ∈ closedBall (c z) r) ∧
    (∀ z, newtonLiftPath Y.path.k Y.path.μ Y.path.ν z ∈ closedBall (c z) r) ∧
    (∀ z : fourierStrip t,
      ‖newtonLiftPath X.path.k X.path.μ X.path.ν z-newtonLiftPath Y.path.k Y.path.μ Y.path.ν z‖ ≤ D+|α-β|) := by
  let c (z : fourierStrip t) := newtonSeedInput β z
  let q := newtonMeasuredActive_lt s hw i
  have hD : 0 ≤ D := dist_nonneg.trans hPair
  have hY₀ := newtonActiveSample_seed_bounds q Y.path.k Y.old.scaleLog Y.path.μ Y.path.ν β hYseed
  have hy (z : fourierStrip t) :
      dist (newtonLiftPath Y.path.k Y.path.μ Y.path.ν z) (c z) ≤ ρ :=
    (newtonSeed_path_dist Y.path.k Y.path.μ Y.path.ν β (stripInclusion (ht.trans q.le) z)).trans_le
      (max_le (hY₀.1 (stripInclusion ht z)) (max_le hY₀.2.2.2.1 hY₀.2.2.2.2))
  have hxy (z : fourierStrip t) :
      ‖newtonLiftPath X.path.k X.path.μ X.path.ν z-newtonLiftPath Y.path.k Y.path.μ Y.path.ν z‖ ≤ D+|α-β| :=
    (literal_centered_pair_path_inputs X Y hPair).2.2.2.2 (stripInclusion ht z)
  refine ⟨fun z => jets.tube z (z.property.le.trans ha),fun z => jets.first z (z.property.le.trans ha),
    fun z => jets.second z (z.property.le.trans ha),fun z => jets.entries z (z.property.le.trans ha),?_,?_,hxy⟩
  · intro z
    have he := hxy z
    rw [← dist_eq_norm] at he
    exact (dist_triangle _ (newtonLiftPath Y.path.k Y.path.μ Y.path.ν z) _).trans
      ((add_le_add he (hy z)).trans (by linarith))
  · intro z
    exact (hy z).trans (by linarith [abs_nonneg (α-β)])

#print axioms newton_same_direction_physical_powers
#print axioms NewtonOldState.predicted_normal_columns_size
#print axioms literal_stage_pair_seed_ball_data

end
end CoupledNewtonData
end BasinCrisis
