import NT.DynamicalSystems.BasinCrisis.NewtonActualScalePredictedFrame
import NT.DynamicalSystems.BasinCrisis.NewtonUniformScaleColumnError
import NT.DynamicalSystems.BasinCrisis.NewtonActualNormalErrorMixed

namespace BasinCrisis
namespace CoupledNewtonData

open Set Metric

noncomputable section

private theorem shrink_scale_seed_jets {A : NewtonDeckAmbient} {a α r r' C : ℝ}
    (J : NewtonUniformSeedJets A a α r C) (hr' : 0 ≤ r') (h : r' ≤ r) :
    NewtonUniformSeedJets A a α r' C :=
  ⟨hr',J.bound_nonneg,fun z hz => (closedBall_subset_closedBall h).trans (J.tube z hz),
    fun z hz p hp => J.first z hz p (closedBall_subset_closedBall h hp),
    fun z hz p hp => J.second z hz p (closedBall_subset_closedBall h hp),
    fun z hz p hp => J.entries z hz p (closedBall_subset_closedBall h hp)⟩

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 4100 in
/-- The actual saved scale data have Taylor errors controlled by
the literal physical increments, with no losses in the tangent column. -/
theorem literal_witnessed_scale_ambient_errors
    {A : NewtonDeckAmbient} {s w α β L e e' f' δ ε ρ K₀ D E r a C K t : ℝ}
    {hw : 0 < w} {i : ℕ}
    {X : NewtonLiteralStage A s w α L e hw i} {X' : NewtonLiteralStage A s w α L e' hw (i+1)}
    {Y : NewtonLiteralStage A s w β L e hw i} {Y' : NewtonLiteralStage A s w β L f' hw (i+1)}
    (P : NewtonLiteralStepWitness X X' δ ε ρ K₀) (Q : NewtonLiteralStepWitness Y Y' δ ε ρ K₀)
    (ht : t ≤ newtonFiveWork s w i 2) (hUt : newtonFiveWork s w i 4 ≤ t)
    (ha : newtonFiveWork s w i 0 ≤ a) (hPair : literalCenteredPairSize X Y ≤ D)
    (hYseed : dist Y.view (newtonActiveSeed (newtonFiveWork s w i 0) β) ≤ ρ)
    (hRoom : ρ+D+|α-β|+K^49*e ≤ r)
    (jets : NewtonUniformSeedJets A a β r C) (higher : NewtonProjectedScaleJets A a β r K)
    (he : 0 ≤ e) (hE : 0 ≤ E)
    (hX : newtonPhysicalVariationSize (P.refinedPhysical ht) ≤ K^49*e)
    (hY : newtonPhysicalVariationSize (Q.refinedPhysical ht) ≤ K^49*e)
    (hDiff : newtonPhysicalVariationSize (P.refinedPhysical ht-Q.refinedPhysical ht) ≤
      K^134*(E+e*(D+|α-β|))) :
    let M := K^49*e
    let d := D+|α-β|
    let g := E+e*d
    MovingFrameBound P.scaleTaylorData.ambientColumnError (K*M^2) ∧
      MovingFrameBound Q.scaleTaylorData.ambientColumnError (K*M^2) ∧
      MovingFrameBound (P.scaleTaylorData.ambientColumnError.delta Q.scaleTaylorData.ambientColumnError)
        (K*M*(K^134*g)+K*M^2*d) := by
  intro M d g
  let U := newtonFiveWork s w i 4
  have hD : 0 ≤ D := dist_nonneg.trans hPair
  have hd : 0 ≤ d := add_nonneg hD (abs_nonneg _)
  have hρ₀ : 0 ≤ ρ := dist_nonneg.trans hYseed
  have hM : 0 ≤ M := mul_nonneg (pow_nonneg higher.nonneg 49) he
  have hg : 0 ≤ g := add_nonneg hE (mul_nonneg he hd)
  have hG : 0 ≤ K^134*g := mul_nonneg (pow_nonneg higher.nonneg 134) hg
  have hRoom' : ρ+D+|α-β| ≤ r-M := by dsimp only [M]; linarith
  have hRoom₀ := hRoom'.trans (sub_le_self r hM)
  have hS : U ≤ newtonFiveWork s w i 0 := P.residualWidth.le.trans P.directionWidth
  obtain ⟨hBall,_,_,_,_,_,hBase⟩ :=
    literal_stage_pair_seed_ball_data X Y hS (hS.trans ha) hPair hYseed hRoom₀ jets
  have j := shrink_scale_seed_jets jets (by linarith [abs_nonneg (α-β)] : 0 ≤ r-M) (sub_le_self r hM)
  obtain ⟨_,_,_,_,hXball,hYball,_⟩ :=
    literal_stage_pair_seed_ball_data X Y hS (hS.trans ha) hPair hYseed hRoom' j
  obtain ⟨μ,hμ⟩ := Complex.conj_eq_iff_real.mp X.path_real.height
  obtain ⟨ν,hν⟩ := Complex.conj_eq_iff_real.mp X.path_real.angle
  obtain ⟨m,hm⟩ := Complex.conj_eq_iff_real.mp Y.path_real.height
  obtain ⟨n,hn⟩ := Complex.conj_eq_iff_real.mp Y.path_real.angle
  let I := X.old.conjugacyDataAt P.directionWidth P.residualWidth.le μ ν P.p
  let J := Y.old.conjugacyDataAt Q.directionWidth Q.residualWidth.le m n Q.p
  have hI := X.old.conjugacyDataAt_reads P.directionWidth P.residualWidth.le hμ hν P.p
  have hJ := Y.old.conjugacyDataAt_reads Q.directionWidth Q.residualWidth.le hm hn Q.p
  let V := P.scaleTaylorAmbientReads hμ hν
  let W := Q.scaleTaylorAmbientReads hm hn
  have eqX (z : fourierStrip U) : I.bareOld z = newtonLiftPath X.path.k X.path.μ X.path.ν z :=
    X.old.conjugacyDataAt_bareOld P.directionWidth P.residualWidth.le hμ hν P.p z
  have eqY (z : fourierStrip U) : J.bareOld z = newtonLiftPath Y.path.k Y.path.μ Y.path.ν z :=
    Y.old.conjugacyDataAt_bareOld Q.directionWidth Q.residualWidth.le hm hn Q.p z
  have hx (z : fourierStrip U) : I.bareOld z ∈ closedBall (newtonSeedInput β z) (r-M) := by
    rw [eqX]; exact hXball z
  have hy (z : fourierStrip U) : J.bareOld z ∈ closedBall (newtonSeedInput β z) (r-M) := by
    rw [eqY]; exact hYball z
  have hb (z : fourierStrip U) : ‖I.bareOld z-J.bareOld z‖ ≤ d := by
    rw [eqX,eqY]; exact hBase z
  have eX (z : fourierStrip U) : I.physicalIncrement z =
      newtonPhysicalVariationEval (P.refinedPhysical ht) (stripInclusion hUt z) :=
    P.conjugacy_increment_refined ht hUt hμ hν z
  have eY (z : fourierStrip U) : J.physicalIncrement z =
      newtonPhysicalVariationEval (Q.refinedPhysical ht) (stripInclusion hUt z) :=
    Q.conjugacy_increment_refined ht hUt hm hn z
  have hu (z : fourierStrip U) : ‖I.physicalIncrement z‖ ≤ M := by
    rw [eX]; exact (newtonPhysicalVariationEval_norm_le _ _).trans hX
  have hv (z : fourierStrip U) : ‖J.physicalIncrement z‖ ≤ M := by
    rw [eY]; exact (newtonPhysicalVariationEval_norm_le _ _).trans hY
  have hΔ (z : fourierStrip U) : ‖I.physicalIncrement z-J.physicalIncrement z‖ ≤ K^134*g := by
    rw [eX,eY]
    exact (newtonPhysicalVariationEval_norm_le (P.refinedPhysical ht-Q.refinedPhysical ht) _).trans hDiff
  have hID : I.D = A.first := congrArg NewtonDeckAmbient.first X.map_eq
  have hJD : J.D = A.first := congrArg NewtonDeckAmbient.first Y.map_eq
  have hVJ : V.J = A.second := congrArg NewtonDeckAmbient.second X.map_eq
  have hWJ : W.J = A.second := congrArg NewtonDeckAmbient.second Y.map_eq
  exact scale_column_errors_on_common_balls hI hJ V W A hID hJD hVJ hWJ (hS.trans ha) higher
    hM hd hG hBall hx hy hu hv hb hΔ

#print axioms literal_witnessed_scale_ambient_errors

end
end CoupledNewtonData
end BasinCrisis
