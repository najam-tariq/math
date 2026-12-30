import NT.DynamicalSystems.BasinCrisis.NewtonLiteralShiftedSlowPair
import NT.DynamicalSystems.BasinCrisis.NewtonConjugacyResidualPowers

namespace BasinCrisis
namespace CoupledNewtonData

open Metric Set

noncomputable section

private theorem seedJets_smaller_ball {A : NewtonDeckAmbient} {a α r r' C : ℝ}
    (J : NewtonUniformSeedJets A a α r C) (hr' : 0 ≤ r') (h : r' ≤ r) :
    NewtonUniformSeedJets A a α r' C :=
  ⟨hr',J.bound_nonneg,fun z hz => (closedBall_subset_closedBall h).trans (J.tube z hz),
    fun z hz p hp => J.first z hz p (closedBall_subset_closedBall h hp),
    fun z hz p hp => J.second z hz p (closedBall_subset_closedBall h hp),
    fun z hz p hp => J.entries z hz p (closedBall_subset_closedBall h hp)⟩

private theorem omitted_column_norm {S R α μ ν e : ℝ} {I : NewtonConjugacyData S α μ ν}
    (hI : NewtonConjugacyReads I) (h : S < R) (z : fourierStrip S)
    (hD : HasFDerivAt I.G (I.D (I.bareOld z)) (I.bareOld z))
    (hA : DifferentiableOn ℂ I.oldDefect (fourierStrip R))
    (hB : ∀ w ∈ fourierStrip R, ‖I.oldDefect w‖ ≤ e) :
    ‖I.omittedTangentColumn z‖ ≤ e/((R-S)/2) := by
  have hh := newton_strip_derivative_bound h hA hB z.property.le
  rwa [(hI.old_defect_hasDeriv z hD).deriv] at hh

private theorem norm_div_gap_le {R S K e : ℝ}
    (he : 0 ≤ e) (hK : 1/((R-S)/2) ≤ K) : e/((R-S)/2) ≤ K*e := by
  rw [show e/((R-S)/2)=1/((R-S)/2)*e by ring]
  exact mul_le_mul_of_nonneg_right hK he

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4700 in
/-- The actual next conjugacy defects satisfy the quadratic mixed
bound. The older corrections remain on their saved paths; the refined
widths only control their values and mixed difference. -/
theorem literal_witnessed_mixed_conjugacy
    {A : NewtonDeckAmbient} {s w α β L e e' f' δ ε ρ K₀ D E r a C K t : ℝ}
    {hw : 0 < w} {i : ℕ}
    {X : NewtonLiteralStage A s w α L e hw i} {X' : NewtonLiteralStage A s w α L e' hw (i+1)}
    {Y : NewtonLiteralStage A s w β L e hw i} {Y' : NewtonLiteralStage A s w β L f' hw (i+1)}
    (P : NewtonLiteralStepWitness X X' δ ε ρ K₀) (Q : NewtonLiteralStepWitness Y Y' δ ε ρ K₀)
    (ht : t ≤ newtonFiveWork s w i 2) (hUt : newtonFiveWork s w i 4 ≤ t)
    (ha : newtonFiveWork s w i 0 ≤ a)
    (hPair : literalCenteredPairSize X Y ≤ D) (hResidual : NewtonLiteralPairResidual X Y E)
    (hXseed : dist X.view (newtonActiveSeed (newtonFiveWork s w i 0) α) ≤ ρ)
    (hYseed : dist Y.view (newtonActiveSeed (newtonFiveWork s w i 0) β) ≤ ρ)
    (hρ : ρ ≤ 1/16) (hRoom : ρ+D+|α-β|+K^49*e ≤ r)
    (jets : NewtonUniformSeedJets A a β r C) (hCk : 25*C ≤ K) (hK : 2 ≤ K)
    (hK₀ : 0 ≤ K₀) (hOld : K₀ ≤ K) (hE : 0 ≤ E) (he : 0 ≤ e) (he₁ : e ≤ 1/4)
    (hCauchy : ∀ k, 1/((newtonFiveWork s w i k-newtonFiveWork s w i (k+1))/2) ≤ K₀)
    (hOldGap : 1/((newtonMeasuredOuter s w i-newtonFiveWork s w i 4)/2) ≤ K)
    (hDir : newtonDirectionSize (newtonDirectionRestrict ht (P.p-Q.p)) ≤ K^130*(E+e*(D+|α-β|)))
    (z : fourierStrip (newtonFiveWork s w i 4)) :
    ‖newtonLiteralConjugacyDefect X'.path.ambient X'.path.k X'.path.μ X'.path.ν α z-
      newtonLiteralConjugacyDefect Y'.path.ambient Y'.path.k Y'.path.μ Y'.path.ν β z‖ ≤
      K^188*(e*(E+e*(D+|α-β|))) := by
  let U := newtonFiveWork s w i 4
  let R := newtonMeasuredOuter s w i
  let q := newtonMeasuredActive_lt s hw i
  let d := D+|α-β|
  let M := K^49*e
  have hD : 0 ≤ D := dist_nonneg.trans hPair
  have hρ₀ : 0 ≤ ρ := dist_nonneg.trans hYseed
  have hd : 0 ≤ d := add_nonneg hD (abs_nonneg _)
  have hKpos : 0 ≤ K := by linarith
  have hM : 0 ≤ M := mul_nonneg (pow_nonneg hKpos 49) he
  have hC := jets.bound_nonneg
  have hCK : C ≤ K := by linarith
  have hRoom' : ρ+D+|α-β| ≤ r-M := by dsimp [M]; linarith
  have hRoom₀ : ρ+D+|α-β| ≤ r := hRoom'.trans (sub_le_self _ hM)
  have hS : U ≤ newtonFiveWork s w i 0 := P.residualWidth.le.trans P.directionWidth
  let c := newtonSeedInput β z
  obtain ⟨ball,_,second,entries,_,_,hDist⟩ :=
    literal_stage_pair_seed_ball_data X Y hS (hS.trans ha) hPair hYseed hRoom₀ jets
  have hj := seedJets_smaller_ball jets (by dsimp [d] at hd; linarith : 0 ≤ r-M) (sub_le_self _ hM)
  obtain ⟨_,_,_,_,hBaseX,hBaseY,_⟩ :=
    literal_stage_pair_seed_ball_data X Y hS (hS.trans ha) hPair hYseed hRoom' hj
  obtain ⟨μ,hμ⟩ := Complex.conj_eq_iff_real.mp X.path_real.height
  obtain ⟨ν,hν⟩ := Complex.conj_eq_iff_real.mp X.path_real.angle
  obtain ⟨m,hm⟩ := Complex.conj_eq_iff_real.mp Y.path_real.height
  obtain ⟨n,hn⟩ := Complex.conj_eq_iff_real.mp Y.path_real.angle
  let I := X.old.conjugacyDataAt P.directionWidth P.residualWidth.le μ ν P.p
  let J := Y.old.conjugacyDataAt Q.directionWidth Q.residualWidth.le m n Q.p
  have hI := X.old.conjugacyDataAt_reads P.directionWidth P.residualWidth.le hμ hν P.p
  have hJ := Y.old.conjugacyDataAt_reads Q.directionWidth Q.residualWidth.le hm hn Q.p
  have hIX (u : ℂ) : I.bareOld u = newtonLiftPath X.path.k X.path.μ X.path.ν u :=
    X.old.conjugacyDataAt_bareOld P.directionWidth P.residualWidth.le hμ hν P.p u
  have hJY (u : ℂ) : J.bareOld u = newtonLiftPath Y.path.k Y.path.μ Y.path.ν u :=
    Y.old.conjugacyDataAt_bareOld Q.directionWidth Q.residualWidth.le hm hn Q.p u
  have hDefX (u : ℂ) : I.oldDefect u = newtonLiteralConjugacyDefect X.path.ambient X.path.k X.path.μ X.path.ν α u :=
    X.old.conjugacyDataAt_oldDefect P.directionWidth P.residualWidth.le hμ hν P.p u
  have hDefY (u : ℂ) : J.oldDefect u = newtonLiteralConjugacyDefect Y.path.ambient Y.path.k Y.path.μ Y.path.ν β u :=
    Y.old.conjugacyDataAt_oldDefect Q.directionWidth Q.residualWidth.le hm hn Q.p u
  have hD₁ : HasFDerivAt I.G (I.D (I.bareOld z)) (I.bareOld z) := by
    have htube := ball z (closedBall_subset_closedBall (sub_le_self r hM) (hBaseX z))
    let x := newtonLiftPath X.path.k X.path.μ X.path.ν z
    have hTube : x ∈ X.path.ambient.tube :=
      Eq.mpr (congrArg (fun G : NewtonDeckAmbient => x ∈ G.tube) X.map_eq) htube
    have hA := (X.path.ambient.analytic x hTube).differentiableAt.hasFDerivAt
    change HasFDerivAt X.path.ambient.G (X.path.ambient.first (I.bareOld z)) (I.bareOld z)
    rw [hIX]
    exact hA
  have hD₂ : HasFDerivAt J.G (J.D (J.bareOld z)) (J.bareOld z) := by
    have htube := ball z (closedBall_subset_closedBall (sub_le_self r hM) (hBaseY z))
    let x := newtonLiftPath Y.path.k Y.path.μ Y.path.ν z
    have hTube : x ∈ Y.path.ambient.tube :=
      Eq.mpr (congrArg (fun G : NewtonDeckAmbient => x ∈ G.tube) Y.map_eq) htube
    have hA := (Y.path.ambient.analytic x hTube).differentiableAt.hasFDerivAt
    change HasFDerivAt Y.path.ambient.G (Y.path.ambient.first (J.bareOld z)) (J.bareOld z)
    rw [hJY]
    exact hA
  have hAnX : DifferentiableOn ℂ I.oldDefect (fourierStrip R) := by
    rw [funext hDefX]
    exact (newtonLiteralConjugacyDefect_data _ _ _ _ _ X.path.inTube X.conjugacy).analytic
  have hAnY : DifferentiableOn ℂ J.oldDefect (fourierStrip R) := by
    rw [funext hDefY]
    exact (newtonLiteralConjugacyDefect_data _ _ _ _ _ Y.path.inTube Y.conjugacy).analytic
  have hDOld (u : ℂ) (hu : u ∈ fourierStrip R) : ‖J.oldDefect u‖ ≤ e := by
    rw [hDefY]
    exact (Y.conjugacy u hu).trans (by linarith)
  have hDP (u : ℂ) (hu : u ∈ fourierStrip R) : ‖I.oldDefect u-J.oldDefect u‖ ≤ E := by
    rw [hDefX,hDefY]
    exact hResidual.conjugacy ⟨u,hu⟩
  have hUR : U < R := lt_of_le_of_lt hS q
  have hTA := (omitted_tangent_column_difference hI hJ hUR z hD₁ hD₂ hAnX hAnY hDP).trans
    (norm_div_gap_le hE hOldGap)
  have hTB := (omitted_column_norm hJ hUR z hD₂ hAnY hDOld).trans (norm_div_gap_le he hOldGap)
  have hSX := X.old.conjugacyDataAt_scaleDefect (μ:=μ) (ν:=ν) P.directionWidth P.residualWidth.le P.p z
  have hSY := Y.old.conjugacyDataAt_scaleDefect (μ:=m) (ν:=n) Q.directionWidth Q.residualWidth.le Q.p z
  let v := stripInclusion hS z
  change I.oldScaleDefect z = (newtonSampleScaleDefect X.old.slowFrame X.old.scaleLog).val v at hSX
  change J.oldScaleDefect z = (newtonSampleScaleDefect Y.old.slowFrame Y.old.scaleLog).val v at hSY
  have hsx : ‖I.oldScaleDefect z‖ ≤ e := by
    rw [hSX]
    exact ((newtonSampleScaleDefect X.old.slowFrame X.old.scaleLog).val.norm_coe_le_norm v).trans X.height
  have hsy : ‖J.oldScaleDefect z‖ ≤ e := by
    rw [hSY]
    exact ((newtonSampleScaleDefect Y.old.slowFrame Y.old.scaleLog).val.norm_coe_le_norm v).trans Y.height
  have hsd : ‖I.oldScaleDefect z-J.oldScaleDefect z‖ ≤ E := by
    rw [hSX,hSY]
    exact ((newtonSampleScaleDefect X.old.slowFrame X.old.scaleLog-
      newtonSampleScaleDefect Y.old.slowFrame Y.old.scaleLog).val.norm_coe_le_norm v).trans hResidual.scale
  let h₀ := newtonFiveWork_lt (s:=s) hw i 0
  let h₁ := newtonFiveWork_lt (s:=s) hw i 1
  have hU1 : U < newtonFiveWork s w i 1 := P.residualWidth.trans h₁
  have hUcost : 1/((newtonFiveWork s w i 1-U)/2) ≤ K :=
    (one_div_le_one_div_of_le (half_pos (sub_pos.mpr h₁)) (by linarith [P.residualWidth])).trans
      ((hCauchy 1).trans hOld)
  have hShift := literal_stage_shifted_slow_pair_from_seed_tube X Y h₀ hU1 (h₀.le.trans ha)
    hPair hXseed hYseed hρ hRoom₀ jets hCK hK ((hCauchy 0).trans hOld) hUcost z
  have hsxF := X.old.conjugacyDataAt_shiftedSlowVector (μ:=μ) (ν:=ν) P.directionWidth P.residualWidth.le P.p z
  have hsyG := Y.old.conjugacyDataAt_shiftedSlowVector (μ:=m) (ν:=n) Q.directionWidth Q.residualWidth.le Q.p z
  have hFG : ‖I.shiftedSlowVector z‖ ≤ K^2 ∧ ‖I.shiftedSlowVector z-J.shiftedSlowVector z‖ ≤ K^15*d := by
    change I.shiftedSlowVector z = _ at hsxF
    change J.shiftedSlowVector z = _ at hsyG
    rw [hsxF,hsyG]
    dsimp only at hShift ⊢
    with_reducible exact hShift
  obtain ⟨hP,hQ,hPQ⟩ := literal_witnessed_physical_budget P Q ht ha hPair hXseed hYseed hρ hRoom₀ jets
    hCK hK hK₀ hOld hE he he hCauchy hDir
  have hi : I.stepIncrement z = newtonPhysicalVariationEval (P.refinedPhysical ht) (stripInclusion hUt z) :=
    P.conjugacy_increment_refined ht hUt hμ hν z
  have hj' : J.stepIncrement z = newtonPhysicalVariationEval (Q.refinedPhysical ht) (stripInclusion hUt z) :=
    Q.conjugacy_increment_refined ht hUt hm hn z
  have hPhys : ‖I.stepIncrement z‖ ≤ M ∧ ‖J.stepIncrement z‖ ≤ M ∧
      ‖I.stepIncrement z-J.stepIncrement z‖ ≤ K^134*(E+e*d) := by
    rw [hi,hj']
    exact ⟨(newtonPhysicalVariationEval_norm_le _ _).trans hP,(newtonPhysicalVariationEval_norm_le _ _).trans hQ,
      (newtonPhysicalVariationEval_norm_le (P.refinedPhysical ht-Q.refinedPhysical ht) _).trans hPQ⟩
  have hPow := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK₀ hOld 46) he
  have hp : ‖newtonDirectionAt I.p z‖ ≤ K^46*e := (newtonDirectionAt_norm I.p z).trans
    ((newtonDirectionRestrict_size P.residualWidth.le P.p).trans (P.directionSize.trans hPow))
  have hq' : ‖newtonDirectionAt J.p z‖ ≤ K^46*e := (newtonDirectionAt_norm J.p z).trans
    ((newtonDirectionRestrict_size Q.residualWidth.le Q.p).trans (Q.directionSize.trans hPow))
  have hpq : ‖newtonDirectionAt I.p z-newtonDirectionAt J.p z‖ ≤ K^130*(E+e*d) := by
    change ‖newtonDirectionAt (newtonDirectionRestrict P.residualWidth.le (P.p-Q.p)) z‖ ≤ _
    rw [← newtonDirectionRestrict_comp_apply ht hUt]
    exact (newtonDirectionAt_norm _ _).trans ((newtonDirectionRestrict_size _ _).trans hDir)
  have htop := X.old.conjugacyDataAt_top P.directionWidth P.residualWidth.le μ ν P.admitted.rows.top
  have htop' := Y.old.conjugacyDataAt_top Q.directionWidth Q.residualWidth.le m n Q.admitted.rows.top
  have hx : I.bareOld z ∈ closedBall c (r-M) := hIX z ▸ hBaseX z
  have hy : J.bareOld z ∈ closedBall c (r-M) := hJY z ▸ hBaseY z
  have hb : ‖I.bareOld z-J.bareOld z‖ ≤ d := by rw [hIX,hJY]; exact hDist z
  have hOut := newton_conjugacy_mixed_mesh_powers hI hJ htop htop' z hK he he₁ hd hE hC hCk A c
    (congrArg NewtonDeckAmbient.G X.map_eq) (congrArg NewtonDeckAmbient.G Y.map_eq)
    (congrArg NewtonDeckAmbient.first X.map_eq) (congrArg NewtonDeckAmbient.first Y.map_eq)
    (ball z) hx hy (second z) (entries z) hb hPhys.1 hPhys.2.1 hPhys.2.2 hp hq' hpq hTA hTB hsx hsy hsd hFG.1 hFG.2
  rw [← P.conjugacy_newDefect_eq hμ hν z,← Q.conjugacy_newDefect_eq hm hn z]
  exact hOut

#print axioms literal_witnessed_mixed_conjugacy

end
end CoupledNewtonData
end BasinCrisis
