import NT.DynamicalSystems.BasinCrisis.NewtonScaleMultiplierScalarBudget

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

private theorem restrict_scale_solved_row {U R α : ℝ} (h : R ≤ U) (F : NewtonSlowOperatorFrame U α)
    (H : NewtonBlockIncrement U) (u η : NewtonAnalytic U)
    (hRow : newtonCohomology U α η+F.logBlockResponse H = -newtonSampleScaleDefect F u) :
    newtonCohomology R α (newtonRestrict h η)+(F.restrict h).logBlockResponse (newtonBlockIncrementRestrict h H) =
      -newtonSampleScaleDefect (F.restrict h) (newtonRestrict h u) := by
  rw [F.logBlockResponse_restrict,← newtonRestrict_cohomology,← newtonSampleScaleDefect_restrict,
    ← map_add,← map_neg,hRow]

private theorem scale_multiplier_finish {L e g d M V : ℝ}
    (hL : 1024 ≤ L) (he : 0 ≤ e) (he₁ : e ≤ 1) (hg : 0 ≤ g)
    (hd : 0 ≤ d) (hed : e*d ≤ g) (hM : 0 ≤ M) (hMc : M ≤ L*e)
    (hV₀ : 0 ≤ V) (hV : V ≤ L*(d+g)) :
    (4*M*(L^3*g)+16*M^2*(2*V))+(2*(L^6*(e*g))+4*(L^3*e^2)*(2*V)) ≤ L^7*(e*g) := by
  have hL₀ : 0 ≤ L := by linarith
  have hL₁ : 1 ≤ L := by linarith
  let W := e*g
  have hW : 0 ≤ W := mul_nonneg he hg
  have hEv : e^2*(d+g) ≤ 2*W := by
    have h₁ := mul_le_mul_of_nonneg_left hed he
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he₁ he) hg
    dsimp only [W]
    nlinarith only [h₁,h₂]
  have a₁ : 4*M*(L^3*g) ≤ 4*(L^4*W) := by
    calc
      _ ≤ 4*(L*e)*(L^3*g) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hMc (by norm_num)) (mul_nonneg (pow_nonneg hL₀ _) hg)
      _ = _ := by unfold W; ring
  have a₂ : 16*M^2*(2*V) ≤ 64*(L^3*W) := by
    calc
      _ ≤ 16*(L*e)^2*(2*(L*(d+g))) := by gcongr
      _ = (32*L^3)*(e^2*(d+g)) := by ring
      _ ≤ (32*L^3)*(2*W) := mul_le_mul_of_nonneg_left hEv (mul_nonneg (by norm_num) (pow_nonneg hL₀ _))
      _ = _ := by ring
  have a₃ : 4*(L^3*e^2)*(2*V) ≤ 16*(L^4*W) := by
    calc
      _ ≤ 4*(L^3*e^2)*(2*(L*(d+g))) := by gcongr
      _ = (8*L^4)*(e^2*(d+g)) := by ring
      _ ≤ (8*L^4)*(2*W) := mul_le_mul_of_nonneg_left hEv (mul_nonneg (by norm_num) (pow_nonneg hL₀ _))
      _ = _ := by ring
  have h₃ : L^3*W ≤ L^6*W :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL₁ (by decide)) hW
  have h₄ : L^4*W ≤ L^6*W :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL₁ (by decide)) hW
  calc
    _ ≤ 86*(L^6*W) := by change _ ≤ _; linarith only [a₁,a₂,a₃,h₃,h₄]
    _ ≤ L*(L^6*W) := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (pow_nonneg hL₀ _) hW)
    _ = _ := by unfold W; ring

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 4400 in
/-- Two smaller response strips suffice for the mixed scale Taylor
estimate. The finite multiplier increment is small on the original
strip; the cap retains the product of the old error and the mixed
linear weight. -/
theorem mixed_scale_residual_on_refined_strip
    {U R T S α β K e d g : ℝ}
    {F G : NewtonSlowOperatorFrame U α} {F' G' : NewtonSlowOperatorFrame U β}
    {H H' : NewtonBlockIncrement U}
    (B : NewtonScaleNormalPair (K:=K) (e:=e) (d:=d) (g:=g) F G F' G' H H')
    (hR : R < U) (hT : T < R) (hS : S < T)
    (hL : F'.L = F.L) (hL' : G'.L = G.L) (hK : 2 ≤ K)
    (he : 0 ≤ e) (he₁ : e ≤ 1) (hd : 0 ≤ d) (hg : 0 ≤ g) (hed : e*d ≤ g) (hsep : |α-β| ≤ d)
    (hRU : 1/((U-R)/2) ≤ K) (hTR : 1/((R-T)/2) ≤ K) (hST : 1/((T-S)/2) ≤ K)
    (hSmall : K^57*e ≤ 11/32)
    (u v η ζ : NewtonAnalytic U)
    (hFrow : newtonCohomology U α η+F.logBlockResponse H = -newtonSampleScaleDefect F u)
    (hGrow : newtonCohomology U β ζ+F'.logBlockResponse H' = -newtonSampleScaleDefect F' v)
    (z : fourierStrip S) :
    let w := stripInclusion ((hS.trans hT).trans hR).le z
    ‖(newtonSampleScaleDefect G (u+η)).val w-(newtonSampleScaleDefect G' (v+ζ)).val w‖ ≤
      K^1820*(e*g) := by
  intro w
  let r := hR.le
  let FR := F.restrict r
  let GR := G.restrict r
  let FR' := F'.restrict r
  let GR' := G'.restrict r
  let HR := newtonBlockIncrementRestrict r H
  let HR' := newtonBlockIncrementRestrict r H'
  let B' := B.restrict r
  let w' := stripInclusion (hS.trans hT).le z
  let V := K^147*(d+g)
  let A := K^56*e
  let E := K^253*g
  let A₀ := K^110*e^2
  let E₀ := K^252*(e*g)
  let C₁ := ((R-T)/2)⁻¹*|α-β|
  let C₂ := ((T-S)/2)⁻¹*|α-β|
  let P₀ := ‖FR'.P.val‖/((R-T)/2)*|α-β|
  let L := K^260
  let M := K^57*e
  have hK₀ : 0 ≤ K := by linarith
  have hK₁ : 1 ≤ K := by linarith
  have hL₁ : 1024 ≤ L := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hK 10
    norm_num at h
    exact h.trans (pow_le_pow_right₀ hK₁ (by decide))
  have hL₀ : 0 ≤ L := by linarith
  have hv : 0 ≤ e*g := mul_nonneg he hg
  have hMul {p q : ℕ} {x : ℝ} (hx : 0 ≤ x) (h : p ≤ q) : K^p*x ≤ K^q*x :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK₁ h) hx
  have hVcap : V ≤ L*(d+g) := hMul (add_nonneg hd hg) (by decide)
  have hAcap : A ≤ L*e := hMul he (by decide)
  have hEcap : E ≤ L*g := hMul hg (by decide)
  have hAcap' : A₀ ≤ L*e^2 := hMul (sq_nonneg e) (by decide)
  have hEcap' : E₀ ≤ L*(e*g) := hMul hv (by decide)
  have hKd : K*d ≤ L*d := by simpa only [pow_one] using hMul hd (show 1 ≤ 260 by decide)
  have hB₁₀ : 0 ≤ C₁ := mul_nonneg (inv_nonneg.mpr (half_pos (sub_pos.mpr hT)).le) (abs_nonneg _)
  have hB₂₀ : 0 ≤ C₂ := mul_nonneg (inv_nonneg.mpr (half_pos (sub_pos.mpr hS)).le) (abs_nonneg _)
  have hP₀ : 0 ≤ P₀ := by
    have h := (half_pos (sub_pos.mpr hT)).le
    unfold P₀
    positivity
  have hC₁ : C₁ ≤ K*d := mul_le_mul (by simpa only [one_div] using hTR) hsep (abs_nonneg _) hK₀
  have hC₂ : C₂ ≤ K*d := mul_le_mul (by simpa only [one_div] using hST) hsep (abs_nonneg _) hK₀
  have hP : P₀ ≤ K*d := by
    have hp : ‖FR'.P.val‖/((R-T)/2) ≤ 1/((R-T)/2) :=
      div_le_div_of_nonneg_right (FR'.small.trans (by norm_num)) (half_pos (sub_pos.mpr hT)).le
    exact mul_le_mul (hp.trans hTR) hsep (abs_nonneg _) hK₀
  have hCaps := scale_multiplier_scalar_caps hL₁ he he₁ hd hg hed
    (mul_nonneg (pow_nonneg hK₀ 147) (add_nonneg hd hg))
    (mul_nonneg (pow_nonneg hK₀ _) he) (mul_nonneg (pow_nonneg hK₀ _) hg)
    (mul_nonneg (pow_nonneg hK₀ _) (sq_nonneg e)) (mul_nonneg (pow_nonneg hK₀ _) hv)
    hB₁₀ hB₂₀ hP₀ hVcap hAcap hEcap hAcap' hEcap' (hC₁.trans hKd) (hC₂.trans hKd) (hP.trans hKd)
  dsimp only at hCaps
  obtain ⟨hRo,hRn⟩ := B.rotation_on hR hL hL' hK hd hg hsep hRU
  have hLR : FR'.L = FR.L := hL
  have hPred := slow_actual_multiplier_prediction_rotation hT hS hLR hRo hRn
    B'.inc₁ B'.inc₂ B'.incDiff HR HR' B'.oldErr B'.errDiff z
  dsimp only at hPred
  have hPred' := hPred.trans hCaps.2.1
  have hOld := (slow_multiplier_prediction_error_absolute FR' GR' HR' B'.inc₂ B'.oldErr w').trans hCaps.2.2
  have hv₁ := slow_multiplier_finite_size FR GR B'.inc₁
  have hv₂ := slow_multiplier_finite_size FR' GR' B'.inc₂
  have hM₀ : 0 ≤ M := mul_nonneg (pow_nonneg hK₀ _) he
  have hMv : 2*A ≤ M := by
    calc
      _ ≤ K*A := mul_le_mul_of_nonneg_right hK (mul_nonneg (pow_nonneg hK₀ 56) he)
      _ = _ := by unfold A M; ring
  have hW₁ := (((GR.nSlow-FR.nSlow).val.norm_coe_le_norm w').trans hv₁).trans hMv
  have hW₂ := (((GR'.nSlow-FR'.nSlow).val.norm_coe_le_norm w').trans hv₂).trans hMv
  have hBase := ((FR.nSlow-FR'.nSlow).val.norm_coe_le_norm w').trans (hRo.multipliers.2.trans
    (mul_le_mul_of_nonneg_left hVcap (by norm_num)))
  have hFin := slow_multiplier_finite_rotation (hS.trans hT) hRo hRn B'.inc₂ B'.incDiff
  have hsm : (((R-S)/2)⁻¹)*|α-β| ≤ C₂ := by
    simp only [C₂,← one_div]
    exact mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (half_pos (sub_pos.mpr hS)) (by linarith)) (abs_nonneg _)
  have hFin' := hFin.trans ((add_le_add (le_refl (3*E+22*A*V))
    (mul_le_mul_of_nonneg_left hsm (mul_nonneg (pow_nonneg hK₀ _) he))).trans hCaps.1)
  let uR := newtonRestrict r u
  let vR := newtonRestrict r v
  let ηR := newtonRestrict r η
  let ζR := newtonRestrict r ζ
  have hScale := newton_actual_scale_mixed_bound FR GR FR' GR' uR vR ηR ζR HR HR'
    (restrict_scale_solved_row r F H u η hFrow) (restrict_scale_solved_row r F' H' v ζ hGrow)
    w' hSmall hW₁ hW₂
  have hScale' :
      ‖(newtonSampleScaleDefect GR (uR+ηR)).val w'-(newtonSampleScaleDefect GR' (vR+ζR)).val w'‖ ≤
      (4*M*(L^3*g)+16*M^2*(2*(L*(d+g))))+(2*(L^6*(e*g))+4*(L^3*e^2)*(2*(L*(d+g)))) := by
    dsimp only at hScale
    apply hScale.trans
    refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) ?_) (add_le_add ?_ ?_)
    · exact (((newtonRestrict (hS.trans hT).le ((GR.nSlow-FR.nSlow)-(GR'.nSlow-FR'.nSlow))).val.norm_coe_le_norm z).trans hFin')
    · exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hW₂ 2) (by norm_num))
        hBase (norm_nonneg _) (by positivity)
    · exact mul_le_mul_of_nonneg_left hPred' (by norm_num)
    · exact mul_le_mul (mul_le_mul_of_nonneg_left hOld (by norm_num)) hBase (norm_nonneg _) (by positivity)
  have hOut := hScale'.trans (scale_multiplier_finish hL₁ he he₁ hg hd hed hM₀
    (hMul he (show 57 ≤ 260 by decide)) (mul_nonneg hL₀ (add_nonneg hd hg)) le_rfl)
  change ‖(newtonSampleScaleDefect GR (uR+ηR)).val w'-(newtonSampleScaleDefect GR' (vR+ζR)).val w'‖ ≤ _ at hOut
  unfold GR GR' uR ηR vR ζR at hOut
  rw [← map_add,← map_add,← newtonSampleScaleDefect_restrict,← newtonSampleScaleDefect_restrict] at hOut
  have hPower : L^7*(e*g)=K^1820*(e*g) := by unfold L; ring
  exact hOut.trans_eq hPower

#print axioms mixed_scale_residual_on_refined_strip

end
end CoupledNewtonData
end BasinCrisis
