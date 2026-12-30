import NT.DynamicalSystems.BasinCrisis.NewtonWitnessedScaleNormalPair
import NT.DynamicalSystems.BasinCrisis.NewtonLiteralMultiplierBounds

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

private theorem normal_inc_restrict_bound {U s D : ℝ} {H : NewtonBlockIncrement U} (h : s ≤ U)
    (hH : NormalBlockBound (newtonIncrementBlock H) D) :
    NormalBlockBound (newtonIncrementBlock (newtonBlockIncrementRestrict h H)) D :=
  ⟨(newtonRestrict_val_norm_le h _).trans hH.lam,(newtonRestrict_val_norm_le h _).trans hH.b,
    (newtonRestrict_val_norm_le h _).trans hH.c,(newtonRestrict_val_norm_le h _).trans hH.a⟩

private theorem normal_inc_restrict_sub {U s : ℝ} (h : s ≤ U) (H J : NewtonBlockIncrement U) :
    newtonBlockIncrementRestrict h (H-J) =
      newtonBlockIncrementRestrict h H-newtonBlockIncrementRestrict h J := by
  rcases H with ⟨a,b,c,d⟩
  rcases J with ⟨e,f,g,t⟩
  simp only [newtonBlockIncrementRestrict,Prod.mk_sub_mk,map_sub]

theorem NewtonScaleNormalPair.restrict {U s α β K e d g : ℝ}
    {F G : NewtonSlowOperatorFrame U α} {F' G' : NewtonSlowOperatorFrame U β}
    {H H' : NewtonBlockIncrement U}
    (B : NewtonScaleNormalPair (K:=K) (e:=e) (d:=d) (g:=g) F G F' G' H H') (h : s ≤ U) :
    NewtonScaleNormalPair (K:=K) (e:=e) (d:=d) (g:=g)
      (F.restrict h) (G.restrict h) (F'.restrict h) (G'.restrict h)
      (newtonBlockIncrementRestrict h H) (newtonBlockIncrementRestrict h H') := by
  have he (F G : NewtonSlowOperatorFrame U α) :
      slowExactIncrement (F.restrict h) (G.restrict h) =
        newtonBlockIncrementRestrict h (slowExactIncrement F G) := rfl
  have he' (F G : NewtonSlowOperatorFrame U β) :
      slowExactIncrement (F.restrict h) (G.restrict h) =
        newtonBlockIncrementRestrict h (slowExactIncrement F G) := rfl
  have hI := normal_inc_restrict_bound h B.incDiff
  have hA := normal_inc_restrict_bound h B.oldErr
  have hM := normal_inc_restrict_bound h B.errDiff
  simp only [normal_inc_restrict_sub] at hI hA hM
  exact ⟨B.oldNorm.restrict h,B.newNorm.restrict h,normal_inc_restrict_bound h B.inc₁,
    normal_inc_restrict_bound h B.inc₂,hI,hA,hM⟩

private theorem logRotation_enlarge {R α β V W : ℝ} {F : NewtonSlowOperatorFrame R α}
    {G : NewtonSlowOperatorFrame R β} (B : NewtonLogRotationInputs F G V) (h : V ≤ W) :
    NewtonLogRotationInputs F G W :=
  ⟨B.normal.mono h,B.slope.trans (mul_le_mul_of_nonneg_left h (by norm_num)),
    B.shifted.trans (mul_le_mul_of_nonneg_left h (by norm_num))⟩

set_option maxHeartbeats 800000 in
/-- The cost of comparing both old and new slow graphs is the raw
normal distance plus one bare phase shift. -/
theorem NewtonScaleNormalPair.rotation_on {U R α β K e d g : ℝ}
    {F G : NewtonSlowOperatorFrame U α} {F' G' : NewtonSlowOperatorFrame U β}
    {H H' : NewtonBlockIncrement U}
    (B : NewtonScaleNormalPair (K:=K) (e:=e) (d:=d) (g:=g) F G F' G' H H')
    (hR : R < U) (hL : F'.L = F.L) (hL' : G'.L = G.L)
    (hK : 2 ≤ K) (hd : 0 ≤ d) (hg : 0 ≤ g) (hsep : |α-β| ≤ d)
    (hgap : 1/((U-R)/2) ≤ K) :
    NewtonLogRotationInputs (F.restrict hR.le) (F'.restrict hR.le) (K^147*(d+g)) ∧
      NewtonLogRotationInputs (G.restrict hR.le) (G'.restrict hR.le) (K^147*(d+g)) := by
  have hK₀ : 0 ≤ K := by linarith
  have hK₁ : 1 ≤ K := by linarith
  let W := d+g
  have hW : 0 ≤ W := add_nonneg hd hg
  have hWd : d ≤ W := le_add_of_nonneg_right hg
  have hgap₀ := half_pos (sub_pos.mpr hR)
  have hS (P : NewtonAnalytic U) (hP : ‖P.val‖ ≤ 1) :
      ‖P.val‖/((U-R)/2)*|α-β| ≤ K^145*W := by
    have h := mul_le_mul hP hgap (div_nonneg (by norm_num) hgap₀.le) (by norm_num : (0:ℝ) ≤ 1)
    have h' : ‖P.val‖/((U-R)/2) ≤ K := by
      rw [show ‖P.val‖/((U-R)/2)=‖P.val‖*(1/((U-R)/2)) by ring]
      simpa only [one_mul] using h
    have hPow : K ≤ K^145 := by
      simpa only [pow_one] using (pow_le_pow_right₀ hK₁ (show 1 ≤ 145 by decide))
    exact (mul_le_mul h' hsep (abs_nonneg _) hK₀).trans
      (mul_le_mul hPow hWd hd (pow_nonneg hK₀ 145))
  have hOld : K^20*d ≤ K^145*W :=
    mul_le_mul (pow_le_pow_right₀ hK₁ (by decide)) hWd hd (pow_nonneg hK₀ _)
  have hSum : 2*(K^145*W) ≤ K^147*W := by
    calc
      _ ≤ K*(K^145*W) := mul_le_mul_of_nonneg_right hK (mul_nonneg (pow_nonneg hK₀ 145) hW)
      _ = K^146*W := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK₁ (by decide)) hW
  have hf := hS F'.P (F'.small.trans (by norm_num))
  have hg' := hS G'.P (G'.small.trans (by norm_num))
  have hfCap : K^20*d+‖F'.P.val‖/((U-R)/2)*|α-β| ≤ K^147*(d+g) := by
    exact (add_le_add hOld hf).trans ((show K^145*W+K^145*W ≤ 2*(K^145*W) by ring_nf; exact le_rfl).trans hSum)
  have hgCap : K^145*(d+g)+‖G'.P.val‖/((U-R)/2)*|α-β| ≤ K^147*(d+g) := by
    exact (add_le_add (le_refl (K^145*W)) hg').trans ((show K^145*W+K^145*W ≤ 2*(K^145*W) by ring_nf; exact le_rfl).trans hSum)
  exact ⟨logRotation_enlarge (slow_log_inputs_rotation hR F F' hL B.oldNorm) hfCap,
    logRotation_enlarge (slow_log_inputs_rotation hR G G' hL' B.newNorm) hgCap⟩

/-- Restriction keeps the value of the multiplier prediction
error, since the frozen block and its linearized response restrict
together. -/
theorem multiplier_prediction_error_restrict {U s α : ℝ} (h : s ≤ U)
    (F G : NewtonSlowOperatorFrame U α) (H : NewtonBlockIncrement U) (z : fourierStrip s) :
    newtonMultiplierPredictionError (F.restrict h) (G.restrict h) (newtonBlockIncrementRestrict h H) z =
      newtonMultiplierPredictionError F G H (stripInclusion h z) := by
  unfold newtonMultiplierPredictionError
  rw [F.logBlockResponse_restrict]
  rfl

#print axioms NewtonScaleNormalPair.restrict
#print axioms NewtonScaleNormalPair.rotation_on
#print axioms multiplier_prediction_error_restrict

end
end CoupledNewtonData
end BasinCrisis
