import NT.DynamicalSystems.BasinCrisis.NewtonLogRotationInputs
import NT.DynamicalSystems.BasinCrisis.NewtonSlopeResponseRotationBounds
import NT.DynamicalSystems.BasinCrisis.NewtonLiteralHeightTransport

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

theorem newtonBlockIncrement_bound_restrict {R s d : ℝ} {H : NewtonBlockIncrement R}
    (h : NormalBlockBound (newtonIncrementBlock H) d) (r : s ≤ R) :
    NormalBlockBound (newtonIncrementBlock (newtonBlockIncrementRestrict r H)) d :=
  ⟨(newtonRestrict_val_norm_le r _).trans h.lam,(newtonRestrict_val_norm_le r _).trans h.b,
    (newtonRestrict_val_norm_le r _).trans h.c,(newtonRestrict_val_norm_le r _).trans h.a⟩

theorem newtonBlockIncrementRestrict_sub {R s : ℝ} (r : s ≤ R) (H K : NewtonBlockIncrement R) :
    newtonBlockIncrementRestrict r (H-K) =
      newtonBlockIncrementRestrict r H-newtonBlockIncrementRestrict r K := by
  refine Prod.ext (map_sub _ _ _) (Prod.ext (map_sub _ _ _) (Prod.ext (map_sub _ _ _) (map_sub _ _ _)))

private theorem force_norm_le_two {s α d : ℝ} {K : NewtonBlockIncrement s}
    (G : NewtonSlowOperatorFrame s α) (hk : NormalBlockBound (newtonIncrementBlock K) d) :
    ‖(G.force K).val‖ ≤ 2*d := by
  rw [G.force_apply]
  exact (norm_slowLinearForcing hk G.small).trans (by have := (norm_nonneg _).trans hk.lam; linarith)

private theorem slope_norm_le_two {s α d : ℝ} {K : NewtonBlockIncrement s}
    (G : NewtonSlowOperatorFrame s α) (hk : NormalBlockBound (newtonIncrementBlock K) d) :
    ‖(G.slopeResponse K).val‖ ≤ 2*d :=
  (G.slopeResponse_bound K hk).trans (by have := (norm_nonneg _).trans hk.lam; linarith)

theorem NewtonLogRotationInputs.force_difference {s α β V d E : ℝ}
    {F : NewtonSlowOperatorFrame s α} {G : NewtonSlowOperatorFrame s β}
    (h : NewtonLogRotationInputs F G V) {H K : NewtonBlockIncrement s}
    (hk : NormalBlockBound (newtonIncrementBlock K) d)
    (he : NormalBlockBound (newtonIncrementBlock (H-K)) E) :
    ‖(F.force H-G.force K).val‖ ≤ 2*E+5*d*V := by
  let p := F.P.val
  let q := G.P.val
  let p' := stripShift α p
  let q' := stripShift β q
  have hp' : ‖p'‖ ≤ 1/4 := (stripShift_norm_le α p).trans F.small
  have hpp : ‖p'*p‖ ≤ 1/16 := (norm_mul_le _ _).trans
    ((mul_le_mul hp' F.small (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))
  have hqp : ‖p'*p-q'*q‖ ≤ V :=
    (strip_product_difference hp' G.small h.shifted h.slope).trans (by ring_nf; rfl)
  have ha := strip_product_difference hp' hk.a h.shifted he.a
  have hl := strip_product_difference F.small hk.lam h.slope he.lam
  have hc := strip_product_difference hpp hk.c hqp he.c
  have hb : ‖H.2.1.val-K.2.1.val‖ ≤ E := he.b
  have hE : 0 ≤ E := (norm_nonneg _).trans hb
  change ‖p'*H.2.2.2.val-H.2.1.val-p*H.1.val+p'*p*H.2.2.1.val -
    (q'*K.2.2.2.val-K.2.1.val-q*K.1.val+q'*q*K.2.2.1.val)‖ ≤ _
  rw [show p'*H.2.2.2.val-H.2.1.val-p*H.1.val+p'*p*H.2.2.1.val -
      (q'*K.2.2.2.val-K.2.1.val-q*K.1.val+q'*q*K.2.2.1.val) =
      (p'*H.2.2.2.val-q'*K.2.2.2.val) - (H.2.1.val-K.2.1.val) -
        (p*H.1.val-q*K.1.val) + (p'*p*H.2.2.1.val-q'*q*K.2.2.1.val) by ring]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ha hb)) hl))
    hc).trans (by linarith))

theorem NewtonLogRotationInputs.affine_forcing {s α β V d E : ℝ}
    {F : NewtonSlowOperatorFrame s α} {G : NewtonSlowOperatorFrame s β}
    (h : NewtonLogRotationInputs F G V) {H K : NewtonBlockIncrement s}
    (hk : NormalBlockBound (newtonIncrementBlock K) d)
    (he : NormalBlockBound (newtonIncrementBlock (H-K)) E) :
    ‖(F.invFast*F.force H-G.invFast*G.force K).val‖ ≤ 4*E+26*d*V := by
  exact (strip_product_difference (newtonInvFast_norm_le_two F) (force_norm_le_two G hk)
    h.inverse_multipliers.1 (h.force_difference hk he)).trans (by ring_nf; rfl)

private def logNumerator {s α : ℝ} (F : NewtonSlowOperatorFrame s α)
    (H : NewtonBlockIncrement s) : StripFunction s :=
  H.2.2.2.val+F.P.val*H.2.2.1.val+F.N.c.val*(F.slopeResponse H).val

theorem NewtonLogRotationInputs.log_response_of_slope {s α β V d E W : ℝ}
    {F : NewtonSlowOperatorFrame s α} {G : NewtonSlowOperatorFrame s β}
    (h : NewtonLogRotationInputs F G V) {H K : NewtonBlockIncrement s}
    (hk : NormalBlockBound (newtonIncrementBlock K) d)
    (he : NormalBlockBound (newtonIncrementBlock (H-K)) E)
    (hW : ‖(F.slopeResponse H-G.slopeResponse K).val‖ ≤ W) :
    ‖(F.logBlockResponse H-G.logBlockResponse K).val‖ ≤ 4*E+24*d*V+W/4 := by
  have hd : 0 ≤ d := (norm_nonneg _).trans hk.lam
  have hE : 0 ≤ E := (norm_nonneg _).trans he.a
  have hg := slope_norm_le_two G hk
  have hP := strip_product_difference F.small hk.c h.slope he.c
  have hQ := strip_product_difference (NewtonSlowOperatorFrame_c_bound F) hg h.normal.c hW
  have hG : ‖logNumerator G K‖ ≤ 2*d := by
    have hM {a b : StripFunction s} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) :
        ‖a*b‖ ≤ A*B :=
      (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))
    change ‖K.2.2.2.val+G.P.val*K.2.2.1.val+G.N.c.val*(G.slopeResponse K).val‖ ≤ _
    exact (norm_add_le _ _).trans ((add_le_add
      ((norm_add_le _ _).trans (add_le_add hk.a (hM G.small hk.c)))
      (hM (NewtonSlowOperatorFrame_c_bound G) hg)).trans (by linarith))
  have hn : ‖logNumerator F H-logNumerator G K‖ ≤ 2*E+4*d*V+W/8 := by
    rw [show logNumerator F H-logNumerator G K = (H.2.2.2.val-K.2.2.2.val)+
      (F.P.val*H.2.2.1.val-G.P.val*K.2.2.1.val)+
      (F.N.c.val*(F.slopeResponse H).val-G.N.c.val*(G.slopeResponse K).val) by
      unfold logNumerator
      ring]
    exact (norm_add_le _ _).trans ((add_le_add
      ((norm_add_le _ _).trans (add_le_add he.a hP)) hQ).trans (by linarith))
  change ‖F.invSlow.val*logNumerator F H-G.invSlow.val*logNumerator G K‖ ≤ _
  exact (strip_product_difference (newtonInvSlow_norm_le_two F) hG
    h.inverse_multipliers.2 hn).trans (by ring_nf; rfl)

set_option maxHeartbeats 750000 in
/-- A two-gap comparison of the actual logarithmic responses. Frozen
block differences and the predicted direction differences are measured
on the outer strip. The first gap compares the translated slope and
the second gap translates the old affine solution. -/
theorem slow_log_response_rotation_variation {R t s α β D d E : ℝ}
    (ht : t < R) (hs : s < t)
    (F : NewtonSlowOperatorFrame R α) (G : NewtonSlowOperatorFrame R β) (hL : G.L = F.L)
    (hD : NewtonNormalDifferenceBound F.N G.N D) {H K : NewtonBlockIncrement R}
    (hk : NormalBlockBound (newtonIncrementBlock K) d)
    (he : NormalBlockBound (newtonIncrementBlock (H-K)) E) :
    ‖(newtonRestrict (hs.trans ht).le (F.logBlockResponse H-G.logBlockResponse K)).val‖ ≤
      8*E + 64*d*(D+‖G.P.val‖/((R-t)/2)*|α-β|+(((t-s)/2)⁻¹)*|α-β|) := by
  let F' := F.restrict ht.le
  let G' := G.restrict ht.le
  let H' := newtonBlockIncrementRestrict ht.le H
  let K' := newtonBlockIncrementRestrict ht.le K
  let V := D+‖G.P.val‖/((R-t)/2)*|α-β|
  let B := (((t-s)/2)⁻¹)*|α-β|
  have hV : NewtonLogRotationInputs F' G' V := slow_log_inputs_rotation ht F G hL hD
  have hV₀ := hV.normal.nonneg
  have hd : 0 ≤ d := (norm_nonneg _).trans hk.lam
  have hE : 0 ≤ E := (norm_nonneg _).trans he.lam
  have hgap := half_pos (sub_pos.mpr hs)
  have hB : 0 ≤ B := by unfold B; positivity
  have hk' : NormalBlockBound (newtonIncrementBlock K') d := newtonBlockIncrement_bound_restrict hk ht.le
  have he' : NormalBlockBound (newtonIncrementBlock (H'-K')) E := by
    unfold H' K'
    rw [← newtonBlockIncrementRestrict_sub]
    exact newtonBlockIncrement_bound_restrict he ht.le
  have hslope := F'.slopeResponse_rotation_variation hs G' H' K'
  have hG' := slope_norm_le_two G' hk'
  set W := 8*E+132*d*V+2*d*B
  have hW : ‖(newtonRestrict hs.le (F'.slopeResponse H'-G'.slopeResponse K')).val‖ ≤ W := by
    have hcoef : ‖(F'.invFast*F'.nSlow-G'.invFast*G'.nSlow).val‖*‖(G'.slopeResponse K').val‖ ≤
        (20*V)*(2*d) :=
      mul_le_mul hV.affine_coefficient hG' (norm_nonneg _) (by positivity)
    have htrans : (1/2:ℝ)*(‖(G'.slopeResponse K').val‖/((t-s)/2))*|α-β| ≤
        (1/2)*(2*d)*B := by
      calc
        _ = (1/2)*‖(G'.slopeResponse K').val‖*B := by unfold B; ring
        _ ≤ (1/2)*(2*d)*B :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG' (by norm_num)) hB
    calc
      _ ≤ 2*((4*E+26*d*V)+(20*V)*(2*d)+(1/2)*(2*d)*B) := hslope.trans
        (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hV.affine_forcing hk' he') hcoef) htrans)
          (by norm_num))
      _ = W := by unfold W; ring
  have hk'' := newtonBlockIncrement_bound_restrict hk' hs.le
  have he'' := newtonBlockIncrement_bound_restrict he' hs.le
  rw [newtonBlockIncrementRestrict_sub] at he''
  have hW' : ‖((F'.restrict hs.le).slopeResponse (newtonBlockIncrementRestrict hs.le H')-
        (G'.restrict hs.le).slopeResponse (newtonBlockIncrementRestrict hs.le K')).val‖ ≤ W := by
    rw [F'.slopeResponse_restrict,G'.slopeResponse_restrict,← map_sub]
    exact hW
  have hout := (hV.restrict hs.le).log_response_of_slope hk'' he'' hW'
  rw [F'.logBlockResponse_restrict,G'.logBlockResponse_restrict,← map_sub] at hout
  unfold F' G' H' K' at hout
  rw [F.logBlockResponse_restrict,G.logBlockResponse_restrict,← map_sub,newtonRestrict_comp_apply] at hout
  change _ ≤ 8*E+64*d*(V+B)
  exact hout.trans (by
    unfold W
    nlinarith [mul_nonneg hd hV₀,mul_nonneg hd hB])

#print axioms NewtonLogRotationInputs.force_difference
#print axioms NewtonLogRotationInputs.affine_forcing
#print axioms NewtonLogRotationInputs.log_response_of_slope
#print axioms slow_log_response_rotation_variation

end
end CoupledNewtonData
end BasinCrisis
