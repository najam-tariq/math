import NT.DynamicalSystems.BasinCrisis.NewtonPredictedJetVariation
import NT.DynamicalSystems.BasinCrisis.NewtonPhysicalDirectionVariation
import NT.DynamicalSystems.BasinCrisis.NewtonRetainedPairLossBudget
import NT.DynamicalSystems.BasinCrisis.NewtonWitnessedDifferenceSolve

namespace BasinCrisis
namespace CoupledNewtonData

open Set Metric

noncomputable section

theorem newtonPhysicalVariationSize_embed_le {T : ℝ} (p : NewtonPhysicalVariation T) :
    newtonVectorSup p.1 ≤ newtonPhysicalVariationSize p :=
  le_max_left _ _

theorem newtonPhysicalVariationMap_norm_le {T K : ℝ}
    (u : NewtonAnalyticVector T) (P a : NewtonAnalytic T)
    (hK : 1 ≤ K) (hu : newtonVectorSup u ≤ K) (hP : ‖P.val‖ ≤ K) (ha : ‖a.val‖ ≤ K)
    (p : NewtonDirections (NewtonAnalytic T)) :
    newtonPhysicalVariationSize (newtonPhysicalVariationMap u P a p) ≤
      (1+K+K^2)*newtonDirectionSize p := by
  have h := newton_physical_direction_variation u u P P a a p 0 hK hu hP ha ha
    (F:=0) (W:=0) (E:=newtonDirectionSize p)
    (by simp [newtonVectorSup]) (by simp) (by simp) (by simp [newtonDirectionSize]) (by simp)
  simpa using h

private theorem norm_strip_product_bound {s a b : ℝ} {u v : StripFunction s}
    (hu : ‖u‖ ≤ a) (hv : ‖v‖ ≤ b) : ‖u*v‖ ≤ a*b :=
  (norm_mul_le _ _).trans (mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu))

private theorem moving_entry_prediction_size {s K Q : ℝ}
    {k a p dt da dp du : StripFunction s} (hk : ‖k‖ ≤ K) (ha : ‖a‖ ≤ K) (hp : ‖p‖ ≤ K)
    (ht : ‖dt‖ ≤ Q) (hda : ‖da‖ ≤ Q) (hdp : ‖dp‖ ≤ Q) (hdu : ‖du‖ ≤ Q) :
    ‖movingNormalEntryVariation k a p dt da dp du‖ ≤ (1+K^2)^2*Q := by
  have hm := norm_strip_product_bound hk ha
  have h := norm_strip_product_bound (norm_strip_product_bound hk hp)
    ((norm_sub_le _ _).trans (add_le_add hda (norm_strip_product_bound hm ht)))
  unfold movingNormalEntryVariation frameRatioVariation
  rw [show k*(da-(k*a)*dt)*p=(k*p)*(da-(k*a)*dt) by ring]
  exact ((norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add hdu (norm_strip_product_bound hm hdp))) h)).trans_eq (by ring)

theorem ambient_prediction_size_from_jets {T s α K W : ℝ}
    (I : NewtonAmbientLogInputs T s α) (hs : s < T) (p : NewtonDirections (NewtonAnalytic T))
    (hk : ‖I.k.val‖ ≤ K) (hF : MovingFrameBound (newtonFrameStripValues I.tangent I.fast I.slow) K)
    (hW : MovingFrameBound (newtonFrameStripValues (I.deltaTangent hs p) (I.deltaFast hs p)
      (I.deltaSlow hs p)) W) :
    NormalBlockBound (newtonIncrementBlock (I.prediction hs p)) ((1+K^2)^2*W) := by
  unfold NewtonAmbientLogInputs.prediction
  rw [newtonNormalPrediction_apply]
  exact ⟨moving_entry_prediction_size hk hF.tangent.2.1 hF.fast.1 hW.tangent.1
      hW.tangent.2.1 hW.fast.1 hW.fast.2.1,
    moving_entry_prediction_size hk hF.tangent.2.1 hF.slow.1 hW.tangent.1
      hW.tangent.2.1 hW.slow.1 hW.slow.2.1,
    moving_entry_prediction_size hk hF.tangent.2.2 hF.fast.1 hW.tangent.1
      hW.tangent.2.2 hW.fast.1 hW.fast.2.2,
    moving_entry_prediction_size hk hF.tangent.2.2 hF.slow.1 hW.tangent.1
      hW.tangent.2.2 hW.slow.1 hW.slow.2.2⟩

theorem normalBlockBound_mono {A : Type*} [Norm A] {X : NormalBlock A} {d e : ℝ}
    (h : NormalBlockBound X d) (hde : d ≤ e) : NormalBlockBound X e :=
  ⟨h.lam.trans hde,h.b.trans hde,h.c.trans hde,h.a.trans hde⟩

private theorem power_weaken {K c d : ℝ} (hK : 1 ≤ K) (hd : 0 ≤ d) {n m : ℕ}
    (hn : n ≤ m) (hc : c ≤ K^n*d) : c ≤ K^m*d :=
  hc.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK hn) hd)

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 2400 in
/-- The two old log operators acting on the same older direction.
Only the old direction size multiplies the ambient-path and frame
changes in this bound. -/
theorem ambient_same_direction_log_rotation_powers {T t H v s α β K d P : ℝ}
    (I : NewtonAmbientLogInputs T H α) (J : NewtonAmbientLogInputs T H β)
    (ht : t < T) (hHt : H < t) (hv : v < H) (hs : s < v)
    (a : NewtonDirections (NewtonAnalytic T)) (hL : J.F.L = I.F.L)
    (hK : 2 ≤ K) (hd : 0 ≤ d) (hθ : |α-β| ≤ d) (hP : 0 ≤ P)
    (hDt : 1/((T-t)/2) ≤ K) (hDt' : 1/((t-H)/2) ≤ K) (hDH : 1/((T-H)/2) ≤ K)
    (hG₁ : 1/((H-v)/2) ≤ K) (hG₂ : 1/((v-s)/2) ≤ K)
    (hD : NewtonNormalDifferenceBound I.F.N J.F.N (K^18*d))
    (hk : ‖I.k.val‖ ≤ K) (hl : ‖J.k.val‖ ≤ K) (hkl : ‖(I.k-J.k).val‖ ≤ K^12*d)
    (hX : MovingFrameBound (newtonFrameStripValues I.tangent I.fast I.slow) K)
    (hY : MovingFrameBound (newtonFrameStripValues J.tangent J.fast J.slow) K)
    (hF : MovingFrameBound ((newtonFrameStripValues I.tangent I.fast I.slow).delta
      (newtonFrameStripValues J.tangent J.fast J.slow)) (K^12*d))
    (hE : newtonVectorSup (I.embed a-J.embed a) ≤ K^15*d*P)
    (hOld : newtonVectorSup (J.embed a) ≤ K^3*P)
    (hJet : MovingFrameBound (newtonFrameStripValues (J.deltaTangent (hHt.trans ht) a)
      (J.deltaFast (hHt.trans ht) a) (J.deltaSlow (hHt.trans ht) a)) (K^4*P))
    (hC : newtonVectorSup (I.deltaFast (hHt.trans ht) a-J.deltaFast (hHt.trans ht) a) ≤ K^17*d*P ∧
      newtonVectorSup (I.deltaSlow (hHt.trans ht) a-J.deltaSlow (hHt.trans ht) a) ≤ K^17*d*P) :
    ‖(newtonRestrict (hs.trans hv).le (I.response (hHt.trans ht) a-J.response (hHt.trans ht) a)).val‖ ≤
      K^36*d*P := by
  have hK₀ : 0 ≤ K := by linarith
  have hK₁ : 1 ≤ K := by linarith
  have hBase : 0 ≤ d*P := mul_nonneg hd hP
  have hTw : (2:ℝ) ≤ K := hK
  have hPow₂ : (4:ℝ) ≤ K^2 := by nlinarith
  have hPow₃ : (8:ℝ) ≤ K^3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hK 3
    norm_num at h
    exact h
  have hPow₆ : (64:ℝ) ≤ K^6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hK 6
    norm_num at h
    exact h
  have hPow₇ : (128:ℝ) ≤ K^7 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hK 7
    norm_num at h
    exact h
  have hUp : 1+K^2 ≤ 2*K^2 := by nlinarith
  have hUp' : (1+K^2)^2 ≤ 4*K^4 :=
    ((pow_le_pow_left₀ (by positivity : 0 ≤ 1+K^2) hUp 2)).trans_eq (by ring)
  have hE₁ : newtonVectorSup (I.embed a-J.embed a)/((T-H)/2) ≤ K^16*d*P := by
    rw [div_eq_mul_inv]
    have h := mul_le_mul hE (by simpa [one_div] using hDH) (inv_nonneg.mpr (half_pos (sub_pos.mpr (hHt.trans ht))).le) (by positivity)
    exact h.trans_eq (by ring)
  have hE₂ : (newtonVectorSup (J.embed a)/((T-t)/2)/((t-H)/2))*|α-β| ≤ K^5*(d*P) := by
    rw [div_eq_mul_inv,div_eq_mul_inv]
    have hg : 0 ≤ (((T-t)/2)⁻¹:ℝ) := inv_nonneg.mpr (half_pos (sub_pos.mpr ht)).le
    have hg' : 0 ≤ (((t-H)/2)⁻¹:ℝ) := inv_nonneg.mpr (half_pos (sub_pos.mpr hHt)).le
    have he := mul_le_mul hOld (by simpa [one_div] using hDt) hg (by positivity)
    have he' := mul_le_mul he (by simpa [one_div] using hDt') hg' (by positivity)
    exact (mul_le_mul he' hθ (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hjet : max (newtonVectorSup (I.embed a-J.embed a)/((T-H)/2)+
      (newtonVectorSup (J.embed a)/((T-t)/2)/((t-H)/2))*|α-β|) (K^17*d*P) ≤ K^17*d*P := by
    apply max_le _ le_rfl
    have hp : K^5*(d*P) ≤ K^16*(d*P) :=
      power_weaken hK₁ hBase (by decide) le_rfl
    calc
      _ ≤ 2*(K^16*(d*P)) := by linarith [show K^16*d*P=K^16*(d*P) by ring]
      _ ≤ K*(K^16*(d*P)) := mul_le_mul_of_nonneg_right hTw (by positivity)
      _ = _ := by ring
  have hPred := ambient_prediction_rotation_variation I J ht hHt a a hk hl hkl hX hY hF hJet hC
  have hPredDiff : NormalBlockBound (newtonIncrementBlock
      (I.prediction (hHt.trans ht) a-J.prediction (hHt.trans ht) a)) (K^25*d*P) := by
    apply normalBlockBound_mono hPred
    have h43 := mul_le_mul hUp' hjet (by unfold newtonVectorSup; positivity)
      (show 0 ≤ 4*K^4 by positivity)
    have hX₁ : 4*K*(1+K^2)*(K^12*d)*(K^4*P) ≤ 8*K^19*(d*P) := by
      calc
        _ ≤ 4*K*(2*K^2)*(K^12*d)*(K^4*P) := by gcongr
        _ = _ := by ring
    have hX₂ : (4*K^4)*(K^17*d*P) ≤ K^23*(d*P) := by
      calc
        _ = (4*K^21)*(d*P) := by ring
        _ ≤ (K^2*K^21)*(d*P) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hPow₂ (by positivity)) hBase
        _ = _ := by ring
    have hX₃ : (8*K^19)*(d*P) ≤ K^23*(d*P) := by
      have h := mul_le_mul_of_nonneg_right hPow₃ (show 0 ≤ K^19 by positivity)
      have h' : 8*K^19 ≤ K^22 := h.trans_eq (by ring)
      exact mul_le_mul_of_nonneg_right (h'.trans (pow_le_pow_right₀ hK₁ (by decide))) hBase
    calc
      _ ≤ 2*(K^23*(d*P)) := by linarith
      _ ≤ K*(K^23*(d*P)) := mul_le_mul_of_nonneg_right hTw (by positivity)
      _ ≤ _ := by
        rw [show K*(K^23*(d*P))=K^24*(d*P) by ring,show K^25*d*P=K^25*(d*P) by ring]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK₁ (by decide)) hBase
  have hPredOld : NormalBlockBound (newtonIncrementBlock (J.prediction (hHt.trans ht) a)) (K^10*P) := by
    apply normalBlockBound_mono (ambient_prediction_size_from_jets J (hHt.trans ht) a hl hY hJet)
    calc
      _ ≤ (4*K^4)*(K^4*P) := mul_le_mul_of_nonneg_right hUp' (by positivity)
      _ = (4*K^8)*P := by ring
      _ ≤ (K^2*K^8)*P := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hPow₂ (by positivity)) hP
      _ = _ := by ring
  have hlog := slow_log_response_rotation_variation hv hs I.F J.F hL hD hPredOld hPredDiff
  have hG₁' : ‖J.F.P.val‖/((H-v)/2)*|α-β| ≤ K*d := by
    have h₁ : ‖J.F.P.val‖ ≤ 1 := J.F.small.trans (by norm_num)
    rw [div_eq_mul_inv]
    exact mul_le_mul ((mul_le_mul h₁ (by simpa [one_div] using hG₁) (inv_nonneg.mpr (half_pos (sub_pos.mpr hv)).le) (by positivity)).trans_eq (one_mul _))
      hθ (abs_nonneg _) hK₀
  have hG₂' : (((v-s)/2)⁻¹)*|α-β| ≤ K*d :=
    mul_le_mul (by simpa [one_div] using hG₂) hθ (abs_nonneg _) hK₀
  have hKd : K*d ≤ K^18*d := power_weaken hK₁ hd (show 1 ≤ 18 by decide)
    (by simp)
  have hV : K^18*d+‖J.F.P.val‖/((H-v)/2)*|α-β|+(((v-s)/2)⁻¹)*|α-β| ≤
      3*K^18*d := by linarith [hG₁'.trans hKd,hG₂'.trans hKd]
  have hcomp : 64*(K^10*P)*(3*K^18*d) ≤ K^35*(d*P)+K^34*(d*P) := by
    calc
      _ = 192*K^28*(d*P) := by ring
      _ = (128*K^28)*(d*P)+(64*K^28)*(d*P) := by ring
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hPow₇ (by positivity)).trans_eq (by ring)) hBase)
        (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hPow₆ (by positivity)).trans_eq (by ring)) hBase)
  have hE₀ : 8*(K^25*d*P) ≤ K^34*(d*P) := by
    calc
      _ = (8*K^25)*(d*P) := by ring
      _ ≤ K^28*(d*P) := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hPow₃ (by positivity)).trans_eq (by ring)) hBase
      _ ≤ _ := power_weaken hK₁ hBase (by decide) le_rfl
  have hK34 : 2*K^34*(d*P) ≤ K^35*(d*P) := by
    calc
      _ ≤ (K*K^34)*(d*P) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTw (by positivity)) hBase
      _ = _ := by ring
  exact hlog.trans (by
    have hM := (mul_le_mul_of_nonneg_left hV (show 0 ≤ 64*(K^10*P) by positivity)).trans hcomp
    have h2 : 2*(K^35*(d*P)) ≤ K^36*d*P := by
      calc
        _ ≤ K*(K^35*(d*P)) := mul_le_mul_of_nonneg_right hTw (by positivity)
        _ = _ := by ring
    linarith)

#print axioms newtonPhysicalVariationMap_norm_le
#print axioms ambient_prediction_size_from_jets
#print axioms ambient_same_direction_log_rotation_powers

end
end CoupledNewtonData
end BasinCrisis
