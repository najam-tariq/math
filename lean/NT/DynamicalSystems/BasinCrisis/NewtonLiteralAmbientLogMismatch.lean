import NT.DynamicalSystems.BasinCrisis.NewtonPhysicalLogPairData

namespace BasinCrisis
namespace CoupledNewtonData

open Set Metric

noncomputable section

private theorem inv_half_strip_gap_mono {a b c : ℝ} (hb : b < a) (hc : c ≤ b) :
    1/((a-c)/2) ≤ 1/((a-b)/2) :=
  one_div_le_one_div_of_le (half_pos (sub_pos.mpr hb)) (by linarith)

private theorem raw_pair_width_cost_le_frame_cost {K D α β a m T : ℝ}
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hm : m < a) (hT : T < m) :
    newtonRawPairWidthCost K D α β a m ≤ newtonFramePairWidthCost K D α β a m T := by
  have hg := half_pos (sub_pos.mpr hm)
  have hg' := half_pos (sub_pos.mpr hT)
  have hg'' := half_pos (sub_pos.mpr (hT.trans hm))
  let R := newtonRawPairWidthCost K D α β a m
  have hR : 0 ≤ R := by unfold R newtonRawPairWidthCost; positivity
  have hV : 0 ≤ (1+2*K)^2*R+(1/4)/((m-T)/2)*|α-β| := by positivity
  have hv : 0 ≤ (1/16:ℝ)/((a-T)/2)*|α-β| := by positivity
  change R ≤ 4*(5*R+2*((1+2*K)^2*R+(1/4)/((m-T)/2)*|α-β|)+D+(1/16)/((a-T)/2)*|α-β|)
  linarith

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 3500 in
/-- The actual older-stage log-column mismatch comes from the seed-jet
bounds, path distance and strip losses. Both log rows are evaluated on
the same correction; no separate bound on either row is substituted. -/
theorem literal_stage_same_direction_log_powers
    {A : NewtonDeckAmbient} {s w α β L e₁ e₂ D r ρ a C K P m T t H v u : ℝ}
    {hw : 0 < w} {i : ℕ}
    (X : NewtonLiteralStage A s w α L e₁ hw i) (Y : NewtonLiteralStage A s w β L e₂ hw i)
    (hm : m < newtonFiveWork s w i 0) (hTm : T < m)
    (ht : t < T) (hHt : H < t) (hv : v < H) (hu : u < v) (ha : m ≤ a)
    (hPair : literalCenteredPairSize X Y ≤ D)
    (hXseed : dist X.view (newtonActiveSeed (newtonFiveWork s w i 0) α) ≤ ρ)
    (hYseed : dist Y.view (newtonActiveSeed (newtonFiveWork s w i 0) β) ≤ ρ)
    (hρ : ρ ≤ 1/16) (hRoom : ρ+D+|α-β| ≤ r)
    (jets : NewtonUniformSeedJets A a β r C) (hC : 0 ≤ C) (hCK : 25*C ≤ K)
    (hK : 2 ≤ K) (hP : 0 ≤ P)
    (hsm : 1/((newtonFiveWork s w i 0-m)/2) ≤ K) (hmT : 1/((m-T)/2) ≤ K)
    (hTt : 1/((T-t)/2) ≤ K) (htH : 1/((t-H)/2) ≤ K)
    (hHv : 1/((H-v)/2) ≤ K) (hvu : 1/((v-u)/2) ≤ K)
    (p : NewtonDirections (NewtonAnalytic T)) (hp : newtonDirectionSize p ≤ P) :
    let hT := (hTm.trans hm).le
    let hH := ((hHt.trans ht).le.trans hT)
    let I := X.old.logInputs hT hH
    let J := Y.old.logInputs hT hH
    ‖(newtonRestrict (hu.trans hv).le
      (I.response (hHt.trans ht) p-J.response (hHt.trans ht) p)).val‖ ≤ K^36*(D+|α-β|)*P := by
  intro hT hH I J
  let q := newtonMeasuredActive_lt s hw i
  let hHT := hHt.trans ht
  let hHm := hHT.trans hTm
  let d := D+|α-β|
  have hD : 0 ≤ D := dist_nonneg.trans hPair
  have hd : 0 ≤ d := by unfold d; positivity
  have hK₀ : 0 ≤ K := by linarith
  have hK₁ : 1 ≤ K := by linarith
  have hCk : C ≤ K := by linarith
  have hAngle : |α-β| ≤ d := by dsimp [d]; linarith
  have hTX := (stage_tangent_size_of_seed_radius X hXseed).trans (show 1+ρ ≤ K by linarith)
  have hTY := (stage_tangent_size_of_seed_radius Y hYseed).trans (show 1+ρ ≤ K by linarith)
  have hLX := (newtonActiveSample_seed_bounds q X.path.k X.old.scaleLog X.path.μ X.path.ν α hXseed).2.2.1.trans hρ
  have hLY := (newtonActiveSample_seed_bounds q Y.path.k Y.old.scaleLog Y.path.μ Y.path.ν β hYseed).2.2.1.trans hρ
  obtain ⟨hBall,h1,h2,_,hX,hY,_⟩ := literal_stage_pair_seed_ball_data X Y hm.le ha hPair hYseed hRoom jets
  have hSecond (z : fourierStrip m) (x : NewtonParameterizedState) (hx : x ∈ closedBall (newtonSeedInput β z) r) :=
    (h2 z x hx).trans hCk
  have hFirst (z : fourierStrip m) := (h1 z _ (hY z)).trans hCk
  obtain ⟨readT,_,_⟩ := literal_stage_frame_comparison X Y hm hTm hPair hK hTX hTY hLX hLY
    (fun z => newtonSeedInput β z) hBall hSecond hFirst hX hY
  obtain ⟨readH,rawH,rawDiff⟩ := literal_stage_frame_comparison X Y hm hHm hPair hK hTX hTY hLX hLY
    (fun z => newtonSeedInput β z) hBall hSecond hFirst hX hY
  have hcostT := newtonFramePairWidthCost_power (α:=α) (β:=β) hK hD hm hTm hsm hmT
  have hcostH := newtonFramePairWidthCost_power (α:=α) (β:=β) hK hD hm hHm hsm
    ((inv_half_strip_gap_mono hTm hHT.le).trans hmT)
  have hcostRaw := (raw_pair_width_cost_le_frame_cost (α:=α) (β:=β) hK₀ hD hm hHm).trans hcostH
  have hDT : newtonVectorSup (I.tangentWide-J.tangentWide) ≤ K^12*d := by
    change newtonVectorSup (newtonAnalyticVectorRestrict hT (newtonLiftTangent q X.path.k)-
      newtonAnalyticVectorRestrict hT (newtonLiftTangent q Y.path.k)) ≤ _
    rw [← newtonAnalyticVectorRestrict_sub]
    apply (newtonVectorSup_restrict_le _ _).trans ((literal_centered_pair_tangent X Y hPair).trans _)
    exact (show D ≤ d by dsimp [d]; linarith [abs_nonneg (α-β)]).trans
      (by simpa using mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK₁ (show 0 ≤ (12:ℕ) by decide)) hd)
  have hET : ‖(I.scaleWide-J.scaleWide).val‖ ≤ K^12*d := by
    change ‖(newtonRestrict hT (newtonAnalyticExp X.old.scaleLog)-
      newtonRestrict hT (newtonAnalyticExp Y.old.scaleLog)).val‖ ≤ _
    rw [← newtonAnalyticExp_restrict,← newtonAnalyticExp_restrict]
    exact readT.scaleDiff.trans hcostT
  have hScaleX : ‖I.scaleWide.val‖ ≤ K := by
    exact (newtonRestrict_val_norm_le hT (newtonAnalyticExp X.old.scaleLog)).trans
      ((newton_exp_small_log_norm X.old.scaleLog hLX).trans hK)
  have hScaleY : ‖J.scaleWide.val‖ ≤ K := by
    exact (newtonRestrict_val_norm_le hT (newtonAnalyticExp Y.old.scaleLog)).trans
      ((newton_exp_small_log_norm Y.old.scaleLog hLY).trans hK)
  have hTXw : newtonVectorSup I.tangentWide ≤ K :=
    (newtonVectorSup_restrict_le hT (newtonLiftTangent q X.path.k)).trans hTX
  have hTYw : newtonVectorSup J.tangentWide ≤ K :=
    (newtonVectorSup_restrict_le hT (newtonLiftTangent q Y.path.k)).trans hTY
  have hTiltX : ‖I.PWide.val‖ ≤ K := readT.tiltNew
  have hTiltY : ‖J.PWide.val‖ ≤ K := readT.tiltOld
  have hTiltD : ‖(I.PWide-J.PWide).val‖ ≤ K^12*d := readT.tiltDiff.trans hcostT
  have hPhys : newtonPhysicalVariationSize (J.phys p) ≤ K^3*P ∧
      newtonPhysicalVariationSize (I.phys p-J.phys p) ≤ K^15*d*P :=
    newton_same_direction_physical_powers
      I.tangentWide J.tangentWide I.PWide J.PWide I.scaleWide J.scaleWide p hK hd hP hp
      hTXw hTYw hTiltX hTiltY hScaleX hScaleY hDT hTiltD hET
  have hPhysY := hPhys.1
  have hPhysD := hPhys.2
  have hEY : newtonVectorSup (J.embed p) ≤ K^3*P :=
    (newtonPhysicalVariationSize_embed_le (J.phys p)).trans hPhysY
  have hED : newtonVectorSup (I.embed p-J.embed p) ≤ K^15*d*P :=
    (newtonPhysicalVariationSize_embed_le (I.phys p-J.phys p)).trans hPhysD
  have hRawTD : newtonVectorSup (I.tangent-J.tangent) ≤ K^12*d := readH.tangentDiff.trans hcostH
  have hRawFD : newtonVectorSup (I.fast-J.fast) ≤ K^12*d := rawDiff.fast.trans hcostRaw
  have hRawGD : newtonVectorSup (I.slow-J.slow) ≤ K^12*d := rawDiff.slow.trans hcostRaw
  have hRawD : MovingFrameBound ((newtonFrameStripValues I.tangent I.fast I.slow).delta
      (newtonFrameStripValues J.tangent J.fast J.slow)) (K^12*d) := by
    rw [newtonFrameStripValues_delta]
    exact newtonFrameStripValues_bound hRawTD hRawFD hRawGD
  have hNormal : NewtonNormalDifferenceBound I.F.N J.F.N (K^18*d) := by
    change NewtonNormalDifferenceBound (newtonNormalRestrict hH (X.old.raw.normal X.old.tangentLower))
      (newtonNormalRestrict hH (Y.old.raw.normal Y.old.tangentLower)) _
    rw [← NewtonSampledColumns.normal_restrict X.old.raw hH X.old.tangentLower,
      ← NewtonSampledColumns.normal_restrict Y.old.raw hH Y.old.tangentLower]
    apply (sampled_normal_rotation_variation _ _ _ _ readH.tangentNew rawH.fast rawH.slow
      hRawTD hRawFD hRawGD).mono
    have hThree : 1+2*K ≤ 3*K := by linarith
    have hPow : (16:ℝ) ≤ K^4 := by
      have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hK 4
      norm_num at he
      exact he
    calc
      _ ≤ (3*K)^2*(K^12*d) := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hThree 2) (by positivity)
      _ = (9*K^14)*d := by ring
      _ ≤ (K^4*K^14)*d := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((by norm_num : (9:ℝ) ≤ 16).trans hPow) (by positivity)) hd
      _ = _ := by ring
  obtain ⟨hBallH,h1H,h2H,h3H,hXH,hYH,hDistH⟩ :=
    literal_stage_pair_seed_ball_data X Y hH (hHm.le.trans ha) hPair hYseed hRoom jets
  have hD1 (z : fourierStrip H) : ‖X.path.ambient.first (newtonLiftPath X.path.k X.path.μ X.path.ν z)‖ ≤ K := by
    rw [X.map_eq]
    exact (h1H z _ (hXH z)).trans hCk
  have hRawEq := newtonSampledColumns_restrict_width X.path q hH α
  have hFX : newtonVectorSup I.fast ≤ K := by
    change newtonVectorSup ((newtonSampledColumns X.path q α).restrict hH).fast ≤ K
    rw [← hRawEq]
    exact newton_sampleFirst_basis_size _ _ _ (newtonAmbientBasis_norm (1:Fin 5)) hK₀ hD1
  have hGX : newtonVectorSup I.slow ≤ K := by
    change newtonVectorSup ((newtonSampledColumns X.path q α).restrict hH).slow ≤ K
    rw [← hRawEq]
    exact newton_sampleFirst_basis_size _ _ _ (newtonAmbientBasis_norm (2:Fin 5)) hK₀ hD1
  have hGap := (inv_half_strip_gap_mono ht hHt.le).trans hTt
  have hJetTY : newtonVectorSup (J.deltaTangent hHT p) ≤ K^4*P := by
    have b := newtonTangentDirection_sup hHT β (J.embed p)
    change newtonVectorSup (J.deltaTangent hHT p) ≤ _ at b
    apply b.trans
    rw [div_eq_mul_inv]
    exact (mul_le_mul hEY (by simpa [one_div] using hGap)
      (inv_nonneg.mpr (half_pos (sub_pos.mpr hHT)).le) (by positivity)).trans_eq (by ring)
  have hPH := Y.old.predicted_normal_columns_size hT hHT p hC (show 0 ≤ K^3*P by positivity)
    (fun z => by rw [Y.map_eq]; exact h2H z _ (hYH z)) hPhysY
  have hPC : C*(K^3*P) ≤ K^4*P :=
    (mul_le_mul_of_nonneg_right hCk (show 0 ≤ K^3*P by positivity)).trans_eq (by ring)
  have hJets : MovingFrameBound (newtonFrameStripValues (J.deltaTangent hHT p)
      (J.deltaFast hHT p) (J.deltaSlow hHT p)) (K^4*P) :=
    newtonFrameStripValues_bound hJetTY (hPH.1.trans hPC) (hPH.2.trans hPC)
  have hVar := X.old.predicted_normal_columns_variation Y.old hT hHT (Y.map_eq.trans X.map_eq.symm)
    p p (fun z => newtonSeedInput β z) (by simpa only [X.map_eq] using hBallH) hC hC hd
    (by simpa only [X.map_eq] using h2H) (by simpa only [X.map_eq] using h3H)
    hXH hYH hDistH hPhysY hPhysD
  have hCap : C*(K^15*d*P)+25*C*d*(K^3*P) ≤ K^17*d*P := by
    have e := mul_le_mul_of_nonneg_right hCk (show 0 ≤ K^15*d*P by positivity)
    have f := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK hd) (show 0 ≤ K^3*P by positivity)
    have j : K^4*d*P ≤ K^16*d*P :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK₁ (show 4 ≤ (16:ℕ) by decide)) hd) hP
    have e' := e.trans_eq (show K*(K^15*d*P)=K^16*d*P by ring)
    have f' := f.trans_eq (show (K*d)*(K^3*P)=K^4*d*P by ring)
    calc
      _ ≤ 2*(K^16*d*P) := by linarith
      _ ≤ K*(K^16*d*P) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = _ := by ring
  exact ambient_same_direction_log_rotation_powers I J ht hHt hv hu p
    (Y.degree.trans X.degree.symm) hK hd hAngle hP hTt htH hGap hHv hvu hNormal
    readH.invNew readH.invOld (readH.invDiff.trans hcostH)
    (newtonFrameStripValues_bound readH.tangentNew hFX hGX)
    (newtonFrameStripValues_bound readH.tangentOld rawH.fast rawH.slow)
    hRawD hED hEY hJets ⟨hVar.1.trans hCap,hVar.2.trans hCap⟩

#print axioms literal_stage_same_direction_log_powers

end
end CoupledNewtonData
end BasinCrisis
