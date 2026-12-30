import NT.DynamicalSystems.BasinCrisis.NewtonSavedOldScaleFrames

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

private theorem scale_norm_le_pow {K x : ℝ} (hK : 1 ≤ K) (hx : 0 ≤ x) {a b : ℕ} (hab : a ≤ b) :
    K^a*x ≤ K^b*x :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK hab) hx

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3400 in
/-- A full frame comparison induces a normal block comparison with
the actual inverse phase tangents. -/
theorem framed_normal_pair_bound {s B D : ℝ} {X Y : MovingFrameColumns (StripFunction s)}
    (hx : ∀ z, (1/2:ℝ) ≤ ‖X.tangent.1 z‖) (hy : ∀ z, (1/2:ℝ) ≤ ‖Y.tangent.1 z‖)
    (hX : MovingFrameBound X B) (hY : MovingFrameBound Y B) (hΔ : MovingFrameBound (X.delta Y) D) :
    NormalBlockBound ((framedNormalBlock (framedStripReciprocal X hx) X).delta
      (framedNormalBlock (framedStripReciprocal Y hy) Y)) ((1+2*B)^2*D) := by
  let k := framedStripReciprocal X hx
  let l := framedStripReciprocal Y hy
  have hk : ‖k‖ ≤ 2 := framedStripReciprocal_bound _ _
  have hl : ‖l‖ ≤ 2 := framedStripReciprocal_bound _ _
  have hkl : ‖k-l‖ ≤ 4*D := (stripReciprocal_diff_le_four X.tangent.1 Y.tangent.1 hx hy).trans
    (mul_le_mul_of_nonneg_left hΔ.tangent.1 (by norm_num))
  have hB : 0 ≤ B := (norm_nonneg _).trans hX.tangent.1
  have hD : 0 ≤ D := (norm_nonneg _).trans hΔ.tangent.1
  have entry {a a' p p' u u' : StripFunction s} (ha : ‖a‖ ≤ B) (hp : ‖p'‖ ≤ B)
      (hda : ‖a-a'‖ ≤ D) (hdp : ‖p-p'‖ ≤ D) (hdu : ‖u-u'‖ ≤ D) :
      ‖movingNormalEntry k a p u-movingNormalEntry l a' p' u'‖ ≤ (1+2*B)^2*D := by
    -- Use the older coordinate as the absolute factor of the reciprocal difference.
    have hP' : ‖k*a-l*a'‖ ≤ 2*D+4*D*B := by
      rw [show k*a-l*a'=l*(a-a')+(k-l)*a by ring]
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_mul_le _ _).trans (mul_le_mul hl hda (norm_nonneg _) (by norm_num)))
        ((norm_mul_le _ _).trans (mul_le_mul hkl ha (norm_nonneg _) (by positivity))))
    have hh : ‖k*a‖ ≤ 2*B := (norm_mul_le _ _).trans (mul_le_mul hk ha (norm_nonneg _) (by norm_num))
    rw [show movingNormalEntry k a p u-movingNormalEntry l a' p' u' =
      (u-u')-((k*a)*p-(l*a')*p') by unfold movingNormalEntry; ring]
    exact ((norm_sub_le _ _).trans (add_le_add hdu (strip_product_difference hh hp hP' hdp))).trans_eq (by ring)
  exact ⟨entry hX.tangent.2.1 hY.fast.1 hΔ.tangent.2.1 hΔ.fast.1 hΔ.fast.2.1,
    entry hX.tangent.2.1 hY.slow.1 hΔ.tangent.2.1 hΔ.slow.1 hΔ.slow.2.1,
    entry hX.tangent.2.2 hY.fast.1 hΔ.tangent.2.2 hΔ.fast.1 hΔ.fast.2.2,
    entry hX.tangent.2.2 hY.slow.1 hΔ.tangent.2.2 hΔ.slow.1 hΔ.slow.2.2⟩

theorem scale_normal_absolute {s α K e : ℝ} (W : NewtonScaleData s α)
    (hK : 2 ≤ K) (he : 0 ≤ e)
    (hY : MovingFrameBound W.Y (2*K)) (hX : MovingFrameBound W.X K)
    (hF : ‖W.X.tangent.2.1‖ ≤ 1 ∧ ‖W.X.tangent.2.2‖ ≤ 1)
    (hI : MovingFrameBound (W.Y.delta W.X) (K^51*e))
    (hA : MovingFrameBound W.ambientColumnError (K*(K^49*e)^2)) :
    NormalBlockBound (W.newNormal.delta W.oldNormal) (K^56*e) ∧
      NormalBlockBound W.normalPredictionError (K^110*e^2) := by
  let k := framedStripReciprocal W.X W.hx
  let l := framedStripReciprocal W.Y W.hy
  have hK₀ : 0 ≤ K := by linarith
  have hPhase : K ≤ 2*K := by linarith
  obtain ⟨hN,hR⟩ := framedNormalBlock_with_approximate_variation
    (framedStripReciprocal_inverse W.X W.hx) (framedStripReciprocal_inverse W.Y W.hy)
    (framedStripReciprocal_bound _ _) (framedStripReciprocal_bound _ _)
    hF.1 hF.2 (hX.fast.1.trans hPhase) hY.fast.1 (hX.slow.1.trans hPhase) hY.slow.1 hI hA
  have h5 : 3+6*(2*K) ≤ K^5 := by
    have h : (16:ℝ) ≤ K^4 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hK 4
      norm_num at hh
      exact hh
    calc
      _ ≤ 16*K := by linarith
      _ ≤ K^4*K := mul_le_mul_of_nonneg_right h hK₀
      _ = _ := by ring
  have h6 : 6+12*(2*K) ≤ K^6 := by
    have hh := mul_le_mul_of_nonneg_right hK (pow_nonneg hK₀ 5)
    have h : 2*K^5 ≤ K^6 := hh.trans_eq (by ring)
    linarith only [h5,h]
  have hG : 0 ≤ K^51*e := mul_nonneg (pow_nonneg hK₀ _) he
  have hA₀ : 0 ≤ K*(K^49*e)^2 := mul_nonneg hK₀ (sq_nonneg _)
  have hI' : (3+6*(2*K))*(K^51*e) ≤ K^56*e :=
    (mul_le_mul_of_nonneg_right h5 hG).trans_eq (by ring)
  have hR' : (6+12*(2*K))*(K^51*e)^2+(3+6*(2*K))*(K*(K^49*e)^2) ≤ K^110*e^2 := by
    have h₁ := (mul_le_mul_of_nonneg_right h6 (sq_nonneg (K^51*e))).trans_eq
      (show K^6*(K^51*e)^2=K^108*e^2 by ring)
    have h₂ := (mul_le_mul_of_nonneg_right h5 hA₀).trans_eq (show K^5*(K*(K^49*e)^2)=K^104*e^2 by ring)
    have hK₁ : 1 ≤ K := by linarith
    have h₂' := h₂.trans (scale_norm_le_pow hK₁ (sq_nonneg e) (show 104 ≤ 108 by decide))
    calc
      _ ≤ 2*(K^108*e^2) := by linarith only [h₁,h₂']
      _ ≤ K*(K^108*e^2) := mul_le_mul_of_nonneg_right hK (mul_nonneg (pow_nonneg hK₀ _) (sq_nonneg _))
      _ = K^109*e^2 := by ring
      _ ≤ _ := scale_norm_le_pow hK₁ (sq_nonneg e) (by decide)
  exact ⟨normalBlockBound_mono hN hI',normalBlockBound_mono hR hR'⟩

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 3800 in
/-- The physical nonlinear remainder bounds feed the mixed normal
block Taylor estimate and retain one full factor of the old error. -/
theorem scale_normal_error_mixed_power {s α β K e d g : ℝ} (W : NewtonScaleData s α) (Z : NewtonScaleData s β)
    (hK : 2 ≤ K) (he : 0 ≤ e) (he₁ : e ≤ 1) (hed : e*d ≤ g) (hd : 0 ≤ d) (hg : 0 ≤ g)
    (hX : MovingFrameBound W.X K) (hY : MovingFrameBound Z.X K)
    (hB : MovingFrameBound (W.X.delta Z.X) (K^12*d))
    (hN : MovingFrameBound (W.Y.delta Z.Y) (K^137*(d+g)))
    (hI : MovingFrameBound (W.Y.delta W.X) (K^51*e))
    (hI' : MovingFrameBound (Z.Y.delta Z.X) (K^51*e))
    (hΔ : MovingFrameBound ((W.Y.delta W.X).delta (Z.Y.delta Z.X)) (K^137*g))
    (hA : MovingFrameBound Z.ambientColumnError (K*(K^49*e)^2))
    (hR : MovingFrameBound (W.ambientColumnError.delta Z.ambientColumnError) (K^185*(e*g))) :
    NormalBlockBound (W.normalPredictionError.delta Z.normalPredictionError) (K^252*(e*g)) := by
  let F := K^137*(d+g)
  let v := e*g
  have hv : 0 ≤ v := mul_nonneg he hg
  have hK₀ : 0 ≤ K := by linarith
  have hK₁ : 1 ≤ K := by linarith
  have hf : K^12*d ≤ F :=
    (scale_norm_le_pow hK₁ hd (show 12 ≤ 137 by decide)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hg) (pow_nonneg hK₀ _))
  have hv2 : e^2*(d+g) ≤ 2*v := by
    have h₁ := mul_le_mul_of_nonneg_left hed he
    have h₂ := mul_le_mul_of_nonneg_right he₁ he
    have h₃ := mul_le_mul_of_nonneg_right h₂ hg
    dsimp only [v]
    nlinarith only [h₁,h₃]
  have hQ : 1+K^2 ≤ 2*K^2 := by nlinarith
  have hQ2 : (1+K^2)^2 ≤ 4*K^4 :=
    (pow_le_pow_left₀ (by positivity : 0 ≤ 1+K^2) hQ 2).trans_eq (by ring)
  have hR6 : 1+5*K^2 ≤ 6*K^2 := by nlinarith
  have h8 : (8:ℝ) ≤ K^3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hK 3
    norm_num at h
    exact h
  have h96 : (96:ℝ) ≤ K^7 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hK 7
    norm_num at h
    linarith only [h]
  have h64 : (64:ℝ) ≤ K^7 := by linarith only [h96]
  have a₁ : 2*K*(1+K^2)^2*(K^51*e)*(K^137*g) ≤ K^250*v := by
    calc
      _ ≤ 2*K*(4*K^4)*(K^51*e)*(K^137*g) := by gcongr
      _ = (8*K^193)*v := by unfold v; ring
      _ ≤ (K^3*K^193)*v := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h8 (pow_nonneg hK₀ _)) hv
      _ = K^196*v := by ring
      _ ≤ _ := scale_norm_le_pow hK₁ hv (by decide)
  have a₂ : 4*(1+K^2)*(1+5*K^2)*F*(K^51*e)^2 ≤ K^250*v := by
    have hF₀ : 0 ≤ F := mul_nonneg (pow_nonneg hK₀ 137) (add_nonneg hd hg)
    calc
      _ ≤ 4*(2*K^2)*(6*K^2)*F*(K^51*e)^2 := by gcongr
      _ = (48*K^243)*(e^2*(d+g)) := by unfold F; ring
      _ ≤ (48*K^243)*(2*v) := mul_le_mul_of_nonneg_left hv2 (mul_nonneg (by norm_num) (pow_nonneg hK₀ _))
      _ = (96*K^243)*v := by ring
      _ ≤ (K^7*K^243)*v := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h96 (pow_nonneg hK₀ _)) hv
      _ = _ := by ring
  have a₃ : (1+K^2)^2*(K^185*v) ≤ K^250*v := by
    calc
      _ ≤ (4*K^4)*(K^185*v) := mul_le_mul_of_nonneg_right hQ2 (mul_nonneg (pow_nonneg hK₀ _) hv)
      _ = (4*K^189)*v := by ring
      _ ≤ (K^3*K^189)*v := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((by norm_num : (4:ℝ) ≤ 8).trans h8) (pow_nonneg hK₀ _)) hv
      _ = K^192*v := by ring
      _ ≤ _ := scale_norm_le_pow hK₁ hv (by decide)
  have a₄ : 16*K*(1+K^2)*F*(K*(K^49*e)^2) ≤ K^250*v := by
    have hF₀ : 0 ≤ F := mul_nonneg (pow_nonneg hK₀ 137) (add_nonneg hd hg)
    calc
      _ ≤ 16*K*(2*K^2)*F*(K*(K^49*e)^2) := by gcongr
      _ = (32*K^239)*(e^2*(d+g)) := by unfold F; ring
      _ ≤ (32*K^239)*(2*v) := mul_le_mul_of_nonneg_left hv2 (mul_nonneg (by norm_num) (pow_nonneg hK₀ _))
      _ = (64*K^239)*v := by ring
      _ ≤ (K^7*K^239)*v := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h64 (pow_nonneg hK₀ _)) hv
      _ = K^246*v := by ring
      _ ≤ _ := scale_norm_le_pow hK₁ hv (by decide)
  apply normalBlockBound_mono (mixed_normal_prediction_error W Z hK hX hY (movingFrameBound_mono hB hf)
    hN hI hI' hΔ hA hR)
  calc
    _ ≤ 4*(K^250*v) := by linarith only [a₁,a₂,a₃,a₄]
    _ ≤ K^2*(K^250*v) := mul_le_mul_of_nonneg_right (by nlinarith : (4:ℝ) ≤ K^2)
      (mul_nonneg (pow_nonneg hK₀ _) hv)
    _ = _ := by ring

#print axioms framed_normal_pair_bound
#print axioms scale_normal_error_mixed_power

end
end CoupledNewtonData
end BasinCrisis
