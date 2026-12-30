import NT.Analysis.CrackSupport.WeakNotchWindow

open Set MeasureTheory Filter
open scoped ENNReal Topology Interval

namespace MumfordShah
noncomputable section

theorem siteMu_ge_two (j : ℕ) : 2 ≤ siteMu j := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤128) (dyadic_site_lower j) 2
  change 2 ≤ (dyadicScale (j+1))^2
  norm_num at h
  linarith only [h]

theorem siteH_lt_half (j : ℕ) : siteH j<1/2 := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) (siteMu_ge_two j) 6
  change ((siteMu j)^6)⁻¹<1/2
  rw [← one_div]
  apply (div_lt_iff₀ (pow_pos (siteMu_pos j) _)).mpr
  norm_num at h
  linarith only [h]

def notchHeights (j : ℕ) : Set ℝ := Ioo (1/2-siteH j) (1/2+siteH j)

theorem notchHeights_subset_square (j : ℕ) : notchHeights j ⊆ Ioo 0 1 := by
  intro y hy
  change y ∈ Ioo (1/2-siteH j) (1/2+siteH j) at hy
  exact ⟨by linarith only [hy.1,siteH_lt_half j],by linarith only [hy.2,siteH_lt_half j]⟩

/-- Integrate the lower bound through the actual notch using the exact
planar strip decomposition. This is an inequality for the original
energy, with its full Hausdorff crack term. -/
theorem AdmissiblePair.notch_strip_lower_from_profile (P : AdmissiblePair)
    (j : ℕ) {c ε : ℝ} {v : ℝ → ℝ} (Q : LocalCutProfile v (siteMu j) c)
    (hc : c ∈ Ioo (center j-radius j) (center j+radius j)) (hN : P.AvoidsSiteNotch j)
    (hε : 0<ε) (hsmall : 256*ε*(siteMu j)^2≤1)
    (hT : ∀ᵐ y ∂volume.restrict (Ioo (0:ℝ) 1),
      (∫⁻ x in testInterval j, ENNReal.ofReal |P.fit (point x y)-v x|) ≤ ENNReal.ofReal ε) :
    ENNReal.ofReal ((2*siteH j)*((1/siteMu j)^3/(128*ε))) ≤
      P.stripEnergy (testInterval j) (siteMu j) (2/siteMu j) stripBaseImage := by
  let μ := siteMu j
  let J := testInterval j
  let N := notchHeights j
  let F := P.horizontalSliceEnergy J μ (2/μ) stripBaseImage
  let B := (1/μ)^3/(128*ε)
  have hμ : 0<μ := siteMu_pos j
  have hB : 0≤B := by dsimp [B]; positivity
  have hh := height_pos j
  have hNsub : N ⊆ Ioo 0 1 := notchHeights_subset_square j
  have hLo : ∀ᵐ y ∂volume.restrict N, ENNReal.ofReal B ≤ F y := by
    have hMeas : MeasurableSet N := measurableSet_Ioo
    filter_upwards [ae_restrict_mem hMeas, ae_restrict_of_ae_restrict_of_subset hNsub hT] with y hy ht
    have hy' : |y-1/2|<siteH j := by
      change y ∈ Ioo (1/2-siteH j) (1/2+siteH j) at hy
      exact abs_lt.mpr ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
    have hD := P.notch_horizontalDirichlet_lower j Q hc (hNsub hy) hy' hN hε hsmall ht
    refine hD.trans ?_
    change (∫⁻ x in J, ENNReal.ofReal ((P.horizontalDerivative (point x y))^2)) ≤
      (∫⁻ x in J, P.horizontalBulk μ stripBaseImage (point x y)) + _
    exact (lintegral_mono fun x => le_self_add).trans le_self_add
  have hConst : (∫⁻ _ in N, ENNReal.ofReal B) = ENNReal.ofReal ((2*siteH j)*B) := by
    rw [lintegral_const,Measure.restrict_apply_univ]
    change ENNReal.ofReal B * volume (Ioo (1/2-siteH j) (1/2+siteH j)) = _
    rw [Real.volume_Ioo,show (1/2+siteH j)-(1/2-siteH j)=2*siteH j by ring]
    rw [mul_comm,ENNReal.ofReal_mul (by positivity : 0≤2*siteH j)]
  calc
    _ = ∫⁻ _ in N, ENNReal.ofReal B := hConst.symm
    _ ≤ ∫⁻ y in N, F y := lintegral_mono_ae hLo
    _ ≤ ∫⁻ y in Ioo (0:ℝ) 1, F y := lintegral_mono_set hNsub
    _ ≤ _ := by
      change _ ≤ P.stripEnergy J μ (2/μ) stripBaseImage
      rw [P.stripEnergy_split (J := J) measurableSet_Ioo (testInterval_subset_square j) μ (2/μ) stripBaseImage_measurable]
      exact le_self_add.trans le_self_add

/-- The real gap scale used for the physical test strip, with the same
site numbering as the datum. -/
def siteGap (j : ℕ) : ℝ := gap (dyadicScale (j+1))

theorem siteGap_pos (j : ℕ) : 0<siteGap j := by
  change 0 < siteEta j/(100*siteMu j)
  have hη := eta_pos j
  have hμ := siteMu_pos j
  positivity

theorem siteGap_le_one (j : ℕ) : siteGap j≤1 := by
  change siteEta j/(100*siteMu j) ≤ 1
  have hμ := siteMu_pos j
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [siteEta_le_eighth j,siteMu_ge_two j]

theorem siteGap_allowance (j : ℕ) : 2*siteGap j<siteEta j/(2*siteMu j) := by
  have hμ := siteMu_pos j
  have hη := eta_pos j
  change 2*(siteEta j/(100*siteMu j)) < siteEta j/(2*siteMu j)
  apply (lt_div_iff₀ (by positivity)).mpr
  have h : 2*(siteEta j/(100*siteMu j))*(2*siteMu j)=siteEta j/25 := by field_simp; ring
  rw [h]
  linarith only [hη]

theorem site_window_transport_scale (j : ℕ) {M : ℝ} (hM : 0≤M) :
    (5/4+2*M*siteMu j*((3:ℝ)+1/4))*Real.sqrt (siteGap j) +
        Real.sqrt ((2*siteGap j)/(siteMu j)^2) ≤
      (4+7*M)*siteMu j*Real.sqrt (siteGap j) := by
  let μ := siteMu j
  let δ := siteGap j
  have hμ : 0<μ := siteMu_pos j
  have hμ1 : 1≤μ := by have h := siteMu_ge_two j; change 2≤μ at h; linarith only [h]
  have hδ : 0≤δ := (siteGap_pos j).le
  have hμs : 1≤μ^2 := by simpa only [one_pow] using pow_le_pow_left₀ (zero_le_one : (0:ℝ)≤1) hμ1 2
  have h₁ : 2*δ/μ^2 ≤ 2*δ := (div_le_iff₀ (sq_pos_of_pos hμ)).mpr (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hμs (by positivity : 0≤2*δ))
  have h₂ : 2*δ ≤ 4*δ := by linarith only [hδ]
  have h₃ := Real.sqrt_le_sqrt (h₁.trans h₂)
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4),show Real.sqrt 4=2 by norm_num] at h₃
  have hT : 0≤Real.sqrt δ := Real.sqrt_nonneg _
  have hMb : 0≤M*μ := mul_nonneg hM hμ.le
  have hCoeff : (5/4+2*M*μ*((3:ℝ)+1/4))+2 ≤ (4+7*M)*μ := by
    nlinarith only [hμ1,hMb]
  have h₄ := mul_le_mul_of_nonneg_right hCoeff hT
  change (5/4+2*M*μ*((3:ℝ)+1/4))*Real.sqrt δ + Real.sqrt (2*δ/μ^2) ≤
    (4+7*M)*μ*Real.sqrt δ
  rw [add_mul] at h₄
  linarith only [h₃,h₄]

set_option maxHeartbeats 1000000 in
/-- The paper's Eq. (4) on the actual twisted strip. For each fixed bound
on the original fit, sufficiently late dyadic sites have a strict strip
energy gap for every admissible planar pair whose cracks avoid the notch.
No additional smoothness of the fit's derivative is assumed. -/
theorem eventual_planar_notch_gap (M : ℝ) (hM : 0≤M) :
    ∀ᶠ j : ℕ in atTop, ∀ P : AdmissiblePair,
      (∀ᵐ y ∂volume.restrict (Ioo (0:ℝ) 1), FitHasTestTwist j (fun x => P.fit (point x y))) →
      (∀ z ∈ stripRegion (testInterval j) \ P.cracks.cut, |P.fit z|≤M) →
      P.AvoidsSiteNotch j →
      ENNReal.ofReal (testReferenceCost (siteMu_pos j) j+siteGap j) <
        P.stripEnergy (testInterval j) (siteMu j) (2/siteMu j) stripBaseImage := by
  let K := 4+7*M
  have hK : 0<K := by dsimp [K]; positivity
  have hC : 0<1/(64*K) := by positivity
  have hShift : Tendsto (fun j : ℕ => j+1) atTop atTop := tendsto_add_atTop_nat 1
  have hScale := hShift.eventually (simultaneous_scales (C := 0) (M := 6) hC)
  have hW := ((window_scale_decays.const_mul (256*K)).comp
    (dyadicScale_diverges.comp hShift))
  rw [mul_zero] at hW
  have hSmall := hW.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [hScale,hSmall] with j hj hWj
  intro P hTw hBound hN
  by_contra! hE
  let μ := siteMu j
  let δ := siteGap j
  let ε := K*μ*Real.sqrt δ
  let e := testReferenceCost (siteMu_pos j) j
  have hμ : 0<μ := siteMu_pos j
  have hδ : 0<δ := siteGap_pos j
  have hε : 0<ε := by dsimp only [ε]; positivity
  have hWin : 256*ε*μ^2≤1 := by
    change (256*K)*(μ^3*Real.sqrt δ)<1 at hWj
    have he : 256*ε*μ^2=(256*K)*(μ^3*Real.sqrt δ) := by dsimp only [ε]; ring
    rw [he]
    exact hWj.le
  have hCap : P.stripEnergy (testInterval j) μ (2/μ) stripBaseImage ≤ ENNReal.ofReal (2*3) := by
    have he : e ≤ 4 := ((testReferenceCost_bounds (siteMu_pos j) j).2).trans (by
      have h := testPeriod_le_one j
      linarith only [h])
    exact hE.trans (ENNReal.ofReal_le_ofReal (by linarith only [he,siteGap_le_one j]))
  obtain ⟨y,_,q,x,_,hx,⟨Q⟩,hT⟩ :=
    P.exists_test_transport_to_bump j hδ.le (by linarith only [hδ] : δ<2*δ)
      (siteGap_allowance j) hM (by norm_num : (0:ℝ)≤3) hTw hBound hE hCap
  have ht : ∀ᵐ y ∂volume.restrict (Ioo (0:ℝ) 1),
      (∫⁻ x in testInterval j, ENNReal.ofReal |P.fit (point x y)-stripTrialRefit μ j q x|) ≤ ENNReal.ofReal ε :=
    hT.mono fun t ht => ht.trans (ENNReal.ofReal_le_ofReal (site_window_transport_scale j hM))
  have hL := (P.notch_strip_lower_from_profile j Q hx hN hε hWin ht).trans hCap
  have hL' := (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ)≤2*3)).mp hL
  have hEq : (2*siteH j)*((1/μ)^3/(128*ε)) =
      (1/(64*K))*(siteH j*(μ^4)⁻¹/Real.sqrt δ) := by
    dsimp only [ε]
    field_simp [hμ.ne',hK.ne',(Real.sqrt_pos.mpr hδ).ne']
    ring
  rw [hEq] at hL'
  rw [show (2:ℝ)*3=6 by norm_num] at hL'
  exact (not_lt_of_ge hL') hj.2.2

/-- Supported competitors avoid the original notch automatically, so the
strict local strip bound applies to them when their horizontal traces
satisfy the auxiliary twist. The seam replacement is a separate step. -/
theorem eventual_supported_planar_notch_gap (M : ℝ) (hM : 0≤M) :
    ∀ᶠ j : ℕ in atTop, ∀ P : AdmissiblePair, SupportedIncludingEquality fixedImage 1 P →
      (∀ᵐ y ∂volume.restrict (Ioo (0:ℝ) 1), FitHasTestTwist j (fun x => P.fit (point x y))) →
      (∀ z ∈ stripRegion (testInterval j) \ P.cracks.cut, |P.fit z|≤M) →
      ENNReal.ofReal (testReferenceCost (siteMu_pos j) j+siteGap j) <
        P.stripEnergy (testInterval j) (siteMu j) (2/siteMu j) stripBaseImage := by
  filter_upwards [eventual_planar_notch_gap M hM] with j hj
  intro P hs htw hb
  exact hj P htw hb (P.avoidsSiteNotch_of_supported hs j)

#print axioms AdmissiblePair.notch_strip_lower_from_profile
#print axioms eventual_planar_notch_gap
#print axioms eventual_supported_planar_notch_gap

end
end MumfordShah
