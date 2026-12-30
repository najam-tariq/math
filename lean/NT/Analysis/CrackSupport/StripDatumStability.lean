import NT.Analysis.CrackSupport.BoundedCompetitors

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace MumfordShah
noncomputable section

def notchDatumBand (j : ℕ) : Set ℝ := Ioo (1/2-2*siteH j) (1/2+2*siteH j)

def notchDatumPatch (j : ℕ) : Set Plane := planeRect (testInterval j) (notchDatumBand j)

theorem notchDatumPatch_measurable (j : ℕ) : MeasurableSet (notchDatumPatch j) :=
  planeRect_measurable measurableSet_Ioo measurableSet_Ioo

theorem notchDatumPatch_volume_le (j : ℕ) :
    volume (notchDatumPatch j) ≤ ENNReal.ofReal (4*siteH j) := by
  let S := testInterval j
  let H := notchDatumBand j
  have h : ((volume : Measure ℝ).prod (volume : Measure ℝ)) (S ×ˢ H) = volume (notchDatumPatch j) := by
    rw [← preimage_pointEquiv_planeRect S H]
    exact pointEquiv_volume.measure_preimage (notchDatumPatch_measurable j).nullMeasurableSet
  rw [← h,Measure.prod_prod]
  have hv : (volume : Measure ℝ) S ≤ 1 := (measure_mono (testInterval_subset_square j)).trans_eq (by
    simp [Real.volume_Ioo])
  have hH : (volume : Measure ℝ) H=ENNReal.ofReal (4*siteH j) := by
    change volume (Ioo (1/2-2*siteH j) (1/2+2*siteH j)) = _
    rw [Real.volume_Ioo,show (1/2+2*siteH j)-(1/2-2*siteH j)=4*siteH j by ring]
  simpa only [hH,one_mul] using mul_le_mul_left hv ((volume : Measure ℝ) H)

theorem notchTerm_le_siteEta (j : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    |notchTerm j x y| ≤ siteEta j := by
  let X := (x-center j)/radius j
  let Y := (y-1/2)/siteH j
  have hD : |x-center j|≤1 := abs_le.mpr
    ⟨by linarith only [hx.1,center_le j],by linarith only [hx.2,center_pos j]⟩
  have h0 : |x-center j| *xPatch.f X≤1 := mul_le_one₀ hD (xPatch.nonneg X) (xPatch.leOne X)
  have h1 : |x-center j| *xPatch.f X*yPatch.f Y≤1 := mul_le_one₀ h0 (yPatch.nonneg Y) (yPatch.leOne Y)
  change |siteEta j*(x-center j)*xPatch.f X*yPatch.f Y| ≤ _
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (eta_pos j).le,
    abs_of_nonneg (xPatch.nonneg X),abs_of_nonneg (yPatch.nonneg Y)]
  have h := mul_le_mul_of_nonneg_left h1 (eta_pos j).le
  rw [show siteEta j*(|x-center j| *xPatch.f X*yPatch.f Y) =
    siteEta j*|x-center j| *xPatch.f X*yPatch.f Y by ring,mul_one] at h
  exact h

theorem strip_site_test_halo (j : ℕ) {x : ℝ} (hx : x ∈ testInterval j) : InHalo j x := by
  change x ∈ Ioo (testLeft j) (testRight j) at hx
  have hL := hx.1
  have hR := hx.2
  unfold testLeft at hL
  unfold testRight at hR
  exact abs_lt.mpr ⟨by linarith only [hL,radius_pos j],by linarith only [hR,radius_pos j]⟩

theorem stripBaseImage_bounded {j : ℕ} {z : Plane} (hz : z ∈ stripRegion (testInterval j)) :
    |stripBaseImage z|≤2 :=
  baseDatum_bounded_in_unit (Ioo_subset_Icc_self (testInterval_subset_square j hz.1))

theorem fixedImage_strip_difference (j : ℕ) {z : Plane} (hz : z ∈ stripRegion (testInterval j)) :
    |fixedImage z-stripBaseImage z|≤2*siteEta j ∧
      (z ∉ notchDatumPatch j → fixedImage z=stripBaseImage z) := by
  obtain ⟨⟨x,y⟩,rfl⟩ := pointEquiv.surjective z
  have hx : x ∈ testInterval j := hz.1
  have he := local_datum (strip_site_test_halo j hx) y
  change |datum x y-baseDatum x|≤2*siteEta j ∧ (point x y ∉ notchDatumPatch j → datum x y=baseDatum x)
  rw [he]
  refine ⟨?_,?_⟩
  · rw [show baseDatum x-2*notchTerm j x y-baseDatum x=-(2*notchTerm j x y) by ring,
      abs_neg,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    exact mul_le_mul_of_nonneg_left
      (notchTerm_le_siteEta j (Ioo_subset_Icc_self (testInterval_subset_square j hx)) y) (by norm_num)
  · intro hn
    have hy : y ∉ notchDatumBand j := fun ht => hn ⟨hx,ht⟩
    have hy' : 2*siteH j ≤ |y-1/2| := by
      by_contra! hh
      exact hy ⟨by linarith only [(abs_lt.mp hh).1],by linarith only [(abs_lt.mp hh).2]⟩
    have hY : 2 ≤ |(y-1/2)/siteH j| := by
      rw [abs_div,abs_of_pos (height_pos j),le_div_iff₀ (height_pos j)]
      exact hy'
    rw [notchTerm,yPatch.zero _ hY,mul_zero,mul_zero,sub_zero]

private theorem real_fidelityDiff_bound {w g h η : ℝ} (hw : |w|≤5)
    (hg : |g|≤4) (hh : |h|≤2) (hgh : |g-h|≤2*η) :
    |(w-g)^2-(w-h)^2|≤32*η := by
  rw [show (w-g)^2-(w-h)^2=(h-g)*(2*w-g-h) by ring,abs_mul]
  have hF : |2*w-g-h|≤16 := by
    have h1 := abs_add_le (2*w) (-g)
    have h2 := abs_add_le (2*w-g) (-h)
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_neg,← sub_eq_add_neg] at h1
    rw [abs_neg,← sub_eq_add_neg] at h2
    linarith only [h1,h2,hw,hg,hh]
  have hgh' : |h-g|≤2*η := by rwa [abs_sub_comm]
  have hη := (abs_nonneg (h-g)).trans hgh'
  have he := mul_le_mul hgh' hF (abs_nonneg _) hη
  linarith only [he]

private theorem stripEnergy_le_of_datum_patch (P : AdmissiblePair)
    {J : Set ℝ} {Q : Set Plane} (hJ : MeasurableSet J) (hQ : MeasurableSet Q)
    (μ ν D : ℝ) (hD : 0≤D) {g h : Plane → ℝ}
    (hNear : ∀ z ∈ stripRegion J \ P.cracks.cut, |μ^2*((P.fit z-g z)^2-(P.fit z-h z)^2)|≤D)
    (hFar : ∀ z ∈ stripRegion J \ P.cracks.cut, z ∉ Q → g z=h z) :
    P.stripEnergy J μ ν g ≤ P.stripEnergy J μ ν h + ENNReal.ofReal D * volume Q := by
  let S := stripRegion J \ P.cracks.cut
  let F (z : Plane) := ENNReal.ofReal (dirichletDensity P.fit z+μ^2*(P.fit z-g z)^2)
  let H (z : Plane) := ENNReal.ofReal (dirichletDensity P.fit z+μ^2*(P.fit z-h z)^2)
  let E := Q.indicator (fun _ : Plane => ENNReal.ofReal D)
  have hS : MeasurableSet S := (stripRegion_measurable hJ).diff P.cracks.cut_measurable
  have hEN : (∫⁻ z in S, E z) ≤ ENNReal.ofReal D * volume Q := by
    calc
      _ ≤ ∫⁻ z, E z := setLIntegral_le_lintegral _ _
      _ = _ := lintegral_indicator_const hQ _
  have hFe : (∫⁻ z in S, F z) ≤ ∫⁻ z in S, H z+E z := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hS] with z hz
    by_cases hq : z ∈ Q
    · have hn := (abs_le.mp (hNear z hz)).2
      have hV : 0≤dirichletDensity P.fit z+μ^2*(P.fit z-h z)^2 := by
        unfold dirichletDensity gradSq
        positivity
      change F z ≤ H z+Q.indicator (fun _ => ENNReal.ofReal D) z
      rw [indicator_of_mem hq,← ENNReal.ofReal_add hV hD]
      apply ENNReal.ofReal_le_ofReal
      nlinarith only [hn]
    · have he := hFar z hz hq
      change F z ≤ H z+Q.indicator (fun _ => ENNReal.ofReal D) z
      simp only [F,H,he,indicator_of_notMem hq,add_zero,le_refl]
  rw [lintegral_add_right _ (measurable_const.indicator hQ)] at hFe
  have hBoth := hFe.trans (add_le_add le_rfl hEN)
  unfold AdmissiblePair.stripEnergy
  change _ + _ ≤ (_ + _) + _
  rw [add_right_comm]
  exact add_le_add hBoth le_rfl

def siteDatumError (j : ℕ) : ℝ := datumError (dyadicScale (j+1))

theorem siteDatumError_nonneg (j : ℕ) : 0≤ siteDatumError j := by
  change 0 ≤ (siteMu j)^2*siteEta j*siteH j
  have h := eta_pos j
  have h' := height_pos j
  positivity

set_option maxHeartbeats 700000 in
/-- Both energy comparisons for changing between the two actual strip data,
with the full crack and Dirichlet terms retained. The error is of the
paper's specified order μ² η h. -/
theorem AdmissiblePair.site_strip_datum_stability (P : AdmissiblePair) (j : ℕ)
    (hB : ∀ z ∈ stripRegion (testInterval j) \ P.cracks.cut, |P.fit z|≤5) (ν : ℝ) :
    P.stripEnergy (testInterval j) (siteMu j) ν stripBaseImage ≤
        P.stripEnergy (testInterval j) (siteMu j) ν fixedImage + ENNReal.ofReal (128*siteDatumError j) ∧
    P.stripEnergy (testInterval j) (siteMu j) ν fixedImage ≤
        P.stripEnergy (testInterval j) (siteMu j) ν stripBaseImage + ENNReal.ofReal (128*siteDatumError j) := by
  let J := testInterval j
  let Q := notchDatumPatch j
  let μ := siteMu j
  let e := siteEta j
  let D := 32*μ^2*e
  have he := eta_pos j
  have hD : 0≤D := by dsimp only [D]; positivity
  have hErr : ENNReal.ofReal D*volume Q ≤ ENNReal.ofReal (128*siteDatumError j) := by
    have h := mul_le_mul_right (notchDatumPatch_volume_le j) (ENNReal.ofReal D)
    rw [← ENNReal.ofReal_mul hD] at h
    have heq : D*(4*siteH j)=128*siteDatumError j := by
      change (32*μ^2*e)*(4*siteH j)=128*(μ^2*e*siteH j)
      ring
    rwa [heq] at h
  have hBase (z : Plane) (hz : z ∈ stripRegion J \ P.cracks.cut) :
      |μ^2*((P.fit z-fixedImage z)^2-(P.fit z-stripBaseImage z)^2)|≤D := by
    have hF := fixedImage_bounded_in_square (stripRegion_subset_square (testInterval_subset_square j) hz.1)
    have hG := stripBaseImage_bounded hz.1
    have ht := real_fidelityDiff_bound (hB z hz) hF hG (fixedImage_strip_difference j hz.1).1
    rw [abs_mul,abs_of_nonneg (sq_nonneg μ)]
    have hh := mul_le_mul_of_nonneg_left ht (sq_nonneg μ)
    dsimp only [D,e]
    linarith only [hh]
  have hF (z : Plane) (hz : z ∈ stripRegion J \ P.cracks.cut) (hzQ : z ∉ Q) :
      fixedImage z=stripBaseImage z := (fixedImage_strip_difference j hz.1).2 hzQ
  have h₁ := stripEnergy_le_of_datum_patch P (J := J) (Q := Q) measurableSet_Ioo
    (notchDatumPatch_measurable j) μ ν D hD (g := fixedImage) (h := stripBaseImage) hBase hF
  have h₂ := stripEnergy_le_of_datum_patch P (J := J) (Q := Q) measurableSet_Ioo
    (notchDatumPatch_measurable j) μ ν D hD (g := stripBaseImage) (h := fixedImage)
    (fun z hz => by
      rw [show μ^2*((P.fit z-stripBaseImage z)^2-(P.fit z-fixedImage z)^2) =
        -(μ^2*((P.fit z-fixedImage z)^2-(P.fit z-stripBaseImage z)^2)) by ring,abs_neg]
      exact hBase z hz)
    (fun z hz h => (hF z hz h).symm)
  exact ⟨h₂.trans (add_le_add le_rfl hErr),h₁.trans (add_le_add le_rfl hErr)⟩

theorem siteDatumError_eventually_lt {α : ℝ} (hα : 0<α) :
    ∀ᶠ j : ℕ in atTop, 128*siteDatumError j < α*siteGap j := by
  have hScale := dyadicScale_diverges.comp (tendsto_add_atTop_nat 1)
  have h := (datum_error_small.const_mul (128:ℝ)).comp hScale
  rw [mul_zero] at h
  have he := h.eventually (gt_mem_nhds hα)
  filter_upwards [he] with j hj
  have hh : (128*siteDatumError j)/siteGap j<α := by
    change 128*(siteDatumError j/siteGap j)<α at hj
    rw [mul_div_assoc]; exact hj
  exact (div_lt_iff₀ (siteGap_pos j)).mp hh

/-- The lower bound transfers to the actual fixed perturbed image on the
twisted strip, keeping any fixed fraction below the proved local gap. -/
theorem eventual_supported_fixedImage_strip_gap_fraction {α : ℝ} (hα : 0≤α) (hα' : α<1) :
    ∀ᶠ j : ℕ in atTop, ∀ P : AdmissiblePair, SupportedIncludingEquality fixedImage 1 P →
      (∀ᵐ y ∂volume.restrict (Ioo (0:ℝ) 1), FitHasTestTwist j (fun x => P.fit (point x y))) →
      (∀ z ∈ stripRegion (testInterval j) \ P.cracks.cut, |P.fit z|≤5) →
      ENNReal.ofReal (testReferenceCost (siteMu_pos j) j+α*siteGap j) <
        P.stripEnergy (testInterval j) (siteMu j) (2/siteMu j) fixedImage := by
  have hScale := siteDatumError_eventually_lt (sub_pos.mpr hα')
  filter_upwards [eventual_supported_planar_notch_gap 5 (by norm_num),hScale] with j hj hs
  intro P hP hTw hB
  let e := testReferenceCost (siteMu_pos j) j
  let δ := siteGap j
  let D := 128*siteDatumError j
  have hG := hj P hP hTw hB
  have hErr := (P.site_strip_datum_stability j hB (2/siteMu j)).1
  have hδ := siteGap_pos j
  have hD : 0≤D := mul_nonneg (by norm_num) (siteDatumError_nonneg j)
  have he : 0≤e := (testReferenceCost_bounds (siteMu_pos j) j).1
  have hE : D<(1-α)*δ := hs
  by_contra! h
  have hh := hErr.trans (add_le_add h le_rfl)
  rw [← ENNReal.ofReal_add (by change 0≤e+α*δ; exact add_nonneg he (mul_nonneg hα hδ.le)) hD] at hh
  exact (not_lt_of_ge (hh.trans (ENNReal.ofReal_le_ofReal (by
    change e+α*δ+D ≤ e+δ
    nlinarith only [hE])))) hG

theorem eventual_supported_fixedImage_strip_gap :
    ∀ᶠ j : ℕ in atTop, ∀ P : AdmissiblePair, SupportedIncludingEquality fixedImage 1 P →
      (∀ᵐ y ∂volume.restrict (Ioo (0:ℝ) 1), FitHasTestTwist j (fun x => P.fit (point x y))) →
      (∀ z ∈ stripRegion (testInterval j) \ P.cracks.cut, |P.fit z|≤5) →
      ENNReal.ofReal (testReferenceCost (siteMu_pos j) j+siteGap j/2) <
        P.stripEnergy (testInterval j) (siteMu j) (2/siteMu j) fixedImage :=
  by
    have h := eventual_supported_fixedImage_strip_gap_fraction (by norm_num : (0:ℝ)≤1/2)
      (by norm_num : (1:ℝ)/2<1)
    refine h.mono fun j hj P hs hTw hB => ?_
    have he : (1/2:ℝ)*siteGap j=siteGap j/2 := by ring
    simpa only [he] using hj P hs hTw hB

#print axioms AdmissiblePair.site_strip_datum_stability
#print axioms eventual_supported_fixedImage_strip_gap_fraction
#print axioms eventual_supported_fixedImage_strip_gap

end
end MumfordShah
