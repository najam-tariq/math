import NT.Analysis.CrackSupport.ActualCollarEnergy

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace MumfordShah
noncomputable section

theorem siteCutoffError_eventually_lt (C : ℝ) {α : ℝ} (hα : 0<α) :
    ∀ᶠ j : ℕ in atTop, siteCutoffError C j < α*siteGap j := by
  have h := (siteCutoffError_div_gap C).eventually (gt_mem_nhds hα)
  filter_upwards [h] with j hj
  exact (div_lt_iff₀ (siteGap_pos j)).mp hj

/-- Quantitative data for the actual splice. Both fits have already been
cut off and agree with the base datum near the two seams. The old fit
has its original cracks, and the new interior fit has only the specified
vertical arcs in the bump. -/
structure CollarReplacementData (P : AdmissiblePair) (j : ℕ) where
  n : ℕ
  c : Fin (n+1) → ℝ
  increasing : StrictMono c
  internal : ∀ i, c i ∈ testInterval j
  localized : ∀ i, c i ∈ Ioo (center j-radius j) (center j+radius j)
  outsideBound :
    energy (siteMu j) (2/siteMu j) fixedImage (P.siteCutoff j) ≤
      energy (siteMu j) (2/siteMu j) fixedImage P+ENNReal.ofReal (siteGap j/16)
  insideGain :
    ((verticalExtrusion (siteMu j) j n c increasing internal).siteCutoff j).stripEnergy
        (testInterval j) (siteMu j) (2/siteMu j) fixedImage + ENNReal.ofReal (9*siteGap j/16) ≤
      (P.siteCutoff j).stripEnergy (testInterval j) (siteMu j) (2/siteMu j) fixedImage

def CollarReplacementData.interior {P : AdmissiblePair} {j : ℕ} (D : CollarReplacementData P j) : AdmissiblePair :=
  (verticalExtrusion (siteMu j) j D.n D.c D.increasing D.internal).siteCutoff j

theorem CollarReplacementData.fits_match_near {P : AdmissiblePair} {j : ℕ} (D : CollarReplacementData P j)
    (right : Bool) {x : ℝ} (hx : |x-siteSeam j right|≤radius j/4) (y : ℝ) :
    (P.siteCutoff j).fit (point x y)=baseDatum x ∧
      D.interior.fit (point x y)=baseDatum x :=
  ⟨P.siteCutoff_near_seam j right hx y,
    (verticalExtrusion (siteMu j) j D.n D.c D.increasing D.internal).siteCutoff_near_seam j right hx y⟩

/-- All analytical estimates required for the strict replacement are now
on actual admissible pairs. Only the geometric splice remains. -/
theorem eventual_collar_replacement_data :
    ∀ᶠ j : ℕ in atTop, ∀ P : AdmissiblePair, SupportedIncludingEquality fixedImage 1 P →
      BoundedPlanarFit P → Nonempty (CollarReplacementData P j) := by
  obtain ⟨C,hC,hC'⟩ := exists_uniform_collarCutoff_derivative
  have hε : (0:ℝ)<1/16 := by norm_num
  have hLo := eventual_supported_fixedImage_strip_gap_fraction (by norm_num : (0:ℝ)≤3/4)
    (by norm_num : (3:ℝ)/4<1)
  filter_upwards [hLo,
    siteCutoffError_eventually_lt C hε,siteDatumError_eventually_lt hε] with j hG hCut hDat
  intro P hs hB
  let μ := siteMu j
  let δ := siteGap j
  let e := testReferenceCost (siteMu_pos j) j
  let Q := P.siteCutoff j
  have hd : 0≤δ := (siteGap_pos j).le
  have he : 0≤e := (testReferenceCost_bounds (siteMu_pos j) j).1
  have hcut : siteCutoffError C j ≤ δ/16 := by
    have h := hCut.le
    change _ ≤ (1/16)*δ at h
    linarith only [h]
  have hdat : 128*siteDatumError j ≤ δ/16 := by
    have h := hDat.le
    change _ ≤ (1/16)*δ at h
    linarith only [h]
  have hQ := P.full_collar_energy_fixedImage j hC hC' hs hB (2/μ)
  have hUpper : energy μ (2/μ) fixedImage Q ≤
      energy μ (2/μ) fixedImage P+ENNReal.ofReal (δ/16) :=
    hQ.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hcut))
  have hsQ : SupportedIncludingEquality fixedImage 1 Q := hs
  have hBQ (z : Plane) (hz : z ∈ stripRegion (testInterval j) \ Q.cracks.cut) : |Q.fit z|≤5 :=
    P.siteCutoff_intact_bound j (stripRegion_subset_square (testInterval_subset_square j) hz.1) (hB z)
  have hLow := hG Q hsQ (Eventually.of_forall fun y => P.siteCutoff_twist j y) hBQ
  obtain ⟨n,c,hcs,hci,hLoc,hE⟩ := exists_cutoff_optimal_verticalExtrusion_upper j hC hC'
  refine ⟨⟨n,c,hcs,hci,hLoc,hUpper,?_⟩⟩
  let U := (verticalExtrusion μ j n c hcs hci).siteCutoff j
  have hUp : U.stripEnergy (testInterval j) μ (2/μ) fixedImage ≤
      ENNReal.ofReal e+ENNReal.ofReal (δ/16)+ENNReal.ofReal (δ/16) :=
    hE.trans (add_le_add (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hdat)) (ENNReal.ofReal_le_ofReal hcut))
  refine (add_le_add hUp le_rfl).trans (le_trans ?_ hLow.le)
  change ENNReal.ofReal e+ENNReal.ofReal (δ/16)+ENNReal.ofReal (δ/16)+ENNReal.ofReal (9*δ/16) ≤
    ENNReal.ofReal (e+(3/4)*δ)
  have h16 : 0≤δ/16 := by positivity
  have h4 : 0≤9*δ/16 := by positivity
  rw [← ENNReal.ofReal_add he h16,← ENNReal.ofReal_add (add_nonneg he h16) h16,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg he h16) h16) h4]
  exact ENNReal.ofReal_le_ofReal (by linarith only [hd])

#print axioms CollarReplacementData.fits_match_near
#print axioms eventual_collar_replacement_data

end
end MumfordShah
