/- Frozen reference for family 025. Keep separate from the candidate import graph. -/
import NT.Analysis.CrackSupport.ExteriorCracks
import NT.Analysis.CrackSupport.CrackMerge

open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff

namespace MumfordShah
noncomputable section

theorem CollarReplacementData.interior_carrier_x {P : AdmissiblePair} {j : ℕ}
    (D : CollarReplacementData P j) :
    D.interior.cracks.closedCarrier ⊆ {z | coordCLM 0 z ∈ testInterval j} := by
  intro z hz
  change z ∈ (↑(∅ : Finset Plane) : Set Plane) ∪ ⋃ i, point (D.c i) '' Icc (0:ℝ) 1 at hz
  rcases hz with h|h
  · simp at h
  · obtain ⟨i,t,_,rfl⟩ := mem_iUnion.mp h
    exact D.internal i

theorem CollarReplacementData.interior_cut_subset {P : AdmissiblePair} {j : ℕ}
    (D : CollarReplacementData P j) : D.interior.cracks.cut ⊆ stripRegion (testInterval j) := by
  intro z hz
  exact ⟨D.interior_carrier_x hz.2,hz.1.2⟩

def CollarReplacementData.splicedFit {P : AdmissiblePair} {j : ℕ} (D : CollarReplacementData P j) : Plane → ℝ := by
  classical
  exact (stripRegion (testInterval j)).piecewise D.interior.fit (P.siteCutoff j).fit

theorem CollarReplacementData.splicedFit_near_inside {P : AdmissiblePair} {j : ℕ}
    (D : CollarReplacementData P j) {z : Plane} (hz : z ∈ stripRegion (testInterval j)) :
    D.splicedFit =ᶠ[𝓝 z] D.interior.fit := by
  classical
  have hOpen : IsOpen (stripRegion (testInterval j)) := by
    change IsOpen ((coordCLM 0) ⁻¹' testInterval j ∩ (coordCLM 1) ⁻¹' Ioo (0:ℝ) 1)
    exact (isOpen_Ioo.preimage (coordCLM 0).continuous).inter
      (isOpen_Ioo.preimage (coordCLM 1).continuous)
  have hN : ∀ᶠ w in 𝓝 z, w ∈ stripRegion (testInterval j) := hOpen.mem_nhds hz
  exact hN.mono fun w hw => by simp [CollarReplacementData.splicedFit,Set.piecewise,hw]

theorem CollarReplacementData.splicedFit_at_seam {P : AdmissiblePair} {j : ℕ}
    (D : CollarReplacementData P j) (right : Bool)
    {z : Plane} (hz : coordCLM 0 z=siteSeam j right) :
    D.splicedFit =ᶠ[𝓝 z] (P.siteCutoff j).fit := by
  classical
  have hRad : 0<radius j/4 := by have h := radius_pos j; positivity
  have hc : Continuous (fun w : Plane => |coordCLM 0 w-siteSeam j right|) :=
    ((coordCLM 0).continuous.sub continuous_const).abs
  have hV : |coordCLM 0 z-siteSeam j right|<radius j/4 := by rw [hz,sub_self,abs_zero]; exact hRad
  have hN := (hc.continuousAt (x := z)).tendsto.eventually (Iio_mem_nhds hV)
  filter_upwards [hN] with w (hw : |coordCLM 0 w-siteSeam j right|<radius j/4)
  obtain ⟨⟨x,y⟩,rfl⟩ := pointEquiv.surjective w
  have he : |x-siteSeam j right|≤radius j/4 := hw.le
  obtain ⟨hO,hI⟩ := D.fits_match_near right he y
  change D.splicedFit (point x y)=(P.siteCutoff j).fit (point x y)
  by_cases hh : point x y ∈ stripRegion (testInterval j)
  · simpa only [CollarReplacementData.splicedFit,Set.piecewise,if_pos hh] using hI.trans hO.symm
  · simp [CollarReplacementData.splicedFit,Set.piecewise,hh]

theorem CollarReplacementData.splicedFit_near_outside {P : AdmissiblePair} {j : ℕ}
    (D : CollarReplacementData P j) {z : Plane} (hz : z∈exteriorOfSite j) :
    D.splicedFit =ᶠ[𝓝 z] (P.siteCutoff j).fit := by
  classical
  rcases ((mem_exteriorOfSite_iff j z).mp hz).2 with hL|hR
  · rcases lt_or_eq_of_le hL with hl|hl
    · have h := (coordCLM 0).continuous.continuousAt.tendsto.eventually (Iio_mem_nhds hl)
      filter_upwards [h] with w (hw : coordCLM 0 w < testLeft j)
      have hn : w ∉ stripRegion (testInterval j) := fun hh => (not_lt_of_ge hw.le) hh.1.1
      simp [CollarReplacementData.splicedFit,Set.piecewise,hn]
    · exact D.splicedFit_at_seam false hl
  · rcases lt_or_eq_of_le hR with hr|hr
    · have h := (coordCLM 0).continuous.continuousAt.tendsto.eventually (Ioi_mem_nhds hr)
      filter_upwards [h] with w (hw : testRight j < coordCLM 0 w)
      have hn : w ∉ stripRegion (testInterval j) := fun hh => (not_lt_of_ge hw.le) hh.1.2
      simp [CollarReplacementData.splicedFit,Set.piecewise,hn]
    · exact D.splicedFit_at_seam true hr.symm

/-- The two genuine finite-arc systems and the two local fits produce an
admissible ordinary planar pair, even when the original arc parameters
cross a seam along the physical boundary. -/
theorem verifiedStripJoin {P : AdmissiblePair} {j : ℕ} (hs : SupportedIncludingEquality fixedImage 1 P)
    (D : CollarReplacementData P j) :
    ∃ N : AdmissiblePair, StripJoinMatch N (P.siteCutoff j) D.interior j := by
  let parts (i : Fin P.cracks.count) :=
    Classical.choice (supported_arc_has_seamPartition P hs j i)
  let E := exteriorCrackSystem P.cracks j parts
  let T := D.interior.cracks
  have hCarrier : Disjoint E.closedCarrier T.closedCarrier := by
    apply Set.disjoint_left.mpr
    intro z hz ht
    have hOut : exteriorCoordinate j z := exteriorCrackSystem_carrier_outside P.cracks j parts hz
    have hIn : coordCLM 0 z ∈ testInterval j := D.interior_carrier_x ht
    exact hOut.elim (fun h => (not_lt_of_ge h) hIn.1) (fun h => (not_lt_of_ge h) hIn.2)
  let R := E.merge T hCarrier
  let J := stripRegion (testInterval j)
  let O := exteriorOfSite j
  have hE : E.cut=O∩P.cracks.cut := exteriorCrackSystem_cut_eq P hs j parts
  have hRt : R.cut=(O∩P.cracks.cut)∪T.cut := by rw [CrackSystem.merge_cut,hE]
  have hT : T.cut ⊆ J := D.interior_cut_subset
  have hInside : J∩R.cut=J∩T.cut := by
    rw [hRt]
    ext z
    constructor
    · rintro ⟨hz,hl|hr⟩
      · exact (hl.1.2 hz).elim
      · exact ⟨hz,hr⟩
    · rintro ⟨hz,ht⟩
      exact ⟨hz,Or.inr ht⟩
  have hOutside : O∩R.cut=O∩(P.siteCutoff j).cracks.cut := by
    rw [hRt]
    ext z
    constructor
    · rintro ⟨hz,hl|hr⟩
      · exact hl
      · exact (hz.2 (hT hr)).elim
    · rintro ⟨hz,hcut⟩
      exact ⟨hz,Or.inl ⟨hz,hcut⟩⟩
  let N : AdmissiblePair := {
    cracks := R
    fit := D.splicedFit
    differentiable := by
      intro z hz
      by_cases h : z ∈ J
      · have hI : z∈unitSquare \ T.cut := by
          refine ⟨hz.1,fun hh => hz.2 ?_⟩
          have he : z ∈ J∩T.cut := ⟨h,hh⟩
          rw [← hInside] at he
          exact he.2
        exact ((D.splicedFit_near_inside h).differentiableAt_iff.mpr
          (D.interior.fit_differentiableAt_intact hI)).differentiableWithinAt
      · have hO : z∈O := ⟨hz.1,h⟩
        have hI : z∈unitSquare \ (P.siteCutoff j).cracks.cut := by
          refine ⟨hz.1,fun hh => hz.2 ?_⟩
          have he : z ∈ O∩(P.siteCutoff j).cracks.cut := ⟨hO,hh⟩
          rw [← hOutside] at he
          exact he.2
        exact ((D.splicedFit_near_outside hO).differentiableAt_iff.mpr
          ((P.siteCutoff j).fit_differentiableAt_intact hI)).differentiableWithinAt }
  exact ⟨N,hInside,hOutside,fun _ => D.splicedFit_near_inside,fun _ => D.splicedFit_near_outside⟩

/-- The uniform improvement applies to every supported physical pair.
First bound its fit by differentiable saturation, then splice the two
prepared physical competitors at the checked seams. -/
theorem eventually_uniform_site_replacement :
    ∀ᶠ j : ℕ in atTop, ∀ P : AdmissiblePair, SupportedIncludingEquality fixedImage 1 P →
      ∃ N : AdmissiblePair, energy (siteMu j) (2/siteMu j) fixedImage N+
        ENNReal.ofReal (siteGap j/2) ≤ energy (siteMu j) (2/siteMu j) fixedImage P := by
  filter_upwards [eventual_collar_replacement_data] with j hReady
  intro P hs
  let Q := P.saturated 4
  have hSupport : SupportedIncludingEquality fixedImage 1 Q := hs
  obtain ⟨hB,hE⟩ := P.saturated_fixedImage_competitor (siteMu j) (2/siteMu j)
  obtain ⟨D⟩ := hReady Q hSupport hB
  obtain ⟨N,hN⟩ := verifiedStripJoin hSupport D
  exact ⟨N,(D.global_gain_of_join hN).trans hE⟩

theorem siteGap_half_eq_uniform_margin (j : ℕ) :
    siteGap j/2=siteEta j/(200*siteMu j) := by
  change (siteEta j/(100*siteMu j))/2=_
  ring

/-- The verified uniform margin is η/(200μ) at each sufficiently late
site. Both infima here range over the original physical classes. -/
theorem eventual_quantitative_planar_infimum_gap :
    ∀ᶠ j : ℕ in atTop,
      (⨅ N : AdmissiblePair, energy (siteMu j) (2/siteMu j) fixedImage N)+
        ENNReal.ofReal (siteEta j/(200*siteMu j)) ≤
      ⨅ P : {P : AdmissiblePair // SupportedIncludingEquality fixedImage 1 P},
        energy (siteMu j) (2/siteMu j) fixedImage P := by
  filter_upwards [eventually_uniform_site_replacement] with j hj
  rw [← siteGap_half_eq_uniform_margin]
  apply le_iInf
  intro P
  obtain ⟨N,hN⟩ := hj P.val P.property
  exact (add_le_add (iInf_le (fun N : AdmissiblePair => energy (siteMu j) (2/siteMu j) fixedImage N) N)
    le_rfl).trans hN

/-- The archived strict global inequality of the two original planar
infima for a single smooth datum and arbitrarily large dyadic fidelity. -/
theorem archivedCounterexample_verified : ArchivedCounterexample :=
  archivedCounterexample_of_eventual_splice
    (Eventually.of_forall fun _ _ hs _ D => verifiedStripJoin hs D)

/-- The fixed datum is smooth on the whole plane, and the two original
global infima have a strict gap at all sufficiently late archived scales. -/
theorem fixed_smooth_archived_counterexample : ContDiff ℝ ∞ fixedImage ∧ ArchivedCounterexample :=
  ⟨fixedImage_smooth,archivedCounterexample_verified⟩

/-- The precise finite-parameter crack-support prediction fails along
the archived unbounded sequence, with the original threshold. -/
theorem mumford_shah_support_prediction_false :
    Tendsto (fun j => fidelity (dyadicScale j)) atTop atTop ∧
      ∀ᶠ j : ℕ in atTop,
        ¬ SupportPredictionAt (fidelity (dyadicScale j)) (2/fidelity (dyadicScale j)) fixedImage := by
  refine ⟨archivedCounterexample_verified.1,?_⟩
  filter_upwards [archivedCounterexample_verified.2] with j hj
  apply strict_gap_excludes_supported_minimum _ hj
  unfold fidelity dyadicScale
  positivity

#print axioms verifiedStripJoin
#print axioms eventually_uniform_site_replacement
#print axioms siteGap_half_eq_uniform_margin
#print axioms eventual_quantitative_planar_infimum_gap
#print axioms archivedCounterexample_verified
#print axioms fixed_smooth_archived_counterexample
#print axioms mumford_shah_support_prediction_false

end
end MumfordShah
