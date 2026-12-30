import NT.Analysis.CrackSupport.PairedCollarEnergy

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace MumfordShah
noncomputable section

theorem siteCollar_gap (j : ℕ) : testLeft j+2*radius j ≤ testRight j-2*radius j := by
  unfold testLeft testRight
  linarith only [radius_pos j]

theorem AdmissiblePair.collarDelta_at_outer_end (P : AdmissiblePair) (j : ℕ) (right : Bool)
    {x : ℝ} (hx : |x-siteSeam j right|=2*radius j) (y : ℝ) :
    P.collarDelta j y x=0 := by
  have hx' : x ∈ siteCollar j right := by
    obtain ⟨hL,hR⟩ := abs_le.mp hx.le
    exact ⟨by linarith only [hL],by linarith only [hR]⟩
  have h := (siteMultiplier_on_collar hx').1.trans (collarMultiplier_off hx.ge).1
  rw [AdmissiblePair.collarDelta,P.siteCutoff_fit_point,h,one_mul]
  ring

theorem AdmissiblePair.collarDelta_on_seam (P : AdmissiblePair) (j : ℕ) (right : Bool) (y : ℝ) :
    P.collarDelta j y (siteSeam j right) =
      baseDatum (siteSeam j right)-P.fit (point (siteSeam j right) y) := by
  have h : |siteSeam j right-siteSeam j right|≤radius j/4 := by
    rw [sub_self,abs_zero]
    exact div_nonneg (radius_pos j).le (by norm_num)
  rw [AdmissiblePair.collarDelta,P.siteCutoff_near_seam j right h y]

theorem siteCollar_outer_end_abs (j : ℕ) (right : Bool) :
    |siteSeam j right-2*radius j-siteSeam j right|=2*radius j ∧
    |siteSeam j right+2*radius j-siteSeam j right|=2*radius j := by
  have h : 0≤2*radius j := mul_nonneg (by norm_num) (radius_pos j).le
  constructor
  · rw [show siteSeam j right-2*radius j-siteSeam j right=-(2*radius j) by ring,abs_neg,abs_of_nonneg h]
  · rw [show siteSeam j right+2*radius j-siteSeam j right=2*radius j by ring,abs_of_nonneg h]

/-- For the actual original square, both collars are full. The affine
horizontal flux cancels on each collar separately, because the change
in fit vanishes at both endpoints. -/
theorem AdmissiblePair.full_collar_energy_fixedImage (P : AdmissiblePair) (j : ℕ)
    {C : ℝ} (hC : 0≤C) (hC' : ∀ t : ℝ, |deriv yPatch.f t|≤C)
    (hs : SupportedIncludingEquality fixedImage 1 P)
    (hB : BoundedPlanarFit P) (ν : ℝ) :
    energy (siteMu j) ν fixedImage (P.siteCutoff j) ≤
      energy (siteMu j) ν fixedImage P + ENNReal.ofReal (siteCutoffError C j) := by
  let r := radius j
  let A := testLeft j
  let B := testRight j
  let a := A-2*r
  let b := A+2*r
  let c := B-2*r
  let d := B+2*r
  have hr := radius_pos j
  have hab : a≤b := by dsimp [a,b]; linarith only [hr]
  have hcd : c≤d := by dsimp [c,d]; linarith only [hr]
  have hbc : b≤c := siteCollar_gap j
  have hL : Icc a b ⊆ siteCollar j false := Subset.rfl
  have hR : Icc c d ⊆ siteCollar j true := Subset.rfl
  have hIn : Ioo a b ∪ Ioo c d ⊆ Ioo (0:ℝ) 1 := by
    intro x hx
    rcases hx with hl|hr
    · exact siteCollar_in_unit (hL (Ioo_subset_Icc_self hl))
    · exact siteCollar_in_unit (hR (Ioo_subset_Icc_self hr))
  have hOff (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1 \ (Ioo a b ∪ Ioo c d)) (right : Bool) :
      2*r ≤ |x-siteSeam j right| := by
    by_contra! he
    obtain ⟨h1,h2⟩ := abs_lt.mp he
    cases right with
    | false =>
      change -(2*r)<x-A at h1
      change x-A<2*r at h2
      exact hx.2 (Or.inl ⟨by dsimp [a]; linarith only [h1],by dsimp [b]; linarith only [h2]⟩)
    | true =>
      change -(2*r)<x-B at h1
      change x-B<2*r at h2
      exact hx.2 (Or.inr ⟨by dsimp [c]; linarith only [h1],by dsimp [d]; linarith only [h2]⟩)
  have hI (y : ℝ) (hy : y ∈ Ioo 0 1) (t : ℝ) (ht : t ∈ Icc a b ∪ Icc c d) :
      point t y ∈ unitSquare \ P.cracks.cut := by
    rcases ht with hl|hr
    · exact P.intact_on_supported_collar hs (hL hl) hy
    · exact P.intact_on_supported_collar hs (hR hr) hy
  have hg (y : ℝ) (_ : y ∈ Ioo (0:ℝ) 1) (t : ℝ) (ht : t ∈ Icc a b ∪ Icc c d) :
      fixedImage (point t y)=baseDatum t := by
    rcases ht with hl|hr
    · exact (siteCollar_affine_data (hL hl) y).2
    · exact (siteCollar_affine_data (hR hr) y).2
  have hF (y : ℝ) (_ : y ∈ Ioo (0:ℝ) 1) :
      (P.collarDelta j y b-P.collarDelta j y a)+(P.collarDelta j y d-P.collarDelta j y c)=0 := by
    have hFa : P.collarDelta j y a=0 := P.collarDelta_at_outer_end j false (siteCollar_outer_end_abs j false).1 y
    have hFb : P.collarDelta j y b=0 := P.collarDelta_at_outer_end j false (siteCollar_outer_end_abs j false).2 y
    have hFc : P.collarDelta j y c=0 := P.collarDelta_at_outer_end j true (siteCollar_outer_end_abs j true).1 y
    have hFd : P.collarDelta j y d=0 := P.collarDelta_at_outer_end j true (siteCollar_outer_end_abs j true).2 y
    rw [hFa,hFb,hFc,hFd]
    simp
  rw [(P.siteCutoff j).energy_eq_full_strip,P.energy_eq_full_strip]
  exact P.paired_collar_strip_energy j hC hC' measurableSet_Ioo Subset.rfl hab hbc hcd hL hR hIn
    hOff hI fixedImage_smooth.continuous.measurable hg (fun y _ x _ => hB (point x y)) hF ν

/-- In the physical strip the two inside half-collars share the same
affine datum slope. Their total flux vanishes because the residual
values agree across the seam, not because either half has zero flux. -/
theorem AdmissiblePair.half_collar_strip_energy_fixedImage (P : AdmissiblePair) (j : ℕ)
    {C : ℝ} (hC : 0≤C) (hC' : ∀ t : ℝ, |deriv yPatch.f t|≤C)
    (hI : ∀ right, ∀ x ∈ siteCollar j right, ∀ y ∈ Ioo (0:ℝ) 1,
      point x y ∈ unitSquare \ P.cracks.cut)
    (hTw : ∀ y ∈ Ioo (0:ℝ) 1, P.fit (point (testRight j) y)-P.fit (point (testLeft j) y)=testTwist j)
    (hB : ∀ z ∈ stripRegion (testInterval j) \ P.cracks.cut, |P.fit z|≤5) (ν : ℝ) :
    (P.siteCutoff j).stripEnergy (testInterval j) (siteMu j) ν fixedImage ≤
      P.stripEnergy (testInterval j) (siteMu j) ν fixedImage + ENNReal.ofReal (siteCutoffError C j) := by
  let r := radius j
  let A := testLeft j
  let B := testRight j
  let b := A+2*r
  let c := B-2*r
  have hr := radius_pos j
  have hab : A≤b := by dsimp [b]; linarith only [hr]
  have hcd : c≤B := by dsimp [c]; linarith only [hr]
  have hbc : b≤c := siteCollar_gap j
  have hL : Icc A b ⊆ siteCollar j false := Icc_subset_Icc
    (by change A-2*r≤A; linarith only [hr]) le_rfl
  have hR : Icc c B ⊆ siteCollar j true := Icc_subset_Icc le_rfl
    (by change B≤B+2*r; linarith only [hr])
  have hIn : Ioo A b ∪ Ioo c B ⊆ testInterval j := by
    intro t ht
    rcases ht with hl|hr
    · exact ⟨hl.1,hl.2.trans_le (hbc.trans hcd)⟩
    · exact ⟨(hab.trans hbc).trans_lt hr.1,hr.2⟩
  have hOut (x : ℝ) (hx : x ∈ testInterval j \ (Ioo A b ∪ Ioo c B)) (right : Bool) :
      2*r ≤ |x-siteSeam j right| := by
    by_contra! he
    obtain ⟨h1,h2⟩ := abs_lt.mp he
    have hA : A<x := hx.1.1
    have hB' : x<B := hx.1.2
    cases right with
    | false =>
      change x-A<2*r at h2
      exact hx.2 (Or.inl ⟨hA,by dsimp [b]; linarith only [h2]⟩)
    | true =>
      change -(2*r)<x-B at h1
      exact hx.2 (Or.inr ⟨by dsimp [c]; linarith only [h1],hB'⟩)
  have hi (y : ℝ) (hy : y ∈ Ioo 0 1) (t : ℝ) (ht : t ∈ Icc A b ∪ Icc c B) :
      point t y ∈ unitSquare \ P.cracks.cut := by
    rcases ht with hl|hr
    · exact hI false t (hL hl) y hy
    · exact hI true t (hR hr) y hy
  have hg (y : ℝ) (_ : y ∈ Ioo (0:ℝ) 1) (t : ℝ) (ht : t ∈ Icc A b ∪ Icc c B) :
      fixedImage (point t y)=baseDatum t := by
    rcases ht with hl|hr
    · exact (siteCollar_affine_data (hL hl) y).2
    · exact (siteCollar_affine_data (hR hr) y).2
  have hB' (y : ℝ) (hy : y ∈ Ioo 0 1) (x : ℝ) (hx : x ∈ Ioo A b ∪ Ioo c B) :
      |P.fit (point x y)|≤5 := by
    have hCl : x ∈ Icc A b ∪ Icc c B := by
      rcases hx with hl|hr
      · exact Or.inl (Ioo_subset_Icc_self hl)
      · exact Or.inr (Ioo_subset_Icc_self hr)
    exact hB _ ⟨⟨hIn hx,hy⟩,(hi y hy x hCl).2⟩
  have hF (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) :
      (P.collarDelta j y b-P.collarDelta j y A)+(P.collarDelta j y B-P.collarDelta j y c)=0 := by
    have hdA : P.collarDelta j y A=baseDatum A-P.fit (point A y) := P.collarDelta_on_seam j false y
    have hdB : P.collarDelta j y B=baseDatum B-P.fit (point B y) := P.collarDelta_on_seam j true y
    have hFb : P.collarDelta j y b=0 := P.collarDelta_at_outer_end j false (siteCollar_outer_end_abs j false).2 y
    have hFc : P.collarDelta j y c=0 := P.collarDelta_at_outer_end j true (siteCollar_outer_end_abs j true).1 y
    rw [hdA,hdB,hFb,hFc]
    have ht := hTw y hy
    change P.fit (point B y)-P.fit (point A y)=baseDatum B-baseDatum A at ht
    linarith only [ht]
  exact P.paired_collar_strip_energy j hC hC' measurableSet_Ioo (testInterval_subset_square j) hab hbc hcd hL hR hIn
    hOut hi fixedImage_smooth.continuous.measurable hg hB' hF ν

theorem verticalExtrusion_intact_collar (μ : ℝ) (j n : ℕ)
    (c : Fin (n+1) → ℝ) (hs : StrictMono c) (hc : ∀ i, c i ∈ testInterval j)
    (hLoc : ∀ i, c i ∈ Ioo (center j-radius j) (center j+radius j))
    (right : Bool) (x : ℝ) (hx : x ∈ siteCollar j right) (y : ℝ) (hy : y ∈ Ioo 0 1) :
    point x y ∈ unitSquare \ (verticalExtrusion μ j n c hs hc).cracks.cut := by
  refine ⟨⟨siteCollar_in_unit hx,hy⟩,?_⟩
  intro h
  obtain ⟨i,hi⟩ := ((verticalCracks_cut_iff c (testCuts_closed_square hc) hs.injective).mp h).2.2
  obtain ⟨h1,h2⟩ := hLoc i
  have hn : |x-center j|<radius j := abs_lt.mpr ⟨by linarith only [hi,h1],by linarith only [hi,h2]⟩
  have hh := (siteCollar_buffer hx).1
  linarith only [hn,hh,radius_pos j]

theorem verticalExtrusion_seam_value_twist (μ : ℝ) (j n : ℕ)
    (c : Fin (n+1) → ℝ) (hs : StrictMono c) (hc : ∀ i, c i ∈ testInterval j) (y : ℝ) :
    (verticalExtrusion μ j n c hs hc).fit (point (testRight j) y) -
      (verticalExtrusion μ j n c hs hc).fit (point (testLeft j) y)=testTwist j := by
  have hl := cutRefitValue_left μ j n c (hc 0).1
  have hr := cutRefitValue_right μ j n c hs.monotone (hc (Fin.last n)).2
  rw [test_left_add_period j] at hl
  rw [verticalExtrusion_fit_point,verticalExtrusion_fit_point,hl,hr]
  ring

theorem exists_cutoff_optimal_verticalExtrusion_upper (j : ℕ)
    {C : ℝ} (hC : 0≤C) (hC' : ∀ t : ℝ, |deriv yPatch.f t|≤C) :
    ∃ (n : ℕ) (c : Fin (n+1) → ℝ) (hs : StrictMono c) (hc : ∀ i, c i ∈ testInterval j),
      (∀ i, c i ∈ Ioo (center j-radius j) (center j+radius j)) ∧
      ((verticalExtrusion (siteMu j) j n c hs hc).siteCutoff j).stripEnergy
        (testInterval j) (siteMu j) (2/siteMu j) fixedImage ≤
          ENNReal.ofReal (testReferenceCost (siteMu_pos j) j) +
          ENNReal.ofReal (128*siteDatumError j) + ENNReal.ofReal (siteCutoffError C j) := by
  obtain ⟨n,c,hs,hc,hLoc,hE⟩ := exists_optimal_verticalExtrusion_fixedImage_upper j
  let P := verticalExtrusion (siteMu j) j n c hs hc
  have hcst := P.half_collar_strip_energy_fixedImage j hC hC'
    (verticalExtrusion_intact_collar (siteMu j) j n c hs hc hLoc)
    (fun y _ => verticalExtrusion_seam_value_twist (siteMu j) j n c hs hc y)
    (verticalExtrusion_bounded_on_strip (siteMu_pos j) j n c hs hc) (2/siteMu j)
  exact ⟨n,c,hs,hc,hLoc,hcst.trans (add_le_add hE le_rfl)⟩

#print axioms AdmissiblePair.full_collar_energy_fixedImage
#print axioms AdmissiblePair.half_collar_strip_energy_fixedImage
#print axioms exists_cutoff_optimal_verticalExtrusion_upper

end
end MumfordShah
