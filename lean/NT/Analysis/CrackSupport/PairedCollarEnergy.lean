import NT.Analysis.CrackSupport.CollarSliceAccount

open Set Filter MeasureTheory
open scoped ENNReal

namespace MumfordShah
noncomputable section

/-- Both interval contributions are combined in the real slice accounts
before returning to extended nonnegative integrals. This permits the
signed affine flux from one interval to cancel the other. -/
theorem AdmissiblePair.paired_collar_slice_energy (P : AdmissiblePair) (j : ℕ)
    {C : ℝ} (hC : 0≤C) (hC' : ∀ t : ℝ, |deriv yPatch.f t|≤C)
    {a b c d y : ℝ} (hab : a≤b) (hbc : b≤c) (hcd : c≤d)
    (hL : Icc a b ⊆ siteCollar j false) (hR : Icc c d ⊆ siteCollar j true)
    (hI : ∀ t ∈ Icc a b ∪ Icc c d, point t y ∈ unitSquare \ P.cracks.cut)
    {g : Plane → ℝ} (hgM : Measurable g) (hg : ∀ t ∈ Icc a b ∪ Icc c d, g (point t y)=baseDatum t)
    (hB : ∀ t ∈ Ioo a b ∪ Ioo c d, |P.fit (point t y)|≤5)
    (hFlux : (P.collarDelta j y b-P.collarDelta j y a)+(P.collarDelta j y d-P.collarDelta j y c)=0) :
    (∫⁻ x in Ioo a b ∪ Ioo c d, (P.siteCutoff j).maskedBulk (siteMu j) g (point x y)) ≤
      (∫⁻ x in Ioo a b ∪ Ioo c d, P.maskedBulk (siteMu j) g (point x y)) +
        ENNReal.ofReal (siteCutoffError C j) := by
  let μ := siteMu j
  let Q := P.siteCutoff j
  let F (t : ℝ) := P.maskedBulk μ g (point t y)
  let G (t : ℝ) := Q.maskedBulk μ g (point t y)
  let E := siteCutoffError C j
  have hE : 0≤E := siteCutoffError_nonneg C j
  have hDisj : Disjoint (Ioo a b) (Ioo c d) := Set.disjoint_left.mpr fun _ hx hy =>
    (not_lt_of_ge (hx.2.le.trans hbc)) hy.1
  change (∫⁻ x in Ioo a b ∪ Ioo c d, G x) ≤ (∫⁻ x in Ioo a b ∪ Ioo c d, F x)+ENNReal.ofReal E
  rw [lintegral_union measurableSet_Ioo hDisj,lintegral_union measurableSet_Ioo hDisj]
  by_cases hFin : (∫⁻ x in Ioo a b, F x)+(∫⁻ x in Ioo c d, F x)=∞
  · rw [hFin,top_add]; exact le_top
  have hFinL : (∫⁻ x in Ioo a b, F x)≠∞ := ne_top_of_le_ne_top hFin le_self_add
  have hFinR : (∫⁻ x in Ioo c d, F x)≠∞ := ne_top_of_le_ne_top hFin le_add_self
  obtain ⟨L⟩ := P.collar_slice_account j hC hC' hab
    (fun t ht => hI t (Or.inl ht)) hL hgM (fun t ht => hg t (Or.inl ht))
    (fun t ht => hB t (Or.inl ht)) hFinL
  obtain ⟨R⟩ := P.collar_slice_account j hC hC' hcd
    (fun t ht => hI t (Or.inr ht)) hR hgM (fun t ht => hg t (Or.inr ht))
    (fun t ht => hB t (Or.inr ht)) hFinR
  have hA : 0<a := (siteCollar_in_unit (hL ⟨le_rfl,hab⟩)).1
  have hD : d<1 := (siteCollar_in_unit (hR ⟨hcd,le_rfl⟩)).2
  have hWidth : (b-a)+(d-c) ≤ 1 := by linarith only [hA,hD,hbc]
  have hWidth' := mul_le_mul_of_nonneg_left hWidth hE
  have hF := congrArg ((2*collarGrade j)*·) hFlux
  have h : L.new+R.new≤L.old+R.old+E := by
    change _ ≤ _ + _ + siteCutoffError C j
    nlinarith only [L.bound,R.bound,hWidth',hF]
  change (∫⁻ x in Ioo a b, Q.maskedBulk μ g (point x y))+
     (∫⁻ x in Ioo c d, Q.maskedBulk μ g (point x y)) ≤
    (∫⁻ x in Ioo a b, P.maskedBulk μ g (point x y))+
    (∫⁻ x in Ioo c d, P.maskedBulk μ g (point x y))+ENNReal.ofReal E
  rw [L.new_eq,R.new_eq,L.old_eq,R.old_eq,← ENNReal.ofReal_add L.new_nonneg R.new_nonneg,
    ← ENNReal.ofReal_add L.old_nonneg R.old_nonneg,← ENNReal.ofReal_add (add_nonneg L.old_nonneg R.old_nonneg) hE]
  exact ENNReal.ofReal_le_ofReal h

/-- Integrate the two real-accounted collars into the actual planar
energy, preserving the crack term and the unchanged part of the strip. -/
theorem AdmissiblePair.paired_collar_strip_energy (P : AdmissiblePair) (j : ℕ)
    {C : ℝ} (hC : 0≤C) (hC' : ∀ t : ℝ, |deriv yPatch.f t|≤C)
    {J : Set ℝ} (hJ : MeasurableSet J) (hJsq : J ⊆ Ioo 0 1)
    {a b c d : ℝ} (hab : a≤b) (hbc : b≤c) (hcd : c≤d)
    (hL : Icc a b ⊆ siteCollar j false) (hR : Icc c d ⊆ siteCollar j true)
    (hIn : Ioo a b ∪ Ioo c d ⊆ J)
    (hOff : ∀ x ∈ J \ (Ioo a b ∪ Ioo c d), ∀ side, 2*radius j≤|x-siteSeam j side|)
    (hI : ∀ y ∈ Ioo (0:ℝ) 1, ∀ t ∈ Icc a b ∪ Icc c d, point t y ∈ unitSquare \ P.cracks.cut)
    {g : Plane → ℝ} (hgM : Measurable g)
    (hg : ∀ y ∈ Ioo (0:ℝ) 1, ∀ t ∈ Icc a b ∪ Icc c d, g (point t y)=baseDatum t)
    (hB : ∀ y ∈ Ioo (0:ℝ) 1, ∀ t ∈ Ioo a b ∪ Ioo c d, |P.fit (point t y)|≤5)
    (hFlux : ∀ y ∈ Ioo (0:ℝ) 1,
      (P.collarDelta j y b-P.collarDelta j y a)+(P.collarDelta j y d-P.collarDelta j y c)=0)
    (ν : ℝ) :
    (P.siteCutoff j).stripEnergy J (siteMu j) ν g ≤
      P.stripEnergy J (siteMu j) ν g + ENNReal.ofReal (siteCutoffError C j) := by
  let μ := siteMu j
  let Q := P.siteCutoff j
  let S := Ioo a b ∪ Ioo c d
  let F := P.maskedBulk μ g
  let G := Q.maskedBulk μ g
  let η := ENNReal.ofReal (siteCutoffError C j)
  have hS : MeasurableSet S := measurableSet_Ioo.union measurableSet_Ioo
  have hDecomp : S ∪ (J \ S)=J := union_diff_cancel hIn
  have hDisj : Disjoint S (J \ S) := disjoint_sdiff_right
  have hLy (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) :
      (∫⁻ x in J, G (point x y)) ≤ (∫⁻ x in J, F (point x y))+η := by
    have hp := P.paired_collar_slice_energy j hC hC' hab hbc hcd hL hR (hI y hy) hgM
      (hg y hy) (hB y hy) (hFlux y hy)
    have hEq : (∫⁻ x in J \ S, G (point x y)) = ∫⁻ x in J \ S, F (point x y) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (hJ.diff hS)] with x hx
      exact P.siteCutoff_maskedBulk_off j μ g x y (hOff x hx)
    rw [← hDecomp,lintegral_union (hJ.diff hS) hDisj,lintegral_union (hJ.diff hS) hDisj,hEq]
    rw [add_right_comm]
    exact add_le_add hp le_rfl
  have hBulk : (∫⁻ z in stripRegion J, G z) ≤ (∫⁻ z in stripRegion J, F z)+η := by
    change (∫⁻ z in planeRect J (Ioo (0:ℝ) 1), G z) ≤
      (∫⁻ z in planeRect J (Ioo (0:ℝ) 1), F z)+η
    rw [rectangle_lintegral_reverse hJ measurableSet_Ioo G (Q.maskedBulk_measurable μ hgM),
      rectangle_lintegral_reverse hJ measurableSet_Ioo F (P.maskedBulk_measurable μ hgM)]
    calc
      _ ≤ ∫⁻ y in Ioo (0:ℝ) 1, (∫⁻ x in J, F (point x y))+η := by
        apply lintegral_mono_ae
        exact (ae_restrict_mem measurableSet_Ioo).mono hLy
      _ = _ := by rw [lintegral_add_right _ measurable_const,setLIntegral_const]; simp [Real.volume_Ioo]
  change Q.stripEnergy J μ ν g ≤ P.stripEnergy J μ ν g+η
  rw [Q.stripEnergy_eq_maskedBulk hJsq μ ν hgM,P.stripEnergy_eq_maskedBulk hJsq μ ν hgM]
  change (∫⁻ z in stripRegion J, G z) + ENNReal.ofReal ν * μH[1] (stripRegion J ∩ P.cracks.cut) ≤ _
  rw [add_right_comm]
  exact add_le_add hBulk le_rfl

#print axioms AdmissiblePair.paired_collar_slice_energy
#print axioms AdmissiblePair.paired_collar_strip_energy

end
end MumfordShah
