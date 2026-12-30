import NT.DiscreteGeometry.MixedPackings.SuspensionAmbient

open Set Filter Function MeasureTheory MeasureTheory.Measure ProbabilityTheory Real
open scoped ENNReal Pointwise

namespace TSStack
noncomputable section

theorem roofCell_mass_nonzero : ambientLaw roofCell ≠ 0 := by
  have hL : (univ : Set Marks) ×ˢ (Ico (0:ℝ) 1 ×ˢ horizontalCell) ⊆ roofCell := by
    intro x hx
    exact ⟨⟨hx.2.1.1,hx.2.1.2.trans_le (bitGap_height_bounds _).1⟩,hx.2.2⟩
  have hl : ambientLaw ((univ : Set Marks) ×ˢ (Ico (0:ℝ) 1 ×ˢ horizontalCell)) = 2 := by
    change ((fairLaw ℤ).prod ((volume : Measure ℝ).prod (volume : Measure R3)))
      (univ ×ˢ (Ico (0:ℝ) 1 ×ˢ horizontalCell))=2
    rw [prod_prod,measure_univ,one_mul,prod_prod,Real.volume_Ico,sub_zero,
      ENNReal.ofReal_one,one_mul,horizontalCell_volume]
  have hh := measure_mono (μ := ambientLaw) hL
  rw [hl] at hh
  exact (lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞)<2) hh).ne'

theorem roofCell_mass_finite : ambientLaw roofCell ≠ ∞ := by
  have hU : roofCell⊆(univ : Set Marks) ×ˢ (Ico (0:ℝ) Stacking.maxHeight ×ˢ horizontalCell) := by
    intro x hx
    exact ⟨mem_univ _,⟨hx.1.1,hx.1.2.trans_le (bitGap_height_bounds _).2⟩,hx.2⟩
  have hh := measure_mono (μ := ambientLaw) hU
  apply ne_top_of_le_ne_top _ hh
  change ((fairLaw ℤ).prod ((volume : Measure ℝ).prod (volume : Measure R3)))
    (univ ×ˢ (Ico (0:ℝ) Stacking.maxHeight ×ˢ horizontalCell))≠∞
  rw [prod_prod,measure_univ,one_mul,prod_prod,Real.volume_Ico,sub_zero,horizontalCell_volume]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)

/-- The measure of the ambient marked process normalized on its
unique observation cell. -/
def suspensionLaw : Measure SuspensionAmbient := ProbabilityTheory.cond ambientLaw roofCell

instance : IsProbabilityMeasure suspensionLaw :=
  cond_isProbabilityMeasure_of_finite roofCell_mass_nonzero roofCell_mass_finite

/-- Translate the physical centers by vertical distance t and
horizontal vector a, without changing the ambient mark coordinates. -/
def physicalMove (t : ℝ) (a : R3) : SuspensionAmbient ≃ᵐ SuspensionAmbient :=
  (MeasurableEquiv.refl Marks).prodCongr (MeasurableEquiv.addRight (-t,a))

theorem physicalMove_preserving (t : ℝ) (a : R3) :
    MeasurePreserving (physicalMove t a) ambientLaw ambientLaw := by
  have h : MeasurePreserving (MeasurableEquiv.addRight (-t,a)) (volume : Measure (ℝ×R3)) volume := by
    change MeasurePreserving (Prod.map (fun s : ℝ => s+ -t) (fun u : R3 => u+a))
      ((volume : Measure ℝ).prod (volume : Measure R3))
      ((volume : Measure ℝ).prod (volume : Measure R3))
    exact (measurePreserving_add_right volume (-t)).prod (measurePreserving_add_right volume a)
  exact (MeasurePreserving.id (fairLaw ℤ)).prod h

theorem physicalMove_commutes (t : ℝ) (a : R3) (g : SuspensionSymmetry) (x : SuspensionAmbient) :
    physicalMove t a (g+ᵥx) = g+ᵥphysicalMove t a x := by
  refine Prod.ext ?_ ?_
  · rfl
  apply Prod.ext
  · change x.2.1-(clockStack x.1).vertical g.1+ -t =
      x.2.1+ -t-(clockStack x.1).vertical g.1
    ring
  · change x.2.2+(clockStack x.1).horizontal g.1+g.2.1+a =
      x.2.2+a+(clockStack x.1).horizontal g.1+g.2.1
    abel

/-- Stationarity of observations of the suspended stack whose value
does not depend on the choice of lattice and renewal representative.
This is a four-dimensional translation identity for the normalized
fundamental-domain law. -/
theorem suspension_translate_invariant (t : ℝ) (a : R3) (f : SuspensionAmbient→ℝ≥0∞)
    (hf : ∀ (g : SuspensionSymmetry) (x : SuspensionAmbient), f (g+ᵥx)=f x) :
    (∫⁻ x, f (physicalMove t a x) ∂suspensionLaw) = ∫⁻ x, f x ∂suspensionLaw := by
  let e := physicalMove t a
  have hp := physicalMove_preserving t a
  have hPinv : MeasurePreserving e.symm ambientLaw ambientLaw :=
    MeasurePreserving.symm e hp
  letI : Countable SuspensionSymmetry :=
    (Equiv.prodCongr (Equiv.refl ℤ) fccIndex.symm).injective.countable
  have hF : IsAddFundamentalDomain SuspensionSymmetry (e '' roofCell) ambientLaw :=
    roofCell_fundamental.image_of_equiv e.toEquiv hPinv.quasiMeasurePreserving
      (Equiv.refl _) (fun g x => physicalMove_commutes t a g x)
  unfold suspensionLaw ProbabilityTheory.cond
  simp only [lintegral_smul_measure]
  congr 1
  calc
    _ = ∫⁻ x in e '' roofCell, f x ∂ambientLaw :=
      hp.setLIntegral_comp_emb e.measurableEmbedding _ _
    _ = _ := hF.setLIntegral_eq roofCell_fundamental _ hf

#print axioms roofCell_mass_nonzero
#print axioms suspension_translate_invariant

end
end TSStack
