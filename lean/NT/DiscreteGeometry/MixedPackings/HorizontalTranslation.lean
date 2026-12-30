import NT.DiscreteGeometry.MixedPackings.HorizontalCount

open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal Pointwise

namespace TSStack
noncomputable section

/-- Uniform sampling of a fundamental cell is invariant for every
observable that is periodic under FCC translations, with no restriction
on the amount of the translation. This states the horizontal Haar
property without requiring a choice of quotient representative. -/
theorem horizontalLaw_periodic_translate (f : R3 → ℝ≥0∞)
    (hf : ∀ g : fccSpan, ∀ x, f (g.1+x)=f x) (a : R3) :
    (∫⁻ u, f (u+a) ∂horizontalLaw) = ∫⁻ u, f u ∂horizontalLaw := by
  let L := fccSpan.toAddSubgroup
  let eL : LatticeSite ≃ L := fccIndex
  letI : Countable L := eL.symm.injective.countable
  letI : MeasurableConstVAdd L R3 := ⟨fun z =>
    (show Measurable (fun u : R3 => z.1+u) from measurable_const.add measurable_id)⟩
  have hs : IsAddFundamentalDomain L horizontalCell (volume : Measure R3) :=
    ZSpan.isAddFundamentalDomain' fccBasis volume
  let e := MeasurableEquiv.addRight a
  have hpres : MeasurePreserving e (volume : Measure R3) volume :=
    measurePreserving_add_right volume a
  have hinv : MeasurePreserving e.symm (volume : Measure R3) volume :=
    MeasurePreserving.symm e hpres
  have ht : IsAddFundamentalDomain L (e '' horizontalCell) (volume : Measure R3) :=
    hs.image_of_equiv e.toEquiv hinv.quasiMeasurePreserving (Equiv.refl L) (fun z x => by
      change z.1+x+a=z.1+(x+a)
      abel)
  unfold horizontalLaw
  simp only [lintegral_smul_measure]
  congr 1
  calc
    _ = ∫⁻ u in e '' horizontalCell, f u ∂(volume : Measure R3) :=
      hpres.setLIntegral_comp_emb e.measurableEmbedding _ _
    _ = _ := ht.setLIntegral_eq hs _ hf

#print axioms horizontalLaw_periodic_translate

end
end TSStack
