import NT.Analysis.CrackSupport.CrackCoarea
import Mathlib.Topology.DiscreteSubset

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff Function

namespace MumfordShah
noncomputable section

private theorem finite_regular_interval_fiber {f : ℝ → ℝ} {a b y : ℝ}
    (hc : ContinuousOn f (Icc a b)) (hd : ContDiffOn ℝ 1 f (Ioo a b))
    (ha : y ≠ f a) (hb : y ≠ f b)
    (hn : ∀ x ∈ Ioo a b, f x = y → deriv f x ≠ 0) :
    (Icc a b ∩ f ⁻¹' {y}).Finite := by
  let D := Icc a b
  let T := D ∩ f ⁻¹' {y}
  let g : D → ℝ := fun x => f x
  have hg : Continuous g := continuousOn_iff_continuous_restrict.mp hc
  letI : CompactSpace D := isCompact_iff_compactSpace.mp isCompact_Icc
  have hTI : Subtype.val '' (g ⁻¹' {y}) = T := by
    ext x
    constructor
    · rintro ⟨⟨x,hx⟩,hy,rfl⟩
      exact ⟨hx,hy⟩
    · rintro ⟨hx,hy⟩
      exact ⟨⟨x,hx⟩,hy,rfl⟩
  have hK : IsCompact T := by
    rw [←hTI]
    exact ((isClosed_singleton.preimage hg).isCompact).image continuous_subtype_val
  have hT (x : ℝ) (hx : x ∈ T) : x ∈ Ioo a b ∧ f x = y := by
    have he : f x = y := mem_singleton_iff.mp hx.2
    refine ⟨⟨lt_of_le_of_ne hx.1.1 ?_,lt_of_le_of_ne hx.1.2 ?_⟩,he⟩
    · intro h; exact ha (by simpa only [h] using he.symm)
    · intro h; exact hb (by simpa only [h] using he.symm)
  have hDisc : IsDiscrete T := by
    apply isDiscrete_iff_forall_exists_isOpen.mpr
    intro x hx
    have hh := hT x hx
    obtain ⟨q,r,hqr,_,hi⟩ := regular_deriv_has_injective_interval hd hh.1 (hn x hh.1 hh.2)
    refine ⟨Ioo (q:ℝ) r,isOpen_Ioo,?_⟩
    ext z
    constructor
    · rintro ⟨hz,hzT⟩
      exact mem_singleton_iff.mpr (hi hz hqr ((hT z hzT).2.trans hh.2.symm))
    · rintro hz
      obtain rfl := mem_singleton_iff.mp hz
      exact ⟨hqr,hx⟩
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hK
  letI : DiscreteTopology T := isDiscrete_iff_discreteTopology.mp hDisc
  have H : (univ : Set T).Finite := isCompact_univ.finite_of_discrete
  have H' := H.image (fun x : T => (x : ℝ))
  have he : (fun x : T => (x : ℝ)) '' univ = T := by
    ext x
    constructor
    · rintro ⟨⟨x,hx⟩,_,rfl⟩
      exact hx
    · intro hx; exact ⟨⟨x,hx⟩,mem_univ _,rfl⟩
  rwa [he] at H'

/-- For a C¹ projection continuous up to the endpoints, almost every
level intersects the compact parameter interval in a finite set. -/
theorem ae_finite_scalar_fiber {f : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Icc a b)) (hd : ContDiffOn ℝ 1 f (Ioo a b)) :
    ∀ᵐ y ∂(volume : Measure ℝ), (Icc a b ∩ f ⁻¹' {y}).Finite := by
  let C := {x | x ∈ Ioo a b ∧ deriv f x = 0}
  have hnull : volume (f '' C) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun x => ContinuousLinearMap.toSpanSingleton ℝ (deriv f x))
    · intro x hx
      have hh : HasDerivAt f (deriv f x) x :=
        ((hd x hx.1).differentiableWithinAt (by decide)).differentiableAt (isOpen_Ioo.mem_nhds hx.1) |>.hasDerivAt
      exact hh.hasDerivWithinAt.hasFDerivWithinAt
    · intro x hx
      rw [ContinuousLinearMap.det_toSpanSingleton]
      exact hx.2
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull, (countable_singleton (f a)).ae_notMem (volume : Measure ℝ),
    (countable_singleton (f b)).ae_notMem (volume : Measure ℝ)] with y hy ha hb
  apply finite_regular_interval_fiber hc hd (fun he => ha (mem_singleton_iff.mpr he)) (fun he => hb (mem_singleton_iff.mpr he))
  intro x hx hxy h0
  exact hy ⟨x,⟨hx,h0⟩,hxy⟩

/-- Almost every physical line in either coordinate meets the complete
finite crack set in only finitely many points. -/
theorem CrackSystem.ae_finite_sections (S : CrackSystem) (i : Fin 2) :
    ∀ᵐ y ∂(volume : Measure ℝ), (S.cut ∩ (coordCLM i) ⁻¹' {y}).Finite := by
  have h (j : Fin S.count) : ∀ᵐ y ∂(volume : Measure ℝ),
      (Icc (0:ℝ) 1 ∩ (coordCLM i ∘ (S.arc j).map) ⁻¹' {y}).Finite :=
    ae_finite_scalar_fiber ((coordCLM i).continuous.comp_continuousOn (S.arc j).continuous)
      ((coordCLM i).contDiff.comp_contDiffOn (S.arc j).smoothInterior)
  have hh : ∀ᵐ y ∂(volume : Measure ℝ), ∀ j : Fin S.count,
      (Icc (0:ℝ) 1 ∩ (coordCLM i ∘ (S.arc j).map) ⁻¹' {y}).Finite := eventually_all.mpr h
  filter_upwards [hh] with y hy
  let T (j : Fin S.count) := (S.arc j).map '' (Icc (0:ℝ) 1 ∩ (coordCLM i ∘ (S.arc j).map) ⁻¹' {y})
  have hfin : ((↑S.isolated : Set Plane) ∪ ⋃ j, T j).Finite :=
    S.isolated.finite_toSet.union (finite_iUnion fun j => (hy j).image _)
  apply hfin.subset
  rintro z ⟨⟨_,hz⟩,he⟩
  rcases hz with hzi|hzj
  · exact Or.inl hzi
  · obtain ⟨j,t,ht,rfl⟩ := mem_iUnion.mp hzj
    exact Or.inr (mem_iUnion.mpr ⟨j,t,⟨ht,he⟩,rfl⟩)

#print axioms CrackSystem.ae_finite_sections

end
end MumfordShah
