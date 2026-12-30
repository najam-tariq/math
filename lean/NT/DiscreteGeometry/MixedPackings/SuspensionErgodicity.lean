import NT.DiscreteGeometry.MixedPackings.MarkErgodicity
import NT.DiscreteGeometry.MixedPackings.SuspendedResult

open Set Filter Function Real MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace TSStack
noncomputable section

/-- A measurable invariant observation on the marked suspension has
probability zero or one. Physical translations remove both position
coordinates; changing the reference layer then reduces invariance to
integer shifts of the iid marks. -/
theorem invariant_suspension_zero_one {A : Set SuspensionAmbient} (hA : MeasurableSet A)
    (hMove : ∀ (t : ℝ) (a : R3) (x : SuspensionAmbient),
      physicalMove t a x ∈ A ↔ x∈A)
    (hRebase : ∀ (g : SuspensionSymmetry) (x : SuspensionAmbient), g+ᵥx ∈ A ↔ x∈A) :
    suspensionLaw A=0 ∨ suspensionLaw A=1 := by
  let origin (ω : Marks) : SuspensionAmbient := (ω,(0,0))
  let B : Set Marks := origin ⁻¹' A
  have ho : Measurable origin := measurable_id.prodMk measurable_const
  have hB : MeasurableSet B := ho hA
  have hred (x : SuspensionAmbient) : x∈A ↔ x.1∈B := by
    have he : physicalMove x.2.1 (-x.2.2) x=origin x.1 := by
      change (x.1,(x.2.1+ -x.2.1,x.2.2+ -x.2.2))=_
      simp [origin]
    have hh := hMove x.2.1 (-x.2.2) x
    rw [he] at hh
    exact hh.symm
  have hInv (k : ℤ) : markShift k ⁻¹' B=B := by
    ext ω
    let g : SuspensionSymmetry := (k,0)
    have hh := hRebase g (origin ω)
    rw [hred] at hh
    exact hh
  have hProd : A=B ×ˢ (univ : Set (ℝ×R3)) := by
    ext x
    simp [hred x]
  have hAC : suspensionLaw ≪ ambientLaw := by
    unfold suspensionLaw ProbabilityTheory.cond
    exact (Measure.restrict_le_self.absolutelyContinuous).smul_left _
  rcases invariant_mark_zero_one hB hInv with h₀|h₁
  · left
    apply hAC
    rw [hProd,ambientLaw,prod_prod,h₀,zero_mul]
  · right
    have hb : fairLaw ℤ Bᶜ=0 := by
      rw [measure_compl hB (measure_ne_top _ _),measure_univ,h₁,tsub_self]
    have he : Aᶜ=Bᶜ ×ˢ (univ : Set (ℝ×R3)) := by
      rw [hProd]
      ext x
      simp
    have hh : suspensionLaw Aᶜ=0 := hAC (by rw [he,ambientLaw,prod_prod,hb,zero_mul])
    have hp := measure_add_measure_compl (μ := suspensionLaw) hA
    rw [hh,add_zero,measure_univ] at hp
    exact hp

/-- Ergodicity of the geometric packing law: every measurable event of
the set of centers invariant under all physical translations is null or
conull under the same law used for stationary ball-count variance. -/
theorem suspended_packing_ergodic (D : Set (Set (EuclideanSpace ℝ (Fin 4))))
    (hD : MeasurableSet ((fun x : SuspensionAmbient => (ambientStack x).euclideanCenters) ⁻¹' D))
    (hInv : ∀ (t : ℝ) (a : R3) (s : Set (EuclideanSpace ℝ (Fin 4))),
      (fun z => z+toEuclidean (a,t)) '' s ∈ D ↔ s∈D) :
    suspensionLaw ((fun x : SuspensionAmbient => (ambientStack x).euclideanCenters) ⁻¹' D)=0 ∨
    suspensionLaw ((fun x : SuspensionAmbient => (ambientStack x).euclideanCenters) ⁻¹' D)=1 := by
  apply invariant_suspension_zero_one hD
  · intro t a x
    change (ambientStack (physicalMove t a x)).euclideanCenters ∈ D ↔ _
    rw [physicalMove_translates_centers]
    exact hInv t a _
  · intro g x
    change (ambientStack (g+ᵥx)).euclideanCenters∈D ↔ (ambientStack x).euclideanCenters∈D
    rw [suspensionRebase_same_centers]

#print axioms suspended_packing_ergodic

end
end TSStack
