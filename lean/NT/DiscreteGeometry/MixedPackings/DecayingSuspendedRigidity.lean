import NT.DiscreteGeometry.MixedPackings.SpatialAffineRigidity
import NT.DiscreteGeometry.MixedPackings.MarkErgodicity

open Set Filter Matrix MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped Matrix Matrix.Norms.Elementwise Topology ENNReal
namespace TSStack
noncomputable section

/-- The no-O word event is shift invariant and has probability at most 1/2. -/
theorem no_ortho_marks_measure_zero :
    fairLaw ℤ {ω : Marks | ∀ k : ℤ, ω k=true}=0 := by
  let E : Set Marks := {ω | ∀ k : ℤ, ω k=true}
  let A : ℤ → Set Marks := fun k => (fun ω : Marks => ω k) ⁻¹' {true}
  have hE : MeasurableSet E := by
    have he : E=⋂ k : ℤ,A k := by ext ω; simp [E,A]
    rw [he]
    exact MeasurableSet.iInter (fun k => (measurable_pi_apply k) (measurableSet_singleton true))
  have hinv (k : ℤ) : markShift k ⁻¹' E=E := by
    ext ω
    change (∀ j, ω (k+j)=true) ↔ ∀ j, ω j=true
    exact ⟨fun h j => by simpa only [add_comm k,sub_add_cancel] using h (j-k),fun h j => h _⟩
  have hA : fairLaw ℤ (A 0)=1/2 := by
    have hp := measurePreserving_eval_infinitePi (fun _ : ℤ => fairBit.toMeasure) 0
    have hm := hp.measure_preimage (measurableSet_singleton true).nullMeasurableSet
    exact hm.trans (fairBit_singleton true)
  have hle : fairLaw ℤ E ≤ 1/2 :=
    (measure_mono (show E⊆A 0 from fun _ h => h 0)).trans_eq hA
  rcases invariant_mark_zero_one hE hinv with hn | ho
  · exact hn
  · rw [ho] at hle
    norm_num at hle

theorem suspension_ae_ortho : ∀ᵐ x ∂suspensionLaw, ∃ k : ℤ, (ambientStack x).mark k=Gap.ortho := by
  let E : Set Marks := {ω | ∀ k : ℤ, ω k=true}
  have hb : {x : SuspensionAmbient | ¬∃ k : ℤ, (ambientStack x).mark k=Gap.ortho}=
      E ×ˢ (univ : Set (ℝ×R3)) := by
    ext x
    simp only [mem_setOf_eq,mem_prod,mem_univ,and_true,E,not_exists]
    exact forall_congr' (fun k => by
      change ¬bitGap (x.1 k)=Gap.ortho ↔ x.1 k=true
      cases x.1 k <;> simp [bitGap])
  have hn : ambientLaw (E ×ˢ (univ : Set (ℝ×R3)))=0 := by
    rw [ambientLaw,prod_prod,no_ortho_marks_measure_zero,zero_mul]
  rw [ae_iff,hb,suspensionLaw,cond_apply roofCell_measurable]
  have hi : ambientLaw (roofCell ∩ (E ×ˢ (univ : Set (ℝ×R3))))=0 :=
    measure_mono_null inter_subset_right hn
  rw [hi,mul_zero]

/-- The affine part of every sufficiently small feasible deformation
with spatially decaying internal relaxation and nonincreasing volume is
orthogonal, almost surely under the same suspended law as the count result. -/
theorem suspension_ae_affine_isometry_of_spatial_decay :
    ∃ η>0, ∀ᵐ x ∂suspensionLaw, ∀ (F : Mat4) (u : LayerIndex→Point),
      ‖F-1‖<η → |F.det|≤1 →
      (∀ ε>0, ∃ R : ℝ, ∀ q : LayerIndex,
        toEuclidean ((ambientStack x).basisCenter q) ∉ Metric.ball 0 R → ‖u q‖<ε) →
      (ambientStack x).affinePackingFeasible F u → Fᵀ*F=1 := by
  obtain ⟨η,hη,hiso⟩ := gramChange_local_isolation
  refine ⟨η,hη,?_⟩
  filter_upwards [suspension_ae_ortho] with x hx
  obtain ⟨k,hk⟩ := hx
  intro F u hF hd hu hf
  exact hiso F hF hd ((ambientStack x).gramChange_rootCone_of_vanishing F u
    (((ambientStack x).displacement_spatial_decay_iff u).mpr hu) hf hk)

#print axioms suspension_ae_affine_isometry_of_spatial_decay

end
end TSStack
