import NT.DiscreteGeometry.MixedPackings.DecayingContactLimits

open Set Filter Matrix
open scoped Matrix Matrix.Norms.Elementwise Topology
namespace TSStack
noncomputable section

theorem gramChange_local_isolation :
    ∃ η>0, ∀ F : Mat4, ‖F-1‖<η → |F.det|≤1 → RootCone (gramChange F) → Fᵀ*F=1 := by
  obtain ⟨δ,hδ,hiso⟩ := symmetric_rootCone_local_det_isolation
  have hc : Continuous gramChange :=
    (continuous_id.matrix_transpose.mul continuous_id).sub continuous_const
  have h0 : gramChange 1=0 := by simp [gramChange]
  have hnear : ∀ᶠ F : Mat4 in 𝓝 1, ‖gramChange F‖<δ := by
    have ht := (hc.continuousAt (x:=1)).norm.tendsto
    rw [h0,norm_zero] at ht
    exact ht.eventually (gt_mem_nhds hδ)
  obtain ⟨η,hη,hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨η,hη,?_⟩
  intro F hF hDet hroot
  have hn := hball (show F∈Metric.ball (1:Mat4) η by
    simpa only [Metric.mem_ball,dist_eq_norm] using hF)
  have hd : (1+gramChange F).det≤1 := by
    rw [show (1:Mat4)+gramChange F=Fᵀ*F by unfold gramChange; abel,
      Matrix.det_mul, Matrix.det_transpose, ← pow_two, ← sq_abs]
    simpa using pow_le_pow_left₀ (abs_nonneg F.det) hDet 2
  exact sub_eq_zero.mp (hiso (gramChange F) (gramChange_symmetric F) hn hd hroot)

namespace Stacking

/-- For any stacking with at least one O gap, an affine change near the
identity with nonincreasing absolute determinant is orthogonal if it can
be made nonoverlapping by an internal relaxation tending to zero off
finite sets. This gives no conclusion for general nondecaying relaxation. -/
theorem affine_isometry_of_vanishing (S : Stacking) {k : ℤ} (hk : S.mark k=Gap.ortho) :
    ∃ η>0, ∀ (F : Mat4) (u : LayerIndex→Point),
      ‖F-1‖<η → |F.det|≤1 → Tendsto u cofinite (𝓝 0) →
      S.affinePackingFeasible F u → Fᵀ*F=1 := by
  obtain ⟨η,hη,hiso⟩ := gramChange_local_isolation
  exact ⟨η,hη,fun F u hF hd hu hf =>
    hiso F hF hd (S.gramChange_rootCone_of_vanishing F u hu hf hk)⟩

end Stacking

#print axioms gramChange_local_isolation
#print axioms Stacking.affine_isometry_of_vanishing

end
end TSStack
