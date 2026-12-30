import NT.DiscreteGeometry.MixedPackings.FiniteAffineTrapping
import NT.DiscreteGeometry.MixedPackings.BallCount

open Set Filter Matrix
open scoped Matrix Matrix.Norms.Elementwise Topology
namespace TSStack
noncomputable section

namespace Stacking

/-- The site-index limit is exactly uniform decay outside larger
physical Euclidean balls, since every bounded window has finitely many sites. -/
theorem displacement_spatial_decay_iff (S : Stacking) (u : LayerIndex→Point) :
    Tendsto u cofinite (𝓝 0) ↔
      ∀ ε>0, ∃ R : ℝ, ∀ q : LayerIndex,
        toEuclidean (S.basisCenter q) ∉ Metric.ball 0 R → ‖u q‖<ε := by
  rw [Metric.tendsto_nhds]
  simp only [dist_zero_right, eventually_cofinite]
  constructor
  · intro h ε hε
    have hb := ((h ε hε).image (fun q => toEuclidean (S.basisCenter q))).isBounded
    obtain ⟨R,hR⟩ := hb.subset_ball 0
    refine ⟨R,fun q hq => ?_⟩
    by_contra hu
    exact hq (hR ⟨q,hu,rfl⟩)
  · intro h ε hε
    obtain ⟨R,hR⟩ := h ε hε
    have hn := S.ballCountRaw_ne_top R 0
    rw [S.ballCountRaw_eq_encard] at hn
    have hb : (S.ballSites R 0).Finite := Set.encard_ne_top_iff.mp (fun he =>
      hn (by rw [he]; rfl))
    refine (hb.preimage basisIndexEquiv.injective.injOn).subset (fun q hq => ?_)
    change toEuclidean ((S.translated 0).center (basisIndexEquiv q))∈Metric.ball 0 R
    have he : S.translated 0=S := by simp [translated]
    rw [he,center_basisIndexEquiv]
    by_contra hp
    exact hq (hR q hp)

theorem affine_isometry_of_spatial_decay (S : Stacking) {k : ℤ} (hk : S.mark k=Gap.ortho) :
    ∃ η>0, ∀ (F : Mat4) (u : LayerIndex→Point),
      ‖F-1‖<η → |F.det|≤1 →
      (∀ ε>0, ∃ R : ℝ, ∀ q : LayerIndex,
        toEuclidean (S.basisCenter q) ∉ Metric.ball 0 R → ‖u q‖<ε) →
      S.affinePackingFeasible F u → Fᵀ*F=1 := by
  obtain ⟨η,hη,hiso⟩ := S.affine_isometry_of_vanishing hk
  exact ⟨η,hη,fun F u hF hd hu => hiso F u hF hd ((S.displacement_spatial_decay_iff u).mpr hu)⟩

end Stacking

#print axioms Stacking.affine_isometry_of_spatial_decay

end
end TSStack
