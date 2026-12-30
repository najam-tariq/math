import NT.DiscreteGeometry.MixedPackings.FiniteTrapping
import NT.DiscreteGeometry.MixedPackings.HalfSpaceRelaxation
import Mathlib.Topology.Order.IntermediateValue

open Set Filter Real Matrix
open scoped Topology

namespace TSStack
noncomputable section
namespace Stacking

/-- Local isolation of the actual feasible set rules out a continuous
nonoverlap motion with a prescribed finite moving set, for the entire
motion interval. No bound on the eventual displacement is assumed. -/
theorem finite_support_motion_constant (S : Stacking) (U : Finset Index) {T : ℝ}
    (γ : ℝ → Displacements U) (hγ : ContinuousOn γ (Icc 0 T))
    (h0 : γ 0 = 0) (hF : ∀ t ∈ Icc 0 T, S.FeasibleDisplacement (γ t)) :
    ∀ t ∈ Icc 0 T, γ t = 0 := by
  obtain ⟨δ,hδ,his⟩ := S.finite_set_isolated U
  intro t ht
  by_contra hn
  have htpos : 0 < ‖γ t‖ := norm_pos_iff.mpr hn
  let a := min δ ‖γ t‖ / 2
  have ha : 0 < a := half_pos (lt_min hδ htpos)
  have haδ : a < δ := by
    have h := min_le_left δ ‖γ t‖
    dsimp [a]
    linarith
  have hat : a ≤ ‖γ t‖ := by
    have h := min_le_right δ ‖γ t‖
    dsimp [a]
    linarith
  have hc : ContinuousOn (fun s => ‖γ s‖) (Icc 0 t) :=
    hγ.norm.mono (Icc_subset_Icc_right ht.2)
  have hm : a ∈ Icc ‖γ 0‖ ‖γ t‖ := ⟨by simpa only [h0,norm_zero] using ha.le,hat⟩
  obtain ⟨s,hs,hval⟩ := intermediate_value_Icc ht.1 hc hm
  have hF' := hF s (Icc_subset_Icc_right ht.2 hs)
  change ‖γ s‖ = a at hval
  have hzero := his (γ s) (by rwa [hval]) hF'
  rw [hzero,norm_zero] at hval
  exact ha.ne' hval.symm

/-- Continuous, saturated openings with determinant one, and a uniform
modulus for all labelled center displacements. -/
def BoundedGapMotion (S : Stacking) (k : ℤ) (ε : ℝ) : Prop :=
    ∃ (a : ℝ) (u : ℝ → LayerIndex → Point), 0<a ∧ a<ε ∧
      (∀ t, u t = openGapDisplacement k (a*t)) ∧ u 0=0 ∧
      (∀ s t p, ‖u s p-u t p‖ ≤ a*|s-t|) ∧
      (∀ t ∈ Icc (0:ℝ) 1,
        (∀ p, ‖u t p‖ < ε) ∧ S.affinePackingFeasible 1 (u t) ∧
        (∀ x : EuclideanSpace ℝ (Fin 4), ∃ p : LayerIndex,
          dist x (toEuclidean (S.affineCenter 1 (u t) p)) < sqrt 2)) ∧
      (∀ t ∈ Ioc (0:ℝ) 1,
        (∃ p q : LayerIndex, distSq (S.basisCenter p) (S.basisCenter q)=2 ∧
          2 < distSq (S.affineCenter 1 (u t) p) (S.affineCenter 1 (u t) q)) ∧
        ¬ Tendsto (u t) cofinite (𝓝 0))

/-- A positive-time opening changes a labelled contact and has
nondecaying internal displacement. -/
theorem arbitrarily_small_bounded_gap_motion (S : Stacking) (k : ℤ) {ε : ℝ} (hε : 0<ε) :
    S.BoundedGapMotion k ε := by
  let a := min (ε/2) ((sqrt 2-sqrt 21/4)/2)
  let u (t : ℝ) := openGapDisplacement k (a*t)
  have hcov := covering_radius_strict
  have ha : 0<a := lt_min (by linarith) (by linarith only [hcov])
  have h₁ := min_le_left (ε/2) ((sqrt 2-sqrt 21/4)/2)
  have h₂ := min_le_right (ε/2) ((sqrt 2-sqrt 21/4)/2)
  have hae : a<ε := by linarith only [h₁,hε]
  have hac : sqrt 21/4+a < sqrt 2 := by linarith only [h₂,hcov]
  refine ⟨a,u,ha,hae,fun _ => rfl,?_,?_,?_,?_⟩
  · funext p
    by_cases hp : k < p.2 <;> simp [u,openGapDisplacement,layerDisplacement,hp]
  · intro s t p
    by_cases hp : k < p.2
    · simp [u,openGapDisplacement,layerDisplacement,hp,Prod.norm_def,Real.norm_eq_abs,
        ← mul_sub,abs_of_pos ha,mul_nonneg ha.le (abs_nonneg _)]
    · simp [u,openGapDisplacement,layerDisplacement,hp,mul_nonneg ha.le (abs_nonneg _)]
  · intro t ht
    have hnonneg : 0 ≤ a*t := mul_nonneg ha.le ht.1
    have htA : a*t ≤ a := mul_le_of_le_one_right ha.le ht.2
    refine ⟨?_,S.openGap_feasible k hnonneg,
      S.openGap_still_saturated k hnonneg (by linarith only [hac,htA])⟩
    intro p
    by_cases hp : k < p.2
    · change ‖openGapDisplacement k (a*t) p‖ < ε
      simp only [openGapDisplacement,layerDisplacement,hp,if_pos,Prod.norm_def,
        norm_zero,Real.norm_eq_abs,max_lt_iff]
      exact ⟨hε,by rw [abs_of_nonneg hnonneg]; exact htA.trans_lt hae⟩
    · simp [u,openGapDisplacement,layerDisplacement,hp,hε]
  · intro t ht
    have hpos := mul_pos ha ht.1
    exact ⟨S.openGap_contact_expands k hpos,openGap_not_vanishing k hpos.ne'⟩

end Stacking

#print axioms Stacking.finite_support_motion_constant
#print axioms Stacking.arbitrarily_small_bounded_gap_motion

end
end TSStack
