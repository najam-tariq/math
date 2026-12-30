import Witness.LanfordCenterBound
import Witness.LanfordWienerOperatorDiff

namespace FeigenbaumTangency

open Set Filter Function
open scoped NNReal
noncomputable section

/-- A uniform norm bound for the explicitly differentiated
directions yields the actual Lipschitz bound on the convex
repaired coefficient ball. -/
theorem lanfordWeightedNewton_lipschitz_of_tangent
    {K : ℝ≥0}
    (h : ∀ p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000), ∀ v : WienerCoeffs,
      ‖lanfordWeightedNewtonTangent p v‖≤(K:ℝ)*‖v‖) :
    LipschitzOnWith K lanfordWeightedNewton (Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000)) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro p hp q hq
  let v := q-p
  let γ := fun t : ℝ => p+t • v
  let g := fun t => lanfordWeightedNewton (γ t)
  have hB (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : γ t∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) :=
    (convex_closedBall lanfordWeightedCenter ((6:ℝ)/10000)).add_smul_sub_mem hp hq ht
  have hd (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      HasDerivWithinAt g (lanfordWeightedNewtonTangent (γ t) v) (Icc (0:ℝ) 1) t := by
    have hγ : HasDerivAt γ v t := by
      simpa only [γ,id_eq,one_smul] using ((hasDerivAt_id t).smul_const v).const_add p
    have hD := lanfordUnweight_domain_of_weighted_dist (Metric.mem_closedBall.mp (hB t ht))
    exact (lanfordWeightedNewton_hasDerivAt hγ hD).hasDerivWithinAt
  have hn (t : ℝ) (ht : t∈Ico (0:ℝ) 1) :
      ‖lanfordWeightedNewtonTangent (γ t) v‖≤(K:ℝ)*‖v‖ :=
    h _ (hB t (Ico_subset_Icc_self ht)) v
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01' hd hn
  have h0 : γ 0=p := by simp [γ]
  have h1 : γ 1=q := by simp [γ,v]
  have he : dist (lanfordWeightedNewton q) (lanfordWeightedNewton p) ≤ (K:ℝ)*dist q p := by
    rw [dist_eq_norm,dist_eq_norm]
    change ‖lanfordWeightedNewton q-lanfordWeightedNewton p‖ ≤ (K:ℝ)*‖v‖
    simpa only [g,h1,h0] using hh
  simpa only [dist_comm] using he

/-- All reduction steps are checked: an estimate on the
norm of the explicit tangent suffices for the actual
Feigenbaum solution and real dynamics. -/
theorem exists_lanford_real_dynamics_of_tangent_bound
    (h : ∀ p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000), ∀ v : WienerCoeffs,
      ‖lanfordWeightedNewtonTangent p v‖≤((9:ℝ)/10)*‖v‖) :
    ∃ p : WienerCoeffs, dist p lanfordWeightedCenter ≤ (6:ℝ)/10000 ∧
      lanfordWeightedNewton p=p ∧
      ∃ F a ψ W U q, LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q ∧
        (∀ x∈Icc (-a) 1, F (F (-a*x))= -a*F x) ∧
        Nonempty (FeigenbaumCantorOrbitData F a (realFeigenbaumCantor F a)) := by
  apply exists_lanford_real_dynamics_of_weighted_lipschitz
  apply lanfordWeightedNewton_lipschitz_of_tangent
  simpa only [NNReal.coe_div,NNReal.coe_ofNat] using h

#print axioms lanfordWeightedNewton_lipschitz_of_tangent
#print axioms exists_lanford_real_dynamics_of_tangent_bound

end
end FeigenbaumTangency
