import Witness.LanfordDeepCenterChecks

namespace FeigenbaumTangency
noncomputable section
namespace LanfordGrid

def deepWeightedCenter : WienerCoeffs := lanfordWeight (coeffs deepRow unit)

private theorem weight_norm_eq' (v : WienerCoeffs) :
    ‖lanfordWeight v‖=‖v‖+9*|v 0| := by
  rw [wiener_norm_tail_eq (lanfordWeight v),wiener_norm_tail_eq v,lanfordWeight_zero]
  simp_rw [lanfordWeight_tail]
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤10)]
  ring

theorem deepCenter_margin : ‖deepWeightedCenter-lanfordWeightedCenter‖≤(6:ℝ)/100000 := by
  let d := subRaw deepRow oldRow
  have hd : (mass d+9*|d.getD 0 0|)*100000≤6*unit := by decide +kernel
  have hr : ((mass d:ℝ)+9*|((d.getD 0 0:ℤ):ℝ)|)*100000≤6*(unit:ℝ) := by exact_mod_cast hd
  have he : lanfordWeight (coeffs oldRow unit)=lanfordWeightedCenter := by
    rw [oldRow_rep,lanfordWeight_unweight]
  rw [deepWeightedCenter,←he,←lanfordWeight_sub_for_modulus,←coeffs_subRaw,weight_norm_eq',
    norm_coeffs _ unit_pos,coeffs_apply,abs_div,abs_of_pos unitR_pos,←mul_div_assoc,←add_div]
  change ((mass d:ℝ)+9*|((d.getD 0 0:ℤ):ℝ)|)/(unit:ℝ)≤_
  apply (div_le_iff₀ unitR_pos).2
  linarith only [hr]

theorem deepCenter_mem : deepWeightedCenter∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) :=
  Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact deepCenter_margin.trans (by norm_num))

theorem deepCenter_unweighted_residual :
    ‖lanfordWienerReturn (coeffs deepRow unit)-coeffs deepRow unit‖≤(4:ℝ)/10^38 := by
  have h := Point.residual_sound deepCap deepRow DeepCenter.scale_pos DeepCenter.guards.1 DeepCenter.guards.2
  have hh : ((Point.residual deepCap deepRow):ℝ)*10^38≤4*(unit:ℝ) := by
    exact_mod_cast DeepCenter.residual_arithmetic
  exact h.trans ((div_le_iff₀ unitR_pos).2 (by linarith only [hh]))

theorem deepCenter_return_residual :
    ‖lanfordWeightedReturn deepWeightedCenter-deepWeightedCenter‖≤(4:ℝ)/10^37 := by
  rw [deepWeightedCenter,lanfordWeightedReturn,lanford_unweight_weight,←lanfordWeight_sub_for_modulus]
  exact ((lanfordWeight_norm_for_modulus _).trans
    (mul_le_mul_of_nonneg_left deepCenter_unweighted_residual (by norm_num))).trans_eq (by norm_num)

theorem deepCenter_newton_residual :
    ‖lanfordWeightedNewton deepWeightedCenter-deepWeightedCenter‖≤(4:ℝ)/10^37 := by
  let H := coeffs deepRow unit
  let z := lanfordWienerPreconditioner (lanfordWienerReturn H-H)
  change ‖lanfordWeightedNewton (lanfordWeight H)-lanfordWeight H‖≤_
  rw [lanfordWeightedNewton,lanford_unweight_weight,←lanfordWeight_sub_for_modulus,lanfordWienerNewton]
  change ‖lanfordWeight (H-z-H)‖≤_
  rw [show H-z-H= -z by abel]
  refine (lanfordWeight_norm_for_modulus _).trans ?_
  rw [norm_neg]
  exact (mul_le_mul_of_nonneg_left ((lanfordPreconditioner_norm_le _).trans deepCenter_unweighted_residual)
    (by norm_num)).trans_eq (by norm_num)

/-- The new enclosure is for the same exact fixed point in the existing
certified coefficient ball. -/
theorem deepCenter_fixed_point_enclosure {p : WienerCoeffs}
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hN : lanfordWeightedNewton p=p) : ‖p-deepWeightedCenter‖≤(4:ℝ)/10^36 :=
  ((lanford_fixed_point_distance_of_newton_residual hp deepCenter_mem hN).trans
    (mul_le_mul_of_nonneg_left deepCenter_newton_residual (by norm_num))).trans_eq (by norm_num)

theorem deepCenter_tangent_residual :
    ‖lanfordReturnDerivative deepWeightedCenter trialVector-trialLambda • trialVector‖≤(3:ℝ)/10^19 := by
  obtain ⟨p,hp,_⟩ := existsUnique_lanford_weighted_fixed
  have hb : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := Metric.mem_closedBall.mpr hp.1
  have hq : ‖deepWeightedCenter-p‖≤(4:ℝ)/10^36 := by
    rw [norm_sub_rev]
    exact deepCenter_fixed_point_enclosure hb hp.2
  have hd := (lanfordReturnDerivative_variation_le deepCenter_mem hb).trans
    (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ)≤150000))
  have hv := ((lanfordReturnDerivative deepWeightedCenter-lanfordReturnDerivative p).le_opNorm
    trialVector).trans (mul_le_mul hd trialVector_norm (norm_nonneg _) (by positivity))
  rw [ContinuousLinearMap.sub_apply] at hv
  have ht := norm_sub_le_norm_sub_add_norm_sub (lanfordReturnDerivative deepWeightedCenter trialVector)
    (lanfordReturnDerivative p trialVector) (trialLambda • trialVector)
  linarith only [ht,hv,exact_fixed_point_eigen_residual hb hp.2]

#print axioms deepCenter_margin
#print axioms deepCenter_return_residual
#print axioms deepCenter_newton_residual
#print axioms deepCenter_fixed_point_enclosure
#print axioms deepCenter_tangent_residual

end LanfordGrid
end
end FeigenbaumTangency
