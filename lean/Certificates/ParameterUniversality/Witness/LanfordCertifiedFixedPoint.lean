import Witness.LanfordVerifiedCenterColumns
import Witness.LanfordUniformTangentBound

namespace FeigenbaumTangency

open Set Filter Function LanfordPolyBox
open scoped Topology NNReal
noncomputable section

/-- Uniform contraction of the actual weighted Newton map
on the repaired ball. The first thirteen columns use the
kernel-checked center and variation bounds; the others
use the uniform analytic tail estimate. -/
theorem lanford_weighted_contraction_certified :
    LipschitzOnWith ((9:ℝ≥0)/10) lanfordWeightedNewton
      (Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000)) := by
  apply lanfordWeightedNewton_lipschitz_of_first_thirteen
  intro p hp j hj
  let v := wienerMonomial j 1
  have hv : ‖v‖≤1 := by simp [v,wienerMonomial_norm]
  have hd := lanfordWeightedNewton_tangent_variation_le hp hv
  have hc := first_13_center_columns j hj
  have h := norm_add_le
    (lanfordWeightedNewtonTangent p v-lanfordWeightedNewtonTangent lanfordWeightedCenter v)
    (lanfordWeightedNewtonTangent lanfordWeightedCenter v)
  rw [sub_add_cancel] at h
  linarith only [h,hd,hc]

/-- A unique fixed point exists in the checked repaired ball. -/
theorem existsUnique_lanford_weighted_fixed :
    ∃! p : WienerCoeffs, dist p lanfordWeightedCenter≤(6:ℝ)/10000 ∧
      lanfordWeightedNewton p=p := by
  obtain ⟨p,hp,hFix⟩ := lanford_fixed_point_of_repaired_displacement _ _
    lanford_weighted_contraction_certified lanford_weighted_center_displacement_le
  refine ⟨p,⟨hp,hFix⟩,fun q hq => ?_⟩
  have hL := (lipschitzOnWith_iff_dist_le_mul.mp lanford_weighted_contraction_certified)
    q (Metric.mem_closedBall.mpr hq.1) p (Metric.mem_closedBall.mpr hp)
  rw [hq.2,hFix] at hL
  have he : dist q p ≤ (0:ℝ) := by
    simp only [NNReal.coe_div,NNReal.coe_ofNat] at hL
    linarith only [hL]
  exact dist_le_zero.mp he

/-- Existence of an actual normalized real-analytic
Feigenbaum fixed point. The real branch, right repeller,
and Cantor dynamics are supplied for this very fixed point.
No hybrid or principal-center premise is used here. -/
theorem exists_lanford_real_fixed_point_certified :
    ∃ p : WienerCoeffs, dist p lanfordWeightedCenter≤(6:ℝ)/10000 ∧
      lanfordWeightedNewton p=p ∧
      ∃ F a ψ W U q, LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q ∧
        (∀ x∈Icc (-1:ℝ) 1, F (F (-a*x))= -a*F x) ∧
        Nonempty (FeigenbaumCantorOrbitData F a (realFeigenbaumCantor F a)) := by
  obtain ⟨p,hp,hFix,F,a,ψ,W,U,q,B,_,D⟩ :=
    exists_lanford_real_dynamics_of_weighted_lipschitz lanford_weighted_contraction_certified
  refine ⟨p,hp,hFix,F,a,ψ,W,U,q,B,?_,D⟩
  intro x hx
  let H := lanfordUnweight p
  have hDom := lanfordUnweight_domain_of_weighted_dist hp
  have hFixed := lanfordWeightedNewton_fixed_implies_return_fixed hFix
  have hScale : lanfordWienerScale H=a := by
    rw [lanfordWienerScale,show H=lanfordUnweight p from rfl,lanfordUnweight_zero,B.scale_formula]
  have hReal (y : ℝ) (hy : y∈Icc (-1:ℝ) 1) : F y=lanfordWienerRealMap H y :=
    (B.agrees_near_old y hy).eq_of_nhds.trans (lanfordUnweight_real_old (abs_le.mpr hy)).symm
  have hS : -a*x∈Icc (-1:ℝ) 1 := by
    apply abs_le.mp
    rw [abs_mul,abs_neg,abs_of_pos B.branch.scale_pos]
    exact (mul_le_of_le_one_right B.branch.scale_pos.le (abs_le.mpr hx)).trans B.branch.scale_lt_one.le
  have hF := B.chart.old_mapsTo hS
  have hF' : F (-a*x)∈Icc (-1:ℝ) 1 :=
    ⟨by linarith only [B.branch.scale_lt_one,hF.1],hF.2⟩
  have hh := lanfordWienerReturn_fixed_equation hDom hFixed (abs_le.mpr hx)
  dsimp only at hh
  rw [hScale] at hh
  rw [hReal _ hF',hReal _ hS,hReal _ hx]
  exact hh

#print axioms lanford_weighted_contraction_certified
#print axioms existsUnique_lanford_weighted_fixed
#print axioms exists_lanford_real_fixed_point_certified

end
end FeigenbaumTangency
