import Witness.LanfordExteriorCheck

namespace FeigenbaumTangency
open Set
noncomputable section
namespace LanfordGrid
open ExteriorExample

theorem testTube_radius :
    (testTube.error:ℝ)/(unit:ℝ)=(3:ℝ)/20000 := by
  have he : testTube.error*20000=3*unit := by decide
  have h : (testTube.error:ℝ)*20000=3*(unit:ℝ) := by exact_mod_cast he
  apply (div_eq_iff unitR_pos.ne').2
  linarith only [h]

theorem testTube_center_separation :
    (9:ℝ)/10≤‖testTube.center-lanfordWeightedCenter‖ := by
  have hInt : 100*(oldRow.getD 0 0-testTube.coeff.getD 0 0)≥9*unit := by decide +kernel
  have hh : (100:ℝ)*( ((oldRow.getD 0 0:ℤ):ℝ)-((testTube.coeff.getD 0 0:ℤ):ℝ) )≥9*(unit:ℝ) := by
    exact_mod_cast hInt
  have h : 100*((oldRow.getD 0 0:ℤ):ℝ)-100*((testTube.coeff.getD 0 0:ℤ):ℝ)≥9*(unit:ℝ) := by
    linarith only [hh]
  have hHead : (9:ℝ)/10≤(lanfordWeightedCenter-testTube.center) 0 := by
    have he : lanfordWeight (coeffs oldRow unit)=lanfordWeightedCenter := by
      rw [oldRow_rep,lanfordWeight_unweight]
    rw [←he,ForwardGridTube.center,lp.coeFn_sub,Pi.sub_apply,lanfordWeight_zero,
      lanfordWeight_zero,coeffs_apply,coeffs_apply,←mul_div_assoc,←mul_div_assoc,←sub_div]
    apply (le_div_iff₀ unitR_pos).2
    linarith only [h]
  have hab := wiener_abs_coeff_le (lanfordWeightedCenter-testTube.center) 0
  rw [norm_sub_rev] at hab
  exact hHead.trans ((le_abs_self _).trans hab)

theorem testTube_endpoint_positive {p : WienerCoeffs} (hp : testTube.Contains p) :
    (1:ℝ)/100≤lanfordRealCoeffMap (lanfordWeightedReturn p) 1 := by
  let v := lanfordWienerReturn (lanfordUnweight p)
  let a := testTube.value
  have hE : a.Encloses v := testTube.value_sound hp testTube_guards
  have h := (wiener_abs_coeff_le (v-a.rep) 0).trans hE
  change |v 0-a.rep 0|≤(a.radius:ℝ)/(unit:ℝ) at h
  have hArith : 100*((a.center.getD 0 0:ℤ):ℝ)+100*(a.radius:ℝ)≤99*(unit:ℝ) := by
    have hh : (100:ℝ)*(((a.center.getD 0 0:ℤ):ℝ)+(a.radius:ℝ))≤99*(unit:ℝ) := by
      exact_mod_cast testTube_endpoint_arithmetic
    linarith only [hh]
  have hc : a.rep 0+(a.radius:ℝ)/(unit:ℝ)≤(99:ℝ)/100 := by
    rw [Ball.rep,coeffs_apply,←add_div]
    apply (div_le_iff₀ unitR_pos).2
    linarith only [hArith]
  rw [lanfordRealCoeffMap_endpoint]
  change (1:ℝ)/100≤1-lanfordWeight v 0/10
  rw [lanfordWeight_zero]
  linarith only [(abs_le.mp h).2,hc]

/-- Every point of this exterior ball has a real return with positive endpoint
and operator norm bounded by five. This is a one-step result, independent
of whether a particular expanding trajectory enters the ball. -/
theorem lanford_exterior_step_twenty_three {p : WienerCoeffs}
    (hp : ‖p-testTube.center‖≤(3:ℝ)/20000) :
    p∉Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) ∧
    LanfordForwardDomain (lanfordUnweight p) ∧
    ‖fderiv ℝ lanfordWeightedReturn p‖≤5 ∧
    (1:ℝ)/100≤lanfordRealCoeffMap (lanfordWeightedReturn p) 1 := by
  have hTube : testTube.Contains p := by
    change ‖p-testTube.center‖≤_
    rwa [testTube_radius]
  refine ⟨?_,testTube.domain hTube testTube_guards,?_,testTube_endpoint_positive hTube⟩
  · intro hpB
    have hB := Metric.mem_closedBall.mp hpB
    have h := dist_triangle testTube.center p lanfordWeightedCenter
    rw [dist_comm testTube.center p] at h
    simp only [dist_eq_norm] at h hB
    linarith only [h,hB,testTube_center_separation,hp]
  · have h := testTube.opNorm_le hTube testTube_guards (show (2:ℤ)≤5 by decide) testTube_columns
    simpa only [Int.cast_ofNat] using h

#print axioms testTube_endpoint_positive
#print axioms lanford_exterior_step_twenty_three

end LanfordGrid
end
end FeigenbaumTangency
