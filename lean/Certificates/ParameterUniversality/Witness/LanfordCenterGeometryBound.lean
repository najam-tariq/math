import Witness.LanfordColumnIntervalReplay
import Witness.LanfordWienerVariation

namespace FeigenbaumTangency

open Polynomial
open scoped Polynomial BigOperators
noncomputable section

namespace LanfordPolyBox

def geometryX₁ : LanfordPolyBox :=
  (ofRationals [1,5/2]).scale (LanfordInterval.embed (lanfordCenterRatScale*lanfordCenterRatScale))

def geometryB : LanfordPolyBox := squaredCenterAt geometryX₁

def geometryZ₂ : LanfordPolyBox := centerZ (geometryB.mul geometryB)

def geometryHderiv : LanfordPolyBox := ofRationals (rationalDerivList lanfordCenterFactoredRat)

private theorem geometryX₁_sound :
    geometryX₁.Encloses (C (lanfordCenterRatScale*lanfordCenterRatScale)*lanfordCenteredInput) := by
  have hh : lanfordListPolynomial [1,5/2]=lanfordCenteredInput := by
    simp only [lanfordListPolynomial,C_1,mul_zero,add_zero,lanfordCenteredInput]
    ring
  have hi : (ofRationals [1,5/2]).Encloses lanfordCenteredInput := by
    rw [←hh]
    exact ofRationals_sound _
  exact scale_sound (LanfordInterval.embed_sound _) hi

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 3000 in
private theorem geometryB_checked : geometryB.l1Upper≤1375000000000000 := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 3000 in
private theorem geometryZ₂_checked : geometryZ₂.l1Upper≤700000000000000 := by decide +kernel

private theorem geometryHderiv_checked : geometryHderiv.l1Upper≤800000000000000 := by decide +kernel

private theorem boxNorm_criterion {p : LanfordPolyBox} {P : ℚ[X]} {K : ℚ}
    (h : p.Encloses P) (hn : (p.l1Upper:ℚ)≤(lanfordIntervalScale:ℚ)*K) :
    ‖lanfordRatWiener P‖≤(K:ℝ) := by
  have hh := l1Upper_sound h
  have hR : (p.l1Upper:ℝ)≤(lanfordIntervalScale:ℝ)*(K:ℝ) := by exact_mod_cast hn
  exact (mul_le_mul_iff_of_pos_left (by exact_mod_cast lanfordIntervalScale_pos)).mp (hh.trans hR)

private theorem geometry_x₁_W :
    lanfordRatWiener (C (lanfordCenterRatScale*lanfordCenterRatScale)*lanfordCenteredInput)=
      lanfordWienerX1 (lanfordUnweight lanfordWeightedCenter) := by
  rw [lanfordRatWiener_C_mul,lanfordRatWiener_input,lanfordWeightedCenter_HPolynomial]
  have ha : (↑lanfordCenterRatScale:ℝ)=lanfordWienerScale (lanfordRatWiener lanfordCenterHPolynomial) := by
    simp only [lanfordCenterRatScale,lanfordWienerScale,lanfordRatWiener_apply,lanfordCenterHPolynomial,
      lanfordListPolynomial_coeff,Rat.cast_sub,Rat.cast_one]
  rw [lanfordWienerX1,Rat.cast_mul,ha,pow_two]

/-- Tight first-image bound at the exact center. -/
theorem lanford_center_B_norm :
    ‖lanfordWienerB (lanfordUnweight lanfordWeightedCenter)‖ ≤ (11:ℝ)/8 := by
  let P := lanfordPolynomialSquareAt lanfordCenterHPolynomial
    (C (lanfordCenterRatScale*lanfordCenterRatScale)*lanfordCenteredInput)
  have hh : geometryB.Encloses P := squaredCenterAt_center_sound geometryX₁_sound
  have hz : (geometryB.l1Upper:ℚ)≤(lanfordIntervalScale:ℚ)*((11:ℚ)/8) := by
    norm_num [lanfordIntervalScale]
    exact_mod_cast geometryB_checked
  have hl : lanfordRatWiener P=lanfordWienerB (lanfordUnweight lanfordWeightedCenter) := by
    simp only [P,lanfordWienerB,lanfordRatWiener_squareAt,←lanfordWeightedCenter_HPolynomial,geometry_x₁_W]
  have h := boxNorm_criterion hh hz
  rw [hl] at h
  simpa only [Rat.cast_div,Rat.cast_ofNat] using h

/-- Tight coefficient norm bound for the second argument at
the exact center, useful for propagation over the full ball. -/
theorem lanford_center_Z₂_norm :
    ‖lanfordWienerZ (lanfordWienerX2 (lanfordUnweight lanfordWeightedCenter))‖ ≤ (7:ℝ)/10 := by
  let P := lanfordPolynomialSquareAt lanfordCenterHPolynomial
    (C (lanfordCenterRatScale*lanfordCenterRatScale)*lanfordCenteredInput)
  have hh : geometryB.Encloses P := squaredCenterAt_center_sound geometryX₁_sound
  have hz : (geometryZ₂.l1Upper:ℚ)≤(lanfordIntervalScale:ℚ)*((7:ℚ)/10) := by
    norm_num [lanfordIntervalScale]
    exact_mod_cast geometryZ₂_checked
  have he := boxNorm_criterion (centerZ_sound (mul_sound hh hh)) hz
  have hl : lanfordRatWiener P=lanfordWienerB (lanfordUnweight lanfordWeightedCenter) := by
    simp only [P,lanfordWienerB,lanfordRatWiener_squareAt,←lanfordWeightedCenter_HPolynomial,geometry_x₁_W]
  rw [lanfordRatWiener_Z,lanfordRatWiener_mul,hl] at he
  simpa only [lanfordWienerX2,Rat.cast_div,Rat.cast_ofNat] using he

theorem lanford_center_derivative_coeff_norm :
    ‖lanfordRatWiener lanfordCenterHPolynomial.derivative‖ ≤ (4:ℝ)/5 := by
  have h := ofRationals_sound (rationalDerivList lanfordCenterFactoredRat)
  rw [rationalDerivList_polynomial] at h
  have hn : (geometryHderiv.l1Upper:ℚ)≤(lanfordIntervalScale:ℚ)*((4:ℚ)/5) := by
    norm_num [lanfordIntervalScale]
    exact_mod_cast geometryHderiv_checked
  simpa only [Rat.cast_div,Rat.cast_ofNat] using boxNorm_criterion h hn

#print axioms LanfordPolyBox.lanford_center_B_norm
#print axioms LanfordPolyBox.lanford_center_Z₂_norm
#print axioms LanfordPolyBox.lanford_center_derivative_coeff_norm

end LanfordPolyBox
end
end FeigenbaumTangency
