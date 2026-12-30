import Witness.LanfordForwardTube
import Witness.LanfordRawFourExclusion

namespace FeigenbaumTangency
open Set Function
noncomputable section
namespace LanfordGrid

/-- Retain only the scalar constant coefficient without reducing the
Wiener error budget. Scalar evaluations then need polynomial cap one. -/
def Ball.headBall (X : Ball) : Ball := ⟨[X.center.getD 0 0],X.radius⟩

def Ball.headLower (X : Ball) : ℤ := X.center.getD 0 0-X.radius

def Ball.headUpper (X : Ball) : ℤ := X.center.getD 0 0+X.radius

private theorem wienerConst_head (x : ℝ) : (wienerConst x) 0=x := by
  simp [wienerConst,wienerMonomial_apply]

private theorem constant_difference (a b : ℝ) : ‖wienerConst a-wienerConst b‖=|a-b| := by
  have he : wienerConst a-wienerConst b=wienerConst (a-b) := by
    apply lp.ext
    funext n
    simp only [lp.coeFn_sub,Pi.sub_apply,wienerConst,wienerMonomial_apply]
    cases n <;> simp
  rw [he]
  exact wienerMonomial_norm _ _

theorem Ball.headBall_sound {X : Ball} {v : WienerCoeffs} (hX : X.Encloses v) :
    X.headBall.Encloses (wienerConst (v 0)) := by
  change ‖wienerConst (v 0)-coeffs [X.center.getD 0 0] unit‖≤_
  rw [abs_const,constant_difference,←coeffs_apply X.center]
  exact (wiener_abs_coeff_le (v-X.rep) 0).trans hX

theorem Ball.head_interval {X : Ball} {v : WienerCoeffs} (hx : X.Encloses v) :
    (X.headLower:ℝ)/(unit:ℝ) ≤ v 0 ∧ v 0 ≤ (X.headUpper:ℝ)/(unit:ℝ) := by
  have h := abs_le.mp ((wiener_abs_coeff_le (v-X.rep) 0).trans hx)
  change -((X.radius:ℝ)/(unit:ℝ))≤v 0-coeffs X.center unit 0 ∧
    v 0-coeffs X.center unit 0≤(X.radius:ℝ)/(unit:ℝ) at h
  rw [coeffs_apply] at h
  unfold Ball.headLower Ball.headUpper
  push_cast
  rw [sub_div,add_div]
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

def ForwardGridTube.rawEndpointBall (t : ForwardGridTube) : Ball := ⟨[-t.a],t.aError⟩

theorem ForwardGridTube.rawEndpointBall_sound {t : ForwardGridTube} {p : WienerCoeffs}
    (hp : t.Contains p) : t.rawEndpointBall.Encloses (wienerConst (lanfordRealCoeffMap p 1)) := by
  change ‖wienerConst (lanfordRealCoeffMap p 1)-coeffs [-t.a] unit‖≤(t.aError:ℝ)/(unit:ℝ)
  rw [abs_const,constant_difference]
  have h1 : lanfordRealCoeffMap p 1= -lanfordWienerScale (lanfordUnweight p) := by
    rw [lanfordRealCoeffMap_endpoint,lanfordWienerScale,lanfordUnweight_zero]
    ring
  rw [h1,Int.cast_neg,neg_div,neg_sub_neg,abs_sub_comm]
  refine (t.scale_difference hp).trans ?_
  have h := quotientUpper_sound t.error 10 (by decide)
  unfold ForwardGridTube.aError
  rw [div_div,mul_comm (unit:ℝ),←div_div]
  exact div_le_div_of_nonneg_right h unitR_pos.le

def Ball.rawScalarSquare (X : Ball) : Ball := (X.mul 1 X).headBall

theorem Ball.rawScalarSquare_sound {X : Ball} {x : ℝ} (h : X.Encloses (wienerConst x)) :
    X.rawScalarSquare.Encloses (wienerConst (x^2)) := by
  have hv := Ball.headBall_sound (Ball.mul_sound 1 h h)
  have hh : wienerMul (wienerConst x) (wienerConst x) 0=x^2 := by
    rw [←wienerEval_zero_arg, wienerEval_mul (by norm_num : |(0:ℝ)|≤1),
      wienerEval_zero_arg,wienerConst_head,pow_two]
  rw [hh] at hv
  exact hv

/-- All the polynomial operations in this scalar check use cap one;
the original coefficient data still include their full Wiener tail. -/
def ForwardGridTube.rawScalarValue (t : ForwardGridTube) (X : Ball) : Ball :=
  ((Ball.exact [unit]).add ((X.mul 1 (t.input.compUncertain 1 (argBall X))).scale 1 (-1) 1)).headBall

theorem ForwardGridTube.rawScalarValue_sound {t : ForwardGridTube} {p : WienerCoeffs} {X : Ball} {x : ℝ}
    (hp : t.Contains p) (hX : X.Encloses (wienerConst x)) (hGuard : (argBall X).size≤unit) :
    (t.rawScalarValue X).Encloses (wienerConst (lanfordWienerSquaredEval (lanfordUnweight p) x)) := by
  have hZ₀ : ‖lanfordWienerZ (wienerConst x)‖≤(1:ℝ) := by
    simpa only [Int.cast_one] using Ball.guard_norm (k:=1)
      (argBall_sound hX) (by simpa only [one_mul] using hGuard)
  have hW := Ball.compUncertain_sound 1 (t.input_sound hp) (argBall_sound hX) hZ₀
  have hM := Ball.mul_sound 1 hX hW
  have hv := Ball.add_sound exact_one_sound (Ball.scale_sound 1 (-1) (by decide : (0:ℤ)<1) hM)
  have he : (lanfordWienerSquareAt (lanfordUnweight p) (wienerConst x)) 0=
      lanfordWienerSquaredEval (lanfordUnweight p) x := by
    rw [←wienerEval_zero_arg,lanfordWienerSquareAt_eval (by norm_num : |(0:ℝ)|≤1) hZ₀,
      wienerEval_zero_arg,wienerConst_head]
  have hR : (t.rawScalarValue X).Encloses
      (wienerConst (lanfordWienerSquareAt (lanfordUnweight p) (wienerConst x) 0)) := by
    simpa only [ForwardGridTube.rawScalarValue,lanfordWienerSquareAt,Int.cast_neg,Int.cast_one,div_one,
      neg_one_smul,sub_eq_add_neg] using Ball.headBall_sound hv
  rwa [he] at hR

def ForwardGridTube.rawMiddleBall (t : ForwardGridTube) : Ball :=
  t.rawScalarValue t.rawEndpointBall.rawScalarSquare

def ForwardGridTube.rawFourBall (t : ForwardGridTube) : Ball :=
  t.rawScalarValue t.rawMiddleBall.rawScalarSquare

/-- Integer tests for strict old-interval inputs and a negative raw
four-iterate. They do not require division by the endpoint. -/
structure ForwardGridTube.RawFourNegative (t : ForwardGridTube) : Prop where
  endpoint_lower : -unit < t.rawEndpointBall.headLower
  endpoint_upper : t.rawEndpointBall.headUpper < 0
  first_guard : (argBall t.rawEndpointBall.rawScalarSquare).size≤unit
  middle_lower : 0 < t.rawMiddleBall.headLower
  middle_upper : t.rawMiddleBall.headUpper < unit
  second_guard : (argBall t.rawMiddleBall.rawScalarSquare).size≤unit
  negative : t.rawFourBall.headUpper < 0

theorem ForwardGridTube.rawFourNegative_sound {t : ForwardGridTube} {p : WienerCoeffs}
    (hp : t.Contains p) (h : t.RawFourNegative) :
    let F := lanfordRealCoeffMap p
    F 1 ∈ Ioo (-1:ℝ) 0 ∧ F (F 1) ∈ Ioo (0:ℝ) 1 ∧ (F^[4]) 0<0 := by
  let F := lanfordRealCoeffMap p
  have hA := t.rawEndpointBall_sound hp
  have hB : t.rawMiddleBall.Encloses (wienerConst (F (F 1))) :=
    t.rawScalarValue_sound hp (Ball.rawScalarSquare_sound hA) h.first_guard
  have hC : t.rawFourBall.Encloses (wienerConst (F (F (F 1)))) :=
    t.rawScalarValue_sound hp (Ball.rawScalarSquare_sound hB) h.second_guard
  have hA' := Ball.head_interval hA
  have hB' := Ball.head_interval hB
  have hC' := Ball.head_interval hC
  rw [wienerConst_head] at hA' hB' hC'
  have hTip : F 0=1 := by change lanfordWienerSquaredEval _ (0^2)=1; simp [lanfordWienerSquaredEval]
  change F 1∈Ioo (-1:ℝ) 0 ∧ F (F 1)∈Ioo (0:ℝ) 1 ∧ (F^[4]) 0<0
  rw [raw_four_eq_at_one hTip]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · refine lt_of_lt_of_le ((lt_div_iff₀ unitR_pos).2 ?_) hA'.1
    rw [neg_one_mul]
    exact_mod_cast h.endpoint_lower
  · have hn : (t.rawEndpointBall.headUpper:ℝ)<0 := by exact_mod_cast h.endpoint_upper
    exact hA'.2.trans_lt (div_neg_of_neg_of_pos hn unitR_pos)
  · exact (div_pos (by exact_mod_cast h.middle_lower) unitR_pos).trans_le hB'.1
  · exact hB'.2.trans_lt ((div_lt_one unitR_pos).2 (by exact_mod_cast h.middle_upper))
  · have hn : (t.rawFourBall.headUpper:ℝ)<0 := by exact_mod_cast h.negative
    exact hC'.2.trans_lt (div_neg_of_neg_of_pos hn unitR_pos)

/-- The integer endpoints enclose the raw four-iterate itself. -/
theorem ForwardGridTube.rawFour_range {t : ForwardGridTube} {p : WienerCoeffs}
    (hp : t.Contains p) (h : t.RawFourNegative) :
    (t.rawFourBall.headLower:ℝ)/(unit:ℝ) ≤ ((lanfordRealCoeffMap p)^[4]) 0 ∧
    ((lanfordRealCoeffMap p)^[4]) 0 ≤ (t.rawFourBall.headUpper:ℝ)/(unit:ℝ) := by
  let F := lanfordRealCoeffMap p
  have hA := t.rawEndpointBall_sound hp
  have hB : t.rawMiddleBall.Encloses (wienerConst (F (F 1))) :=
    t.rawScalarValue_sound hp (Ball.rawScalarSquare_sound hA) h.first_guard
  have hC : t.rawFourBall.Encloses (wienerConst (F (F (F 1)))) :=
    t.rawScalarValue_sound hp (Ball.rawScalarSquare_sound hB) h.second_guard
  have hRange := Ball.head_interval hC
  rw [wienerConst_head] at hRange
  have hTip : F 0=1 := by change lanfordWienerSquaredEval _ ((0:ℝ)^2)=1; simp [lanfordWienerSquaredEval]
  change (t.rawFourBall.headLower:ℝ)/(unit:ℝ) ≤ (F^[4]) 0 ∧
    (F^[4]) 0 ≤ (t.rawFourBall.headUpper:ℝ)/(unit:ℝ)
  rwa [raw_four_eq_at_one hTip]

#print axioms Ball.rawScalarSquare_sound
#print axioms ForwardGridTube.rawScalarValue_sound
#print axioms ForwardGridTube.rawFourNegative_sound
#print axioms ForwardGridTube.rawFour_range

end LanfordGrid
end
end FeigenbaumTangency
