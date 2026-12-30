import Witness.LanfordRoundedReplayChecks

namespace FeigenbaumTangency
open Polynomial
open scoped Polynomial
namespace LanfordGrid

theorem unitR_pos : 0 < (unit:ℝ) := by exact_mod_cast unit_pos

theorem unit5div2_real : ((5*unit/2:ℤ):ℝ)/(unit:ℝ)=(5:ℝ)/2 := by
  have hh : 2*(5*unit/2:ℤ)=5*unit := by decide
  have h : (2:ℝ)*((5*unit/2:ℤ):ℝ)=5*(unit:ℝ) := by exact_mod_cast hh
  apply (div_eq_iff unitR_pos.ne').2
  linarith only [h]

theorem inputBall_sound : inputBall.Encloses lanfordWienerInput := by
  have hh : coeffs [unit,5*unit/2] unit=lanfordWienerInput := by
    apply lp.ext
    funext n
    rw [coeffs_apply,lanfordWienerInput,wienerLine,lp.coeFn_add,Pi.add_apply,
      wienerConst,wienerMonomial_apply,wienerMonomial_apply]
    cases n with
    | zero => simp [unitR_pos.ne']
    | succ n =>
      cases n with
      | zero => simpa only [List.getD_cons_succ,List.getD_cons_zero,if_pos rfl,
          Nat.succ_ne_zero,if_false,zero_add] using unit5div2_real
      | succ n => simp
  exact hh ▸ Ball.exact_sound _

theorem scaleNum_sound (p : Row) :
    (scaleNum p:ℝ)/(unit:ℝ)=lanfordWienerScale (coeffs p unit) := by
  rw [scaleNum,Int.cast_sub,sub_div,div_self unitR_pos.ne',lanfordWienerScale,coeffs_apply]

theorem firstBall_sound (p : Row) :
    (firstBall p).Encloses (lanfordWienerX1 (coeffs p unit)) := by
  have h := Ball.scale_sound cap (scaleNum p) unit_pos
    (Ball.scale_sound cap (scaleNum p) unit_pos inputBall_sound)
  simpa only [firstBall,scaleNum_sound,lanfordWienerX1,pow_two,smul_smul] using h

theorem exact_one_sound : (Ball.exact [unit]).Encloses (wienerConst 1) := by
  simpa only [abs_const,div_self unitR_pos.ne'] using Ball.exact_sound [unit]

theorem exact_neg_one_sound : (Ball.exact [-unit]).Encloses (wienerConst (-1)) := by
  simpa only [abs_const,Int.cast_neg,neg_div,div_self unitR_pos.ne'] using Ball.exact_sound [-unit]

theorem argBall_sound {a : Ball} {x : WienerCoeffs} (h : a.Encloses x) :
    (argBall a).Encloses (lanfordWienerZ x) := by
  have h' := Ball.scale_sound cap 2 (by decide : (0:ℤ)<5) (Ball.add_sound h exact_neg_one_sound)
  simpa only [argBall,lanfordWienerZ,Int.cast_ofNat,wienerMonomial_neg,sub_eq_add_neg,wienerConst]
    using h'

theorem squareBall_sound (p : Row) {a : Ball} {x : WienerCoeffs} (h : a.Encloses x)
    (hguard : (argBall a).size≤unit) :
    (squareBall p a).Encloses (lanfordWienerSquareAt (coeffs p unit) x) := by
  have hZ := argBall_sound h
  have hZn : ‖lanfordWienerZ x‖≤1 := (Ball.normUpper hZ).trans
    ((div_le_iff₀ unitR_pos).2 (by
      have hh : ((argBall a).size:ℝ)≤(unit:ℝ) := by exact_mod_cast hguard
      simpa only [one_mul] using hh))
  have hm := Ball.mul_sound cap h (Ball.horner_sound cap hZ hZn p)
  have h' := Ball.add_sound exact_one_sound (Ball.scale_sound cap (-1) (by decide : (0:ℤ)<1) hm)
  simpa only [squareBall,lanfordWienerSquareAt,lanfordWienerZ,Int.cast_neg,Int.cast_one,
    div_one,neg_one_smul,sub_eq_add_neg] using h'

theorem returnBall_sound (p : Row) (ha : 0 < scaleNum p)
    (h1 : (argBall (firstBall p)).size≤unit) (h2 : (argBall (secondBall p)).size≤unit) :
    (returnBall p).Encloses (lanfordWienerReturn (coeffs p unit)) := by
  have hB : (interBall p).Encloses (lanfordWienerB (coeffs p unit)) :=
    squareBall_sound p (firstBall_sound p) h1
  have hX : (secondBall p).Encloses (lanfordWienerX2 (coeffs p unit)) :=
    Ball.mul_sound cap hB hB
  have hC := squareBall_sound p hX h2
  have hN := Ball.add_sound exact_one_sound (Ball.scale_sound cap unit ha hC)
  have ha' : (scaleNum p:ℝ)≠0 := by exact_mod_cast ha.ne'
  have hz : ((unit:ℝ)/(scaleNum p:ℝ))=(lanfordWienerScale (coeffs p unit))⁻¹ := by
    rw [←scaleNum_sound]
    field_simp
  rw [hz] at hN
  exact Ball.divide_sound hN

theorem residualUpper_sound (p : Row) (ha : 0 < scaleNum p)
    (h1 : (argBall (firstBall p)).size≤unit) (h2 : (argBall (secondBall p)).size≤unit) :
    ‖lanfordWienerReturn (coeffs p unit)-coeffs p unit‖≤(residualUpper p:ℝ)/(unit:ℝ) := by
  have he := returnBall_sound p ha h1 h2
  have hb := norm_add_le (lanfordWienerReturn (coeffs p unit)-(returnBall p).rep)
    ((returnBall p).rep-coeffs p unit)
  rw [sub_add_sub_cancel] at hb
  have hc : ‖(returnBall p).rep-coeffs p unit‖=(mass (subRaw (returnBall p).center p):ℝ)/(unit:ℝ) := by
    rw [Ball.rep,←coeffs_subRaw,norm_coeffs _ unit_pos]
  rw [residualUpper,Int.cast_add,add_div,add_comm]
  rw [hc] at hb
  exact hb.trans (add_le_add he le_rfl)

theorem oldRow_rep : coeffs oldRow unit=lanfordUnweight lanfordWeightedCenter := by
  have hRat : oldRow.map (fun n : ℤ => (n:ℚ)/(unit:ℚ))=lanfordCenterFactoredRat := by
    decide +kernel
  unfold coeffs
  rw [hRat]
  apply lp.ext
  funext n
  have hh := lanford_residual_center_matches_enclosure
  rw [lanfordRatWiener_apply,lanfordListPolynomial_coeff]
  cases n with
  | zero => simpa only [lanfordUnweight_zero,lanfordWeightedCenter_zero] using hh.1
  | succ n => simpa only [lanfordUnweight_tail,lanfordWeightedCenter_tail] using hh.2 n

theorem lanfordWeight_unweight (u : WienerCoeffs) : lanfordWeight (lanfordUnweight u)=u := by
  apply lp.ext
  funext n
  cases n with
  | zero => rw [lanfordWeight_zero,lanfordUnweight_zero]; ring
  | succ n => simp only [lanfordWeight_tail,lanfordUnweight_tail]

noncomputable def tightWeightedCenter : WienerCoeffs := lanfordWeight (coeffs tightRow unit)

theorem tightCenter_mem : tightWeightedCenter∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := by
  have h : mass (subRaw tightRow oldRow)*100000≤6*unit := by decide +kernel
  have h' : (mass (subRaw tightRow oldRow):ℝ)*100000≤6*(unit:ℝ) := by exact_mod_cast h
  have hBound : ‖coeffs tightRow unit-coeffs oldRow unit‖≤(6:ℝ)/100000 := by
    rw [←coeffs_subRaw,norm_coeffs _ unit_pos]
    apply (div_le_iff₀ unitR_pos).2
    linarith only [h']
  have hh := (lanfordWeight_norm_for_modulus (coeffs tightRow unit-coeffs oldRow unit)).trans
    (mul_le_mul_of_nonneg_left hBound (by norm_num : (0:ℝ)≤10))
  apply Metric.mem_closedBall.mpr
  rw [dist_eq_norm]
  have he : lanfordWeight (coeffs oldRow unit)=lanfordWeightedCenter := by
    rw [oldRow_rep,lanfordWeight_unweight]
  rw [tightWeightedCenter,←he,←lanfordWeight_sub_for_modulus]
  exact hh.trans_eq (by norm_num)

theorem lanfordPreconditioner_norm_le (u : WienerCoeffs) :
    ‖lanfordWienerPreconditioner u‖≤‖u‖ := by
  have h₀ : lanfordWienerPreconditioner u 0=((1000:ℝ)/3669)*u 0 := by
    simp only [lanfordWienerPreconditioner,wienerConst,lp.coeFn_add,Pi.add_apply,lp.coeFn_neg,
      Pi.neg_apply,wienerMonomial_apply,if_true]
    ring
  have ht (n : ℕ) : lanfordWienerPreconditioner u (n+1)= -u (n+1) := by
    simp only [lanfordWienerPreconditioner,wienerConst,lp.coeFn_add,Pi.add_apply,lp.coeFn_neg,
      Pi.neg_apply,wienerMonomial_apply,if_neg (Nat.succ_ne_zero n),add_zero]
  rw [wiener_norm_tail_eq (lanfordWienerPreconditioner u),wiener_norm_tail_eq u,h₀]
  simp_rw [ht,abs_neg,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1000/3669)]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)) le_rfl

theorem tightCenter_Newton_residual :
    ‖lanfordWeightedNewton tightWeightedCenter-tightWeightedCenter‖≤(11:ℝ)/10^26 := by
  let H := coeffs tightRow unit
  have h := residualUpper_sound tightRow tightScale_pos tightGuards.1 tightGuards.2
  have harith : (residualUpper tightRow:ℝ)*10^27≤11*(unit:ℝ) := by
    exact_mod_cast tightResidual_arithmetic
  have hUnweighted : ‖lanfordWienerReturn H-H‖≤(11:ℝ)/10^27 :=
    h.trans ((div_le_iff₀ unitR_pos).2 (by linarith only [harith]))
  change ‖lanfordWeightedNewton (lanfordWeight H)-lanfordWeight H‖≤_
  rw [lanfordWeightedNewton,lanford_unweight_weight,←lanfordWeight_sub_for_modulus,
    lanfordWienerNewton]
  let z := lanfordWienerPreconditioner (lanfordWienerReturn H-H)
  change ‖lanfordWeight (H-z-H)‖≤_
  rw [show H-z-H= -z by abel]
  refine (lanfordWeight_norm_for_modulus _).trans ?_
  rw [norm_neg]
  exact (mul_le_mul_of_nonneg_left ((lanfordPreconditioner_norm_le _).trans hUnweighted)
    (by norm_num)).trans_eq (by norm_num)

theorem lanford_fixed_point_tight_enclosure {p : WienerCoeffs}
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hFix : lanfordWeightedNewton p=p) :
    ‖p-tightWeightedCenter‖≤(11:ℝ)/10^25 :=
  ((lanford_fixed_point_distance_of_newton_residual hp tightCenter_mem hFix).trans
    (mul_le_mul_of_nonneg_left tightCenter_Newton_residual (by norm_num))).trans_eq (by norm_num)

#print axioms returnBall_sound
#print axioms residualUpper_sound
#print axioms tightGuards
#print axioms tightResidual_arithmetic
#print axioms tightCenter_mem
#print axioms tightCenter_Newton_residual
#print axioms lanford_fixed_point_tight_enclosure

end LanfordGrid
end FeigenbaumTangency
