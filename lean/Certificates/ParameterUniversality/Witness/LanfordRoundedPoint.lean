import Witness.LanfordFastGrid

namespace FeigenbaumTangency.LanfordGrid.Point

def first (n : ℕ) (p : Row) : Ball :=
  (inputBall.scale n (scaleNum p) unit).scale n (scaleNum p) unit

def arg (n : ℕ) (x : Ball) : Ball :=
  (x.add (Ball.exact [-unit])).scale n 2 5

def square (n : ℕ) (p : Row) (x : Ball) : Ball :=
  (Ball.exact [unit]).add ((x.mulFast n ((arg n x).hornerFast n p)).scale n (-1) 1)

def middle (n : ℕ) (p : Row) : Ball := square n p (first n p)

def second (n : ℕ) (p : Row) : Ball := (middle n p).mulFast n (middle n p)

def numerator (n : ℕ) (p : Row) : Ball :=
  (Ball.exact [unit]).add ((square n p (second n p)).scale n unit (scaleNum p))

def value (n : ℕ) (p : Row) : Ball := (numerator n p).divide

def residual (n : ℕ) (p : Row) : ℤ :=
  mass (subRaw (value n p).center p)+(value n p).radius

theorem first_sound (n : ℕ) (p : Row) :
    (first n p).Encloses (lanfordWienerX1 (coeffs p unit)) := by
  have h := Ball.scale_sound n (scaleNum p) unit_pos
    (Ball.scale_sound n (scaleNum p) unit_pos inputBall_sound)
  simpa only [first,scaleNum_sound,lanfordWienerX1,pow_two,smul_smul] using h

theorem arg_sound (n : ℕ) {a : Ball} {x : WienerCoeffs} (h : a.Encloses x) :
    (arg n a).Encloses (lanfordWienerZ x) := by
  have h' := Ball.scale_sound n 2 (by decide : (0:ℤ)<5) (Ball.add_sound h exact_neg_one_sound)
  simpa only [arg,lanfordWienerZ,Int.cast_ofNat,wienerMonomial_neg,sub_eq_add_neg,wienerConst] using h'

theorem square_sound (n : ℕ) (p : Row) {a : Ball} {x : WienerCoeffs} (h : a.Encloses x)
    (hguard : (arg n a).size≤unit) :
    (square n p a).Encloses (lanfordWienerSquareAt (coeffs p unit) x) := by
  have hZ := arg_sound n h
  have hz : ‖lanfordWienerZ x‖≤1 := (Ball.normUpper hZ).trans
    ((div_le_iff₀ unitR_pos).2 (by
      have hh : ((arg n a).size:ℝ)≤(unit:ℝ) := by exact_mod_cast hguard
      simpa only [one_mul] using hh))
  have hm := Ball.mulFast_sound n h (Ball.hornerFast_sound n hZ hz p)
  have h' := Ball.add_sound exact_one_sound (Ball.scale_sound n (-1) (by decide : (0:ℤ)<1) hm)
  simpa only [square,lanfordWienerSquareAt,lanfordWienerZ,Int.cast_neg,Int.cast_one,
    div_one,neg_one_smul,sub_eq_add_neg] using h'

theorem value_sound (n : ℕ) (p : Row) (ha : 0 < scaleNum p)
    (h1 : (arg n (first n p)).size≤unit) (h2 : (arg n (second n p)).size≤unit) :
    (value n p).Encloses (lanfordWienerReturn (coeffs p unit)) := by
  have hB : (middle n p).Encloses (lanfordWienerB (coeffs p unit)) :=
    square_sound n p (first_sound n p) h1
  have hX : (second n p).Encloses (lanfordWienerX2 (coeffs p unit)) :=
    Ball.mulFast_sound n hB hB
  have hC := square_sound n p hX h2
  have hN := Ball.add_sound exact_one_sound (Ball.scale_sound n unit ha hC)
  have ha' : (scaleNum p:ℝ)≠0 := by exact_mod_cast ha.ne'
  have hz : ((unit:ℝ)/(scaleNum p:ℝ))=(lanfordWienerScale (coeffs p unit))⁻¹ := by
    rw [←scaleNum_sound]
    field_simp
  rw [hz] at hN
  exact Ball.divide_sound hN

theorem residual_sound (n : ℕ) (p : Row) (ha : 0 < scaleNum p)
    (h1 : (arg n (first n p)).size≤unit) (h2 : (arg n (second n p)).size≤unit) :
    ‖lanfordWienerReturn (coeffs p unit)-coeffs p unit‖≤(residual n p:ℝ)/(unit:ℝ) := by
  have he := value_sound n p ha h1 h2
  have hb := norm_add_le (lanfordWienerReturn (coeffs p unit)-(value n p).rep)
    ((value n p).rep-coeffs p unit)
  rw [sub_add_sub_cancel] at hb
  have hc : ‖(value n p).rep-coeffs p unit‖=(mass (subRaw (value n p).center p):ℝ)/(unit:ℝ) := by
    rw [Ball.rep,←coeffs_subRaw,norm_coeffs _ unit_pos]
  rw [residual,Int.cast_add,add_div,add_comm]
  rw [hc] at hb
  exact hb.trans (add_le_add he le_rfl)

#print axioms value_sound
#print axioms residual_sound

end FeigenbaumTangency.LanfordGrid.Point
