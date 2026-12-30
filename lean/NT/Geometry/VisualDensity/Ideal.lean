import NT.Geometry.VisualDensity.Crossing

open Real Set

namespace GromovVisual
noncomputable section

theorem circle_coord {d : ℝ} {v : Vec} (hv : v ∈ idealCircle (N (-d))) :
    v 3*cosh d = -(v 0*sinh d) := by
  have hvn := hv.2
  simp [dot,N,cosh_neg,sinh_neg] at hvn
  linarith

theorem circle_left {d L : ℝ} {v : Vec} (hgap : 1 / cosh d < slope L)
    (hv : v ∈ idealCircle (N (-d))) : dot v (E L) < 0 := by
  have h0 : 0 < v 0 := hv.1.1
  have hc : 0 < cosh d := cosh_pos _
  have he := circle_coord hv
  have hin := hv.1.2
  change -v 0 * v 0 + v 1 * v 1 + v 2*v 2 + v 3*v 3 = 0 at hin
  have h1 : (v 1*cosh d)^2 ≤ (v 0)^2 := by
    have h2 := congrArg (fun t : ℝ => t^2) he
    have h3 := congrArg (fun t : ℝ => cosh d^2*t) hin
    have h4 := congrArg (fun t : ℝ => (v 0)^2*t) (cosh_sq_sub_sinh_sq d)
    nlinarith only [h2,h3,h4,sq_nonneg (v 2*cosh d)]
  have hv1 : v 1*cosh d ≤ v 0 := by
    by_contra! hlt
    nlinarith only [h1,mul_pos (sub_pos.mpr hlt) (show 0 < v 1*cosh d+v 0 by linarith)]
  have hv1' := (le_div_iff₀ hc).mpr hv1
  have hlt := mul_lt_mul_of_pos_left hgap h0
  have hh : v 1 < v 0 * slope L := hv1'.trans_lt (by simpa only [mul_one_div] using hlt)
  have hh' := mul_lt_mul_of_pos_right hh (cosh_pos L)
  have hh'' : v 1 * cosh L < v 0 * sinh L := by
    rwa [slope,mul_assoc,div_mul_cancel₀ _ (cosh_pos L).ne'] at hh'
  simp [dot,E]
  linarith

theorem circle_not_central {d : ℝ} (hd : 0 < d) :
    Disjoint (idealCircle (N 0)) (idealCircle (N (-d))) := by
  apply Set.disjoint_left.mpr
  intro v h0 hd'
  have h := circle_coord hd'
  have hz : v 3=0 := (zero_plane v).symm.trans h0.2
  rw [hz,zero_mul,zero_eq_neg] at h
  exact (mul_pos hd'.1.1 (sinh_pos_iff.mpr hd)).ne' h

theorem ideal_disjoint {d L : ℝ} (hd : 0 < d) (hL : 0 ≤ L)
    (hgap : 1 / cosh d < slope L) :
    Disjoint (idealCircle (N 0)) (idealCircle (N (-d))) ∧
    Disjoint (idealCircle (N 0)) (idealCircle (J (E L) (N (-d)))) ∧
    Disjoint (idealCircle (N (-d))) (idealCircle (J (E L) (N (-d)))) := by
  refine ⟨circle_not_central hd, ?_, ?_⟩
  · apply Set.disjoint_left.mpr
    intro v h0 h2
    rw [← reflected_ideal hL] at h2
    obtain ⟨w,hw,rfl⟩ := h2
    have hc : w ∈ idealCircle (N 0) :=
      ⟨hw.1, (zero_plane w).trans ((J_coord3 L w).symm.trans ((zero_plane _).symm.trans h0.2))⟩
    exact Set.disjoint_left.mp (circle_not_central hd) hc hw
  · apply Set.disjoint_left.mpr
    intro v h1 h2
    rw [← reflected_ideal hL] at h2
    obtain ⟨w,hw,rfl⟩ := h2
    have h := circle_left hgap h1
    rw [J_flips_dot (E_unit L)] at h
    linarith only [h,circle_left hgap hw]

def screenNormal (w n : Vec) : Vec := n + dot w n • w

def visualRadius (w n : Vec) : ℝ := 1 / sqrt (1+dot w n ^ 2)

theorem screenNormal_perp {w n : Vec} (hw : w ∈ H3) :
    dot w (screenNormal w n) = 0 := by
  simp [screenNormal,dot_add_right,dot_smul_right,hw.2]

theorem screenNormal_sq {w n : Vec} (hw : w ∈ H3) (hn : dot n n=1) :
    dot (screenNormal w n) (screenNormal w n) = 1+dot w n^2 := by
  simp [screenNormal,dot_add,dot_add_right,dot_smul,dot_smul_right,hn,hw.2,dot_comm n w]
  ring

theorem visual_screen {w n v : Vec} (hperp : dot w v = 0) :
    dot (w+v) n = 0 ↔ dot v (screenNormal w n) = -(dot w n) := by
  rw [dot_add,screenNormal,dot_add_right,dot_smul_right,dot_comm v w,hperp,mul_zero,add_zero]
  constructor <;> intro h <;> linarith only [h]

theorem visualResidual_sq {w n v : Vec} (hw : w ∈ H3) (hn : dot n n=1)
    (hv : dot v v=1) (hperp : dot w v=0) (hi : dot (w+v) n=0) :
    let c := dot w n / (1+dot w n^2)
    let u := v + c • screenNormal w n
    dot u (screenNormal w n) = 0 ∧ dot u u = (visualRadius w n)^2 := by
  dsimp only
  have hp : 0 < 1+dot w n^2 := by positivity
  have h := (visual_screen hperp).mp hi
  constructor
  · rw [dot_add,dot_smul,screenNormal_sq hw hn,h]
    field_simp [hp.ne']; ring
  · simp only [dot_add,dot_add_right,dot_smul,dot_smul_right,hv,screenNormal_sq hw hn,h]
    rw [dot_comm (screenNormal w n) v,h]
    rw [visualRadius,div_pow,one_pow,sq_sqrt hp.le]
    field_simp [hp.ne']; ring

theorem visualRadius_le_one (w n : Vec) : visualRadius w n ≤ 1 := by
  have h : 1 ≤ sqrt (1+dot w n^2) := by
    calc
      1 = sqrt 1 := sqrt_one.symm
      _ ≤ sqrt (1+dot w n^2) := sqrt_le_sqrt (by linarith only [sq_nonneg (dot w n)])
  exact div_le_self (by norm_num) h

theorem visualRadius_lt_half {w n : Vec} (h : 2 < dot w n) :
    visualRadius w n < 1/2 := by
  have hh : 2 < sqrt (1+dot w n^2) := by
    have ha := sq_sqrt (show 0 ≤ 1+dot w n^2 by positivity)
    have hb := sqrt_nonneg (1+dot w n^2)
    nlinarith only [ha,hb,mul_pos (sub_pos.mpr h) (show 0 < dot w n+2 by linarith)]
  exact div_lt_div_of_pos_left (by norm_num) (by norm_num) hh

theorem visualRadius_reflect {L : ℝ} {w n : Vec} (h : dot w (E L)=0) :
    visualRadius w (J (E L) n) = visualRadius w n := by
  have h' := J_preserves_dot (E_unit L) w n
  rw [J_fixed h] at h'
  rw [visualRadius,visualRadius,h']

#print axioms ideal_disjoint
#print axioms visualResidual_sq

end
end GromovVisual
