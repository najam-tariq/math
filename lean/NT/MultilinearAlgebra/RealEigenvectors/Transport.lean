import NT.MultilinearAlgebra.RealEigenvectors.Points
import NT.MultilinearAlgebra.RealEigenvectors.Extension

namespace Qi.RealConstruction

theorem scalar_triple (a w b : R3) : dot a (cross w b)=dot (cross a w) b := by
  simp [dot,cross]
  ring

private theorem plane_decomposition {a w b : R3} (haa : dot a a=1) (hww : dot w w=1)
    (haw : dot a w=0) (hab : dot a b=0) :
    b = dot w b • w + dot a (cross w b) • cross a w := by
  have h :
      dot (cross a w) b • cross a w =
        (dot a a*dot w w-(dot a w)^2) • b -
        ((dot a a*dot w b) • w+(dot w w*dot a b) • a) +
        (dot a w*dot a b) • w+(dot a w*dot w b) • a := by
    funext i
    fin_cases i <;> simp [dot,cross,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul] <;> ring
  rw [scalar_triple,h,haa,hww,haw,hab]
  simp

private theorem plane_sine_cosine {a w b : R3} (haa : dot a a=1) (hww : dot w w=1)
    (hbb : dot b b=1) (haw : dot a w=0) (hab : dot a b=0) :
    (dot w b)^2+(dot a (cross w b))^2=1 := by
  let c := dot w b
  let s := dot a (cross w b)
  have he := plane_decomposition haa hww haw hab
  change b=c • w + s • cross a w at he
  have hn := congrArg (fun x => dot x x) he
  change dot b b=dot (c • w + s • cross a w) (c • w + s • cross a w) at hn
  rw [hbb] at hn
  simp only [dot_add_l,dot_add_r,dot_scale_l,dot_scale_r,hww,dot_cross_x,
    dot_cross_x',cross_sq,haa,haw,mul_one,zero_pow (by decide : 2≠0),sub_zero,mul_zero,
    zero_add,add_zero] at hn
  nlinarith only [hn]

theorem perpendicular_not_antipodal (i : Fin 3) : perpendicular i ≠ -planeAxis := by
  intro h
  have he := congrFun h 2
  have haxis : 0 < axis 2 := by change 0 < (3 : ℝ)/Real.sqrt 14; positivity
  have hb : (-planeAxis) 2=0 := by change -(0:ℝ)=0; simp
  have hh : (radical i)⁻¹*(coordinate i 2-axial i*axis 2)=0 := by
    simpa only [perpendicular,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,hb] using he
  have hz := (mul_eq_zero.mp hh).resolve_left (inv_ne_zero (radical_positive i).ne')
  by_cases hi : i=2
  · subst i
    have ht : axial (2:Fin 3)=axis 2 := dot_coordinate _ _
    have hp := axial_sq_lt (2 : Fin 3)
    have hc : coordinate (2:Fin 3) 2=1 := by simp [coordinate]
    rw [hc,← ht] at hz
    nlinarith
  · have hc : coordinate i 2=0 := by simp [coordinate,Ne.symm hi]
    rw [hc,zero_sub] at hz
    have hh := mul_pos (axial_positive i) haxis
    linarith

theorem halfAngle_denominator_positive (i : Fin 3) :
    0 < 1+dot (perpendicular i) planeAxis := by
  have hn : perpendicular i+planeAxis≠0 := by
    intro h
    exact perpendicular_not_antipodal i (eq_neg_of_add_eq_zero_left h)
  have hp : 0 < dot (perpendicular i+planeAxis) (perpendicular i+planeAxis) := by
    let v := perpendicular i+planeAxis
    have hv : ∃ j, v j≠0 := by
      by_contra! h
      exact hn (funext h)
    obtain ⟨j,hj⟩ := hv
    change 0 < v 0*v 0+v 1*v 1+v 2*v 2
    fin_cases j
    · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_self_pos.mpr hj) (mul_self_nonneg _))
        (mul_self_nonneg _)
    · exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr hj))
        (mul_self_nonneg _)
    · exact add_pos_of_nonneg_of_pos (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_pos.mpr hj)
  simp only [dot_add_l,dot_add_r,perp_unit,planeAxis_unit,dot_comm planeAxis (perpendicular i)] at hp
  linarith

private theorem half_parameters {c s : ℝ} (hc : 0 < 1+c) (h : c^2+s^2=1) :
    halfCos (s/(1+c))=c ∧ halfSin (s/(1+c))=s := by
  have hsq : (1+c)^2+s^2=2*(1+c) := by nlinarith only [h]
  have hn : (1+c)^2 ≠ 0 := pow_ne_zero _ hc.ne'
  have he : ((1+c)^2+s^2) ≠ 0 := by rw [hsq]; exact mul_ne_zero (by norm_num) hc.ne'
  constructor
  · unfold halfCos
    field_simp [hc.ne',hn,he] <;> nlinarith only [h, congrArg (fun z : ℝ => c*z) h]
  · unfold halfSin
    field_simp [hc.ne',hn,he] <;> nlinarith only [h, congrArg (fun z : ℝ => s*z) h]

theorem archived_twist_points (i : Fin 3) :
    twist archivedAngle.eval (coordinate i) = planePoint i := by
  let t := axial i
  let p := perpendicular i
  let d := radical i
  let c := dot p planeAxis
  let s := dot axis (cross p planeAxis)
  have hab : c^2+s^2=1 := plane_sine_cosine axis_unit (perp_unit i) planeAxis_unit
    (perp_axis i) axes_perp
  obtain ⟨hc,hs⟩ := half_parameters (halfAngle_denominator_positive i) hab
  have hb : planeAxis=c • p+s • cross axis p := plane_decomposition axis_unit (perp_unit i)
    (perp_axis i) axes_perp
  have hw : coordinate i - t • axis = d • p := by
    change coordinate i - t • axis = d • ((radical i)⁻¹ • (coordinate i-axial i • axis))
    funext j
    simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,d,t,← mul_assoc]
    rw [mul_inv_cancel₀ (radical_positive i).ne',one_mul]
  have hd : cross axis (coordinate i)=d • cross axis p := by
    have he := congrArg (cross axis) hw
    simpa [cross_sub_r,cross_scale_r] using he
  change rotate axis (halfCos (archivedAngle.eval ((axial i)^2)))
    (halfSin (archivedAngle.eval ((axial i)^2))) (coordinate i) = _
  rw [archivedAngle_values]
  change rotate axis (halfCos (s/(1+c))) (halfSin (s/(1+c))) (coordinate i) = _
  rw [hc,hs]
  unfold rotate planePoint
  change t • axis + c • (coordinate i-t • axis) + s • cross axis (coordinate i) =
    t • axis+d • planeAxis
  rw [hw,hd,hb]
  funext j
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

#print axioms archived_twist_points

end Qi.RealConstruction
