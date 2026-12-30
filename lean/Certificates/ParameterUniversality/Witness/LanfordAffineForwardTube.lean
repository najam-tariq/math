import Witness.LanfordForwardTube
import Witness.LanfordDepth32PointSound

namespace FeigenbaumTangency
open Set Function
noncomputable section

/-- An affine approximation to a whole parameter segment. The error at
the output grows with the discrepancy in the transported direction,
rather than with the full width of the input segment. -/
structure LanfordAffineStep (c v c' v' : WienerCoeffs)
    (T r e e' L ε η : ℝ) : Prop where
  guard : ∀ q∈Metric.closedBall c r, LanfordForwardDomain (lanfordUnweight q)
  derivative_bound : ∀ q∈Metric.closedBall c r, ‖fderiv ℝ lanfordWeightedReturn q‖ ≤ L
  direction_error : ∀ q∈Metric.closedBall c r, ‖fderiv ℝ lanfordWeightedReturn q v-v'‖≤η
  center_error : ‖lanfordWeightedReturn c-c'‖≤ε
  width : T*‖v‖+e≤r
  budget : L*e+ε+T*η≤e'
  nonneg : 0 ≤ L

theorem LanfordAffineStep.in_ball {c v c' v' u : WienerCoeffs} {T r e e' L ε η x : ℝ}
    (h : LanfordAffineStep c v c' v' T r e e' L ε η)
    (hx : |x|≤T) (hu : ‖u-(c+x • v)‖≤e) :
    u ∈ Metric.closedBall c r := by
  apply Metric.mem_closedBall.mpr
  rw [dist_eq_norm]
  have hh := norm_sub_le_norm_sub_add_norm_sub u (c+x • v) c
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs] at hh
  have hz := mul_le_mul_of_nonneg_right hx (norm_nonneg v)
  exact hh.trans (by linarith only [h.width,hu,hz])

theorem LanfordAffineStep.map_ball {c v c' v' u : WienerCoeffs} {T r e e' L ε η x : ℝ}
    (h : LanfordAffineStep c v c' v' T r e e' L ε η)
    (hx : |x|≤T) (hu : ‖u-(c+x • v)‖≤e) :
    ‖lanfordWeightedReturn u-(c'+x • v')‖≤e' := by
  have he : 0≤e := (norm_nonneg _).trans hu
  have hT : 0≤T := (abs_nonneg _).trans hx
  have hLine (s : ℝ) (hs : |s|≤T) : c+s • v ∈ Metric.closedBall c r :=
    h.in_ball hs (by simpa only [sub_self,norm_zero] using he)
  have hU := h.in_ball hx hu
  have hCompare : ‖lanfordWeightedReturn u-lanfordWeightedReturn (c+x • v)‖≤L*‖u-(c+x • v)‖ :=
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜:=ℝ)
      (fun q hq => ((lanfordWeightedReturn_hasStrictFDerivAt_forward (h.guard q hq)).hasFDerivAt).hasFDerivWithinAt)
      h.derivative_bound (convex_closedBall c r) (hLine x hx) hU
  let f := fun s : ℝ => lanfordWeightedReturn (c+s • v)-s • v'
  have hDer (s : ℝ) (hs : s∈Icc (-T) T) :
      HasDerivAt f (fderiv ℝ lanfordWeightedReturn (c+s • v) v-v') s := by
    have hC : HasDerivAt (fun s : ℝ => c+s • v) v s := by
      simpa only [one_smul] using (((hasDerivAt_id s).smul_const v).const_add c)
    have hV : HasDerivAt (fun s : ℝ => s • v') v' s := by
      simpa only [one_smul] using (hasDerivAt_id s).smul_const v'
    exact (((lanfordWeightedReturn_hasStrictFDerivAt_forward
      (h.guard _ (hLine s (abs_le.mpr hs)))).hasFDerivAt).comp_hasDerivAt s hC).sub hV
  have hErrNorm (s : ℝ) (hs : s∈Icc (-T) T) : ‖deriv f s‖≤η := by
    rw [(hDer s hs).deriv]
    exact h.direction_error _ (hLine s (abs_le.mpr hs))
  have hη : 0≤η := (norm_nonneg _).trans (hErrNorm 0 ⟨neg_nonpos.mpr hT,hT⟩)
  have hMean := Convex.norm_image_sub_le_of_norm_deriv_le (fun s hs => (hDer s hs).differentiableAt)
    hErrNorm (convex_Icc (-T) T) (show (0:ℝ)∈Icc (-T) T from ⟨neg_nonpos.mpr hT,hT⟩) (abs_le.mp hx)
  have hLineBound : ‖lanfordWeightedReturn (c+x • v)-lanfordWeightedReturn c-x • v'‖≤T*η := by
    have hh : f x-f 0=lanfordWeightedReturn (c+x • v)-lanfordWeightedReturn c-x • v' := by
      simp only [f,zero_smul,add_zero,sub_zero]
      abel
    rw [hh,sub_zero,Real.norm_eq_abs] at hMean
    exact hMean.trans ((mul_le_mul_of_nonneg_left hx hη).trans_eq (mul_comm _ _))
  have hSum := norm_add_le (lanfordWeightedReturn u-lanfordWeightedReturn (c+x • v))
    (lanfordWeightedReturn (c+x • v)-lanfordWeightedReturn c-x • v'+(lanfordWeightedReturn c-c'))
  have hT₁ : lanfordWeightedReturn u-lanfordWeightedReturn (c+x • v)+
      (lanfordWeightedReturn (c+x • v)-lanfordWeightedReturn c-x • v'+(lanfordWeightedReturn c-c')) =
      lanfordWeightedReturn u-(c'+x • v') := by abel
  rw [hT₁] at hSum
  have hRest := norm_add_le (lanfordWeightedReturn (c+x • v)-lanfordWeightedReturn c-x • v')
    (lanfordWeightedReturn c-c')
  have hCompare' := hCompare.trans (mul_le_mul_of_nonneg_left hu h.nonneg)
  exact hSum.trans (by linarith only [hRest,hLineBound,h.center_error,h.budget,hCompare'])

/-- Every intermediate return is certified uniformly across the same
one-dimensional parameter segment. -/
structure LanfordAffineTube (Ψ : ℝ→WienerCoeffs) (c v : ℕ→WienerCoeffs) (T : ℝ)
    (e : ℕ→ℝ) (N : ℕ) : Prop where
  seed : ∀ x, |x|≤T → ‖Ψ x-(c 0+x • v 0)‖≤e 0
  step : ∀ j<N, ∃ r L ε η, LanfordAffineStep (c j) (v j) (c (j+1)) (v (j+1)) T r (e j) (e (j+1)) L ε η

theorem LanfordAffineTube.error {Ψ c v T e N} (h : LanfordAffineTube Ψ c v T e N)
    {x : ℝ} (hx : |x|≤T) :
    ∀ j≤N, ‖(lanfordWeightedReturn^[j]) (Ψ x)-(c j+x • v j)‖≤e j := by
  intro j
  induction j with
  | zero => exact fun _ => by simpa only [iterate_zero_apply] using h.seed x hx
  | succ j ih =>
    intro hj
    obtain ⟨_,_,_,_,hStep⟩ := h.step j (Nat.lt_of_succ_le hj)
    rw [iterate_succ_apply']
    exact hStep.map_ball hx (ih (Nat.le_of_succ_le hj))

namespace LanfordGrid

/-- Integer directional error relative to the next proposed direction. -/
def ForwardGridTube.directionError (t : ForwardGridTube) (v v' : Row) : ℤ :=
  ((t.tangent v).add (Ball.exact (scaleRaw (-1) v'))).weightedSize

theorem ForwardGridTube.directionError_sound {t : ForwardGridTube} {p : WienerCoeffs}
    (hp : t.Contains p) (h : t.Guards) (v v' : Row) :
    ‖fderiv ℝ lanfordWeightedReturn p (lanfordWeight (coeffs v unit))-lanfordWeight (coeffs v' unit)‖≤
      (t.directionError v v':ℝ)/(unit:ℝ) := by
  have he : coeffs (scaleRaw (-1) v') unit= -(coeffs v' unit) := by
    apply lp.ext
    funext n
    rw [lp.coeFn_neg,Pi.neg_apply,coeffs_apply,coeffs_apply,getD_scaleRaw,Int.cast_mul]
    simp only [Int.cast_neg,Int.cast_one,neg_mul,neg_div,one_mul]
  have hh := Ball.exact_sound (scaleRaw (-1) v')
  rw [he] at hh
  have hT := Ball.add_sound (t.tangent_sound hp h v) hh
  have hN := Ball.weightedSize_sound hT
  simp only [←sub_eq_add_neg] at hN
  rw [lanfordWeight_sub_for_modulus] at hN
  rw [lanfordWeightedReturn_fderiv_apply_forward (t.domain hp h),lanford_unweight_weight]
  exact hN

/-- Integer-scale premises for a checked affine step. The slope can
come from the old fixed-point neighborhood or from an exterior tube. -/
theorem ForwardGridTube.affineStep_of_grid {t : ForwardGridTube} {w v v' : Row}
    {n : ℕ} {m L e e' : ℤ} (hm : 0 < m) (hL : 0 ≤ L) (hGuard : t.Guards)
    (hOp : ∀ q, t.Contains q → ‖fderiv ℝ lanfordWeightedReturn q‖≤(L:ℝ))
    (hPoint : Point.StepCheck n t.coeff w)
    (hWide : (Ball.exact v).weightedSize + m*e ≤ m*t.error)
    (hBudget : m*(L*e+10*(Point.value n t.coeff).radius)+t.directionError v v' ≤ m*e') :
    LanfordAffineStep t.center (Point.weightedRow v) (Point.weightedRow w) (Point.weightedRow v')
      (1/(m:ℝ)) ((t.error:ℝ)/(unit:ℝ)) ((e:ℝ)/(unit:ℝ)) ((e':ℝ)/(unit:ℝ))
      (L:ℝ) (10*((Point.value n t.coeff).radius:ℝ)/(unit:ℝ))
        ((t.directionError v v':ℝ)/(unit:ℝ)) := by
  have hContain (q : WienerCoeffs) (hq : q ∈ Metric.closedBall t.center ((t.error:ℝ)/(unit:ℝ))) :
      t.Contains q := by simpa only [ForwardGridTube.Contains,Metric.mem_closedBall,dist_eq_norm] using hq
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  refine ⟨fun q hq => t.domain (hContain q hq) hGuard,
    fun q hq => hOp q (hContain q hq),
    fun q hq => t.directionError_sound (hContain q hq) hGuard v v',
    hPoint.residual_to n,?_,?_,by exact_mod_cast hL⟩
  · have hv := Ball.weightedSize_sound (Ball.exact_sound v)
    change ‖Point.weightedRow v‖≤((Ball.exact v).weightedSize:ℝ)/(unit:ℝ) at hv
    have hMult : 0 ≤ 1/(m:ℝ) := by positivity
    apply (add_le_add (mul_le_mul_of_nonneg_left hv hMult) (le_rfl : (e:ℝ)/(unit:ℝ)≤_)).trans
    have hh : ((Ball.exact v).weightedSize:ℝ)+(m:ℝ)*(e:ℝ)≤(m:ℝ)*(t.error:ℝ) := by exact_mod_cast hWide
    have hp := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hh hmR.le) unitR_pos.le
    have hh' : (((Ball.exact v).weightedSize:ℝ)+(m:ℝ)*(e:ℝ))/(m:ℝ)/(unit:ℝ) =
        (1/(m:ℝ))*(((Ball.exact v).weightedSize:ℝ)/(unit:ℝ))+(e:ℝ)/(unit:ℝ) := by
      field_simp [hmR.ne',unitR_pos.ne']
    have hr : (m:ℝ)*(t.error:ℝ)/(m:ℝ)/(unit:ℝ)=(t.error:ℝ)/(unit:ℝ) := by field_simp [hmR.ne',unitR_pos.ne']
    rwa [hh',hr] at hp
  · have hh : (m:ℝ)*((L:ℝ)*(e:ℝ)+10*((Point.value n t.coeff).radius:ℝ))+(t.directionError v v':ℝ)
        ≤(m:ℝ)*(e':ℝ) := by exact_mod_cast hBudget
    have hp := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hh hmR.le) unitR_pos.le
    have hl : ((m:ℝ)*((L:ℝ)*(e:ℝ)+10*((Point.value n t.coeff).radius:ℝ))+(t.directionError v v':ℝ))/
        (m:ℝ)/(unit:ℝ)=
        (L:ℝ)*((e:ℝ)/(unit:ℝ))+10*((Point.value n t.coeff).radius:ℝ)/(unit:ℝ)+
          1/(m:ℝ)*((t.directionError v v':ℝ)/(unit:ℝ)) := by
      field_simp [hmR.ne',unitR_pos.ne']
    have hr : (m:ℝ)*(e':ℝ)/(m:ℝ)/(unit:ℝ)=(e':ℝ)/(unit:ℝ) := by field_simp [hmR.ne',unitR_pos.ne']
    rwa [hl,hr] at hp


end LanfordGrid

#print axioms LanfordAffineStep.map_ball
#print axioms LanfordAffineTube.error
#print axioms LanfordGrid.ForwardGridTube.directionError_sound
#print axioms LanfordGrid.ForwardGridTube.affineStep_of_grid

end
end FeigenbaumTangency
