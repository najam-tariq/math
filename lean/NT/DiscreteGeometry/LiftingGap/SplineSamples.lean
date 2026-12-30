import NT.DiscreteGeometry.LiftingGap.Lift

namespace CohnElkies
open Filter Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 650000

def qFour (y : ℝ) : ℝ := if 0 ≤ y then y*(y^2-1)/6 else 0
def qSix (y : ℝ) : ℝ := if 0 ≤ y then y*(y^2-1)*(y^2-4)/120 else 0

/-- The finite spline formulas after discarding identically zero terms on
the nonnegative half line. -/
def splineSpace (x : ℝ) : ℝ :=
  (3/2)*(qFour (2-|x|)-4*qFour (1-|x|)) -
    (qSix (3-|x|)-6*qSix (2-|x|)+15*qSix (1-|x|))

def poly0 (x : ℝ) : ℝ := 1/2-5*x/12-x^2/4+x^3/3-x^4/4+x^5/12
def poly1 (x : ℝ) : ℝ := (2-x)^2*(x-1)^2*(3-x)/24
def poly2 (x : ℝ) : ℝ := -((3-x)*((3-x)^2-1)*((3-x)^2-4)/120)

theorem qFour_eq_zero {x : ℝ} (hx : x ≤ 0) : qFour x=0 := by
  rcases lt_or_eq_of_le hx with hh|rfl
  · simp [qFour,not_le.2 hh]
  · norm_num [qFour]

theorem qSix_eq_zero {x : ℝ} (hx : x ≤ 0) : qSix x=0 := by
  rcases lt_or_eq_of_le hx with hh|rfl
  · simp [qSix,not_le.2 hh]
  · norm_num [qSix]

theorem spline_inner {x : ℝ} (hx : |x| ≤ 1) : splineSpace x=poly0 |x| := by
  unfold splineSpace qFour qSix poly0
  rw [if_pos (by linarith : 0 ≤ 2-|x|),if_pos (by linarith : 0 ≤ 1-|x|),
    if_pos (by linarith : 0 ≤ 3-|x|),if_pos (by linarith : 0 ≤ 2-|x|),
    if_pos (by linarith : 0 ≤ 1-|x|)]
  ring

theorem spline_middle {x : ℝ} (h1 : 1 ≤ |x|) (h2 : |x| ≤ 2) :
    splineSpace x=poly1 |x| := by
  unfold splineSpace
  rw [qFour_eq_zero (by linarith : 1-|x| ≤ 0),qSix_eq_zero (by linarith : 1-|x| ≤ 0)]
  unfold qFour qSix poly1
  rw [if_pos (by linarith : 0 ≤ 2-|x|),if_pos (by linarith : 0 ≤ 3-|x|),
    if_pos (by linarith : 0 ≤ 2-|x|)]
  ring

theorem spline_outer {x : ℝ} (h2 : 2 ≤ |x|) (h3 : |x| ≤ 3) :
    splineSpace x=poly2 |x| := by
  unfold splineSpace
  rw [qFour_eq_zero (by linarith : 2-|x| ≤ 0),qFour_eq_zero (by linarith : 1-|x| ≤ 0),
    qSix_eq_zero (by linarith : 2-|x| ≤ 0),qSix_eq_zero (by linarith : 1-|x| ≤ 0)]
  unfold qSix poly2
  rw [if_pos (by linarith : 0 ≤ 3-|x|)]
  ring

theorem spline_beyond {x : ℝ} (hx : 3 ≤ |x|) : splineSpace x=0 := by
  unfold splineSpace
  rw [qFour_eq_zero (by linarith : 2-|x| ≤ 0),qFour_eq_zero (by linarith : 1-|x| ≤ 0),
    qSix_eq_zero (by linarith : 3-|x| ≤ 0),qSix_eq_zero (by linarith : 2-|x| ≤ 0),
    qSix_eq_zero (by linarith : 1-|x| ≤ 0)]
  ring

theorem local_slope {g p : ℝ → ℝ} {n : ℤ} {a : ℝ}
    (he : ∀ᶠ r : ℝ in 𝓝[>] 0, g ((n:ℝ)+r)=p ((n:ℝ)+r))
    (h0 : g n=p n) (hp : HasDerivAt p a (n:ℝ)) : rightSlopeAt g n a := by
  apply Tendsto.congr' _ (hp.tendsto_slope_zero_right (𝕜 := ℝ))
  filter_upwards [he] with r hr
  rw [hr,h0,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem slope_sub {g p : ℝ → ℝ} {n : ℤ} {a d : ℝ}
    (hg : rightSlopeAt g n a) (hp : rightSlopeAt p n d) :
    rightSlopeAt (fun x => g x-p x) n (a-d) := by
  unfold rightSlopeAt at *
  convert hg.sub hp using 1
  funext r
  ring

theorem slope_add {g p : ℝ → ℝ} {n : ℤ} {a d : ℝ}
    (hg : rightSlopeAt g n a) (hp : rightSlopeAt p n d) :
    rightSlopeAt (fun x => g x+p x) n (a+d) := by
  unfold rightSlopeAt at *
  convert hg.add hp using 1
  funext r
  ring

theorem slope_smul {g : ℝ → ℝ} {n : ℤ} {a c : ℝ}
    (hg : rightSlopeAt g n a) : rightSlopeAt (fun x => c*g x) n (c*a) := by
  unfold rightSlopeAt at *
  convert hg.const_mul c using 1
  funext r
  ring

theorem sinc_slope_int {n : ℤ} (hn : n≠0) : HasDerivAt squaredSinc 0 (n:ℝ) := by
  have hnR : (n:ℝ)≠0 := by exact_mod_cast hn
  have hπ : Real.pi*(n:ℝ)≠0 := mul_ne_zero Real.pi_pos.ne' hnR
  let f (x : ℝ) := Real.sin (Real.pi*x)/(Real.pi*x)
  have hf := (hasDerivAt_id (n:ℝ)).const_mul Real.pi
  have hd := hf.sin.div hf hπ
  have hz : f n=0 := by
    unfold f
    rw [mul_comm Real.pi (n:ℝ),Real.sin_int_mul_pi,zero_div]
  obtain ⟨d,hd'⟩ : ∃ d : ℝ, HasDerivAt f d (n:ℝ) := ⟨_,hd⟩
  have hs := hd'.pow 2
  have hs' : HasDerivAt (fun x => f x^2) 0 (n:ℝ) := by simpa [hz] using hs
  refine hs'.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_ne.mem_nhds hnR : ∀ᶠ x : ℝ in 𝓝 (n:ℝ), x≠0)] with x hx
  simp only [squaredSinc,f,Real.sinc_of_ne_zero (mul_ne_zero Real.pi_pos.ne' hx)]

theorem transform_slope_int {n : ℤ} (hn : n≠0) :
    HasDerivAt splineTransform 0 (n:ℝ) := by
  have hS := sinc_slope_int hn
  have hz : squaredSinc n=0 := by
    have hnR : (n:ℝ)≠0 := by exact_mod_cast hn
    unfold squaredSinc
    rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_pos.ne' hnR),mul_comm Real.pi (n:ℝ),
      Real.sin_int_mul_pi]
    norm_num
  have hsc := ((hasDerivAt_id (n:ℝ)).const_mul Real.pi).pow 2
  have hw := (((hsc.const_mul (2/3)).const_add 1).const_mul (3/2)).mul (hS.pow 2)
  have hv := ((hsc.const_add 1).add ((hsc.pow 2).const_mul (8/15))).mul (hS.pow 3)
  have h := hw.sub hv
  simpa [splineTransform,scale,hz,Pi.add_apply,Pi.mul_apply,Pi.sub_apply] using h

theorem small_right (R : ℝ) (hR : 0<R) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, r∈Ioo (0:ℝ) R :=
  inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR))

theorem tent_slope_int {n : ℤ} (hn : n≠0) :
    rightSlopeAt tent n (if n=(-1:ℤ) then 1 else 0) := by
  by_cases h : n=(-1:ℤ)
  · subst n
    rw [if_pos rfl]
    refine local_slope (p := fun t : ℝ => t+1) ?_ (by norm_num [tent]) ?_
    · filter_upwards [small_right 1 (by norm_num)] with r hr
      norm_num only [Int.cast_neg,Int.cast_one]
      unfold tent
      rw [abs_of_nonpos (show -1+r ≤ 0 by linarith [hr.2]),max_eq_left (by linarith [hr.1])]
      ring
    · exact (hasDerivAt_id _).add_const _
  · rw [if_neg h]
    refine local_slope (p := fun _ : ℝ => 0) ?_ ?_ (hasDerivAt_const _ _)
    · filter_upwards [small_right 1 (by norm_num)] with r hr
      have hI : (n:ℝ)≤ -2 ∨ 1≤ (n:ℝ) := by
        have hh : n≤ -2 ∨ 1≤n := by omega
        exact_mod_cast hh
      rcases hI with hI|hI
      · unfold tent
        rw [abs_of_nonpos (show (n:ℝ)+r ≤ 0 by linarith [hr.2]),max_eq_right (by linarith [hr.2])]
      · unfold tent
        rw [abs_of_nonneg (show 0 ≤ (n:ℝ)+r by linarith [hr.1]),max_eq_right (by linarith [hr.1])]
    · have hV : (1:ℝ) ≤ |(n:ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hn
      exact max_eq_right (sub_nonpos.2 hV)

theorem poly0_hasDerivAt (x : ℝ) :
    HasDerivAt poly0 (-5/12 - x/2 + x^2 - x^3 + 5*x^4/12) x := by
  have h := hasDerivAt_id x
  have hP := (((((h.const_mul (5/12:ℝ)).const_sub (1/2:ℝ)).sub ((h.pow 2).div_const 4)).add
      ((h.pow 3).div_const 3)).sub ((h.pow 4).div_const 4)).add ((h.pow 5).div_const 12)
  convert hP using 1
  · funext y; simp [poly0,Pi.sub_apply,Pi.add_apply]; ring
  · simp; ring

theorem poly1_hasDerivAt (x : ℝ) :
    HasDerivAt poly1
      ((-(2*(2-x))*(x-1)^2*(3-x)+(2-x)^2*(2*(x-1))*(3-x)-(2-x)^2*(x-1)^2)/24) x := by
  have h := hasDerivAt_id x
  have hP := ((((h.const_sub 2).pow 2).mul ((h.sub_const 1).pow 2)).mul (h.const_sub 3)).div_const 24
  convert hP using 1
  simp
  ring

theorem poly2_hasDerivAt (x : ℝ) :
    HasDerivAt poly2 ((5*(3-x)^4-15*(3-x)^2+4)/120) x := by
  have h := (hasDerivAt_id x).const_sub 3
  have hP := (((h.pow 5).sub ((h.pow 3).const_mul 5)).add (h.const_mul 4)).div_const 120
  have he (t : ℝ) : poly2 t = -((3-t)^5-5*(3-t)^3+4*(3-t))/120 := by
    unfold poly2
    ring
  have hh := hP.neg
  convert hh using 1
  · funext y; simp [he,Pi.add_apply,Pi.sub_apply]; ring
  · simp; ring

def splineSlope (n : ℤ) : ℝ :=
  if n=(-3:ℤ) then -1/30 else if n=(-1:ℤ) then 1/2 else if n=2 then -1/20 else 0

theorem spline_right_slope {n : ℤ} (hn : n≠0) :
    rightSlopeAt splineSpace n (splineSlope n) := by
  have hE : n≤ -4 ∨ n=(-3:ℤ) ∨ n=(-2:ℤ) ∨ n=(-1:ℤ) ∨ n=1 ∨ n=2 ∨ 3≤n := by omega
  rcases hE with hE|rfl|rfl|rfl|rfl|rfl|hE
  · have hnR : (n:ℝ)≤ -4 := by exact_mod_cast hE
    have he : splineSlope n=0 := by
      simp [splineSlope,show n≠(-3:ℤ) by omega,show n≠(-1:ℤ) by omega,show n≠2 by omega]
    rw [he]
    apply local_slope (p := fun _ : ℝ => 0) _ _ (hasDerivAt_const _ _)
    · filter_upwards [small_right 1 (by norm_num)] with r hr
      exact spline_beyond (by rw [abs_of_nonpos (by linarith [hr.2])]; linarith [hr.2])
    · exact spline_beyond (by rw [abs_of_nonpos (by linarith)]; linarith)
  · norm_num [splineSlope]
    apply local_slope (p := fun x : ℝ => poly2 (-x)) _ _ _
    · filter_upwards [small_right 1 (by norm_num)] with r hr
      norm_num only [Int.cast_neg, Int.cast_ofNat]
      rw [spline_outer (by rw [abs_of_nonpos (by linarith [hr.2])]; linarith [hr.2])
        (by rw [abs_of_nonpos (by linarith [hr.2])]; linarith [hr.1]),
        abs_of_nonpos (by linarith [hr.2])]
    · rw [spline_beyond (by norm_num)]
      norm_num [poly2]
    · have hp : HasDerivAt poly2 (1/30) (-(fun x : ℝ => x) (-3)) := by
        have hd := poly2_hasDerivAt 3
        norm_num at hd ⊢
        exact hd
      have h := hp.comp (-3:ℝ) ((hasDerivAt_id (-3:ℝ)).neg)
      simpa [Function.comp_def] using h
  · norm_num [splineSlope]
    apply local_slope (p := fun x : ℝ => poly1 (-x)) _ _ _
    · filter_upwards [small_right 1 (by norm_num)] with r hr
      norm_num only [Int.cast_neg,Int.cast_ofNat]
      rw [spline_middle (by rw [abs_of_nonpos (by linarith [hr.2])]; linarith [hr.2])
        (by rw [abs_of_nonpos (by linarith [hr.2])]; linarith [hr.1]),
        abs_of_nonpos (by linarith [hr.2])]
    · rw [spline_middle (by norm_num) (by norm_num)]
      norm_num [poly1]
    · have hp : HasDerivAt poly1 (0) (-(fun x : ℝ => x) (-2)) := by
        have hd := poly1_hasDerivAt 2
        norm_num at hd ⊢
        exact hd
      have h := hp.comp (-2:ℝ) ((hasDerivAt_id (-2:ℝ)).neg)
      norm_num [Function.comp_def] at h ⊢
      exact h
  · norm_num [splineSlope]
    apply local_slope (p := fun x : ℝ => poly0 (-x)) _ _ _
    · filter_upwards [small_right 1 (by norm_num)] with r hr
      norm_num only [Int.cast_neg,Int.cast_one]
      rw [spline_inner (by rw [abs_of_nonpos (by linarith [hr.2])]; linarith [hr.1]),
        abs_of_nonpos (by linarith [hr.2])]
    · rw [spline_inner (by norm_num)]
      norm_num [poly0]
    · have hp : HasDerivAt poly0 (-1/2) (-(fun x : ℝ => x) (-1)) := by
        have hd := poly0_hasDerivAt 1
        norm_num at hd ⊢
        exact hd
      have h := hp.comp (-1:ℝ) ((hasDerivAt_id (-1:ℝ)).neg)
      norm_num [Function.comp_def] at h ⊢
      exact h
  · norm_num [splineSlope]
    apply local_slope (p := poly1) _ _ _
    · filter_upwards [small_right 1 (by norm_num)] with r hr
      norm_num only [Int.cast_one]
      rw [spline_middle (by rw [abs_of_nonneg (by linarith [hr.1])]; linarith [hr.1])
        (by rw [abs_of_nonneg (by linarith [hr.1])]; linarith [hr.2]),
        abs_of_nonneg (by linarith [hr.1])]
    · rw [spline_middle (by norm_num) (by norm_num)]; norm_num [poly1]
    · simpa using poly1_hasDerivAt 1
  · norm_num [splineSlope]
    apply local_slope (p := poly2) _ _ _
    · filter_upwards [small_right 1 (by norm_num)] with r hr
      norm_num only [Int.cast_ofNat]
      rw [spline_outer (by rw [abs_of_nonneg (by linarith [hr.1])]; linarith [hr.1])
        (by rw [abs_of_nonneg (by linarith [hr.1])]; linarith [hr.2]),
        abs_of_nonneg (by linarith [hr.1])]
    · rw [spline_outer (by norm_num) (by norm_num)]; norm_num [poly2]
    · have h := poly2_hasDerivAt 2
      norm_num at h ⊢
      exact h
  · have hnR : (3:ℝ)≤ (n:ℝ) := by exact_mod_cast hE
    have he : splineSlope n=0 := by
      simp [splineSlope,show n≠(-3:ℤ) by omega,show n≠(-1:ℤ) by omega,show n≠2 by omega]
    rw [he]
    apply local_slope (p := fun _ : ℝ => 0) _ _ (hasDerivAt_const _ _)
    · filter_upwards [small_right 1 (by norm_num)] with r hr
      exact spline_beyond (by rw [abs_of_nonneg (by linarith [hr.1])]; linarith [hr.1])
    · exact spline_beyond (by rw [abs_of_nonneg (by linarith)]; linarith)

def draftFunction (c x : ℝ) : ℝ :=
  (c*squaredSinc x+splineTransform x)-(c*tent x+splineSpace x)

def draftSlopes (c : ℝ) (n : ℤ) : ℝ :=
  -(c*(if n=(-1:ℤ) then 1 else 0)+splineSlope n)

theorem draftFunction_slopes (c : ℝ) {n : ℤ} (hn : n≠0) :
    rightSlopeAt (draftFunction c) n (draftSlopes c n) := by
  have hS := local_slope (Eventually.of_forall fun _ => rfl) rfl (sinc_slope_int hn)
  have hK := local_slope (Eventually.of_forall fun _ => rfl) rfl (transform_slope_int hn)
  have hh := slope_sub (slope_add (slope_smul (c := c) hS) hK)
    (slope_add (slope_smul (c := c) (tent_slope_int hn)) (spline_right_slope hn))
  simpa only [mul_zero,zero_add,zero_sub,draftSlopes,draftFunction] using hh

theorem draft_weighted_total (c : ℝ) :
    (∑' n : ℤ, (n:ℝ)*draftSlopes c n)=c+1/2 := by
  let f₁ (n : ℤ) : ℝ := if n=(-1:ℤ) then c+1/2 else 0
  let f₂ (n : ℤ) : ℝ := if n=2 then 1/10 else 0
  let f₃ (n : ℤ) : ℝ := if n=(-3:ℤ) then -1/10 else 0
  have h (n : ℤ) : (n:ℝ)*draftSlopes c n = (f₁+f₂) n+f₃ n := by
    by_cases h₁ : n=(-1:ℤ)
    · subst n; norm_num [draftSlopes,splineSlope,f₁,f₂,f₃,Pi.add_apply]
    · by_cases h₂ : n=2
      · subst n; norm_num [draftSlopes,splineSlope,f₁,f₂,f₃,Pi.add_apply]
      · by_cases h₃ : n=(-3:ℤ)
        · subst n; norm_num [draftSlopes,splineSlope,f₁,f₂,f₃,Pi.add_apply]
        · simp [draftSlopes,splineSlope,f₁,f₂,f₃,h₁,h₂,h₃]
  have hf₁ : HasSum f₁ (c+1/2) := hasSum_ite_eq _ _
  have hf₂ : HasSum f₂ (1/10) := hasSum_ite_eq _ _
  have hf₃ : HasSum f₃ (-1/10) := hasSum_ite_eq _ _
  simp_rw [h]
  have hh := ((hf₁.add hf₂).add hf₃).tsum_eq
  simp only [Pi.add_apply]
  rw [hh]
  ring

theorem draft_lift_zero_value {f : ℝ → ℝ} {b c : ℝ} (h : OptimalInput f b)
    (hL : draftFunction c=fun t => realTransform f t-f t) : f 0=c+1/2 := by
  rw [←draft_weighted_total c]
  exact (h.necessary_weighted_slopes hL (fun _ hn => draftFunction_slopes c hn)).2.symm

#print axioms draft_lift_zero_value

end
end CohnElkies
