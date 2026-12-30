import NT.Geometry.AsymptoticArea.Cutoff

open Real Set Filter MeasureTheory GromovVisual
open scoped Topology

namespace GromovArea
noncomputable section

theorem lc_convex : ConvexOn ℝ univ lc := by
  have D (x : ℝ) : HasDerivAt lc' (1/cosh x^2) x := by
    have h := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne'
    convert h using 1
    rw [← pow_two,← pow_two,cosh_sq_sub_sinh_sq]
  have hM : Monotone lc' := (strictMono_of_deriv_pos fun x => by
    rw [(D x).deriv]; positivity).monotone
  have hMd : Monotone (deriv lc) := by
    intro x y h
    rw [(lc_deriv x).deriv,(lc_deriv y).deriv]
    exact hM h
  exact MonotoneOn.convexOn_of_deriv convex_univ lc_cont.continuousOn
    (fun x _ => (lc_deriv x).differentiableAt.differentiableWithinAt) (hMd.monotoneOn _)

def meridInterp (u x y : ℝ) : ℝ := (1-u)*x+u*y

theorem interp_mem {u x y L U : ℝ} (hu : u∈Icc 0 1) (hx : x∈Icc L U) (hy : y∈Icc L U) :
    meridInterp u x y ∈ Icc L U := by
  exact (convex_Icc L U) hx hy (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel _ _)

theorem shell_interpolation {a R r₁ r₂ z₁ z₂ u : ℝ} (hu : u ∈ Icc 0 1)
    (h₁ : shell a r₁ z₁=lc R) (h₂ : shell a r₂ z₂=lc R) :
    shell a (meridInterp u r₁ r₂) (meridInterp u z₁ z₂) ≤ lc R := by
  have hL (x y : ℝ) :
      lc (meridInterp u x y) ≤ (1-u)*lc x+u*lc y :=
    lc_convex.2 (mem_univ x) (mem_univ y) (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel _ _)
  have hZ : meridInterp u z₁ z₂-a = meridInterp u (z₁-a) (z₂-a) := by unfold meridInterp; ring
  have h := add_le_add (hL r₁ r₂) (hL (z₁-a) (z₂-a))
  rw [shell] at h₁ h₂ ⊢
  rw [hZ]
  nlinarith only [h, congrArg ((1-u)*·) h₁,congrArg (u*·) h₂]

def circleAt (r z : ℝ) : Set Vec := {x | ∃ θ : ℝ, x=X r z θ}

def band (r₁ r₂ z₁ z₂ : ℝ) : Set Vec :=
  {x | ∃ u ∈ Icc (0:ℝ) 1, x ∈ circleAt (meridInterp u r₁ r₂) (meridInterp u z₁ z₂)}

def endpoints (r₁ r₂ z₁ z₂ : ℝ) : Set Vec :=
  {x | ∃ u ∈ ({0,1}:Set ℝ), x ∈ circleAt (meridInterp u r₁ r₂) (meridInterp u z₁ z₂)}

def closedBall (w : Vec) (R : ℝ) : Set Vec := {x ∈ H3 | -dot w x ≤ cosh R}
def sphere (w : Vec) (R : ℝ) : Set Vec := {x ∈ H3 | -dot w x = cosh R}

theorem endpoints_eq (r₁ r₂ z₁ z₂ : ℝ) :
    endpoints r₁ r₂ z₁ z₂ = circleAt r₁ z₁ ∪ circleAt r₂ z₂ := by
  ext x
  simp only [endpoints,mem_setOf_eq,Set.mem_insert_iff,Set.mem_singleton_iff,exists_eq_or_imp]
  simp [meridInterp]

theorem band_inside {a R r₁ r₂ z₁ z₂ : ℝ}
    (h₁ : shell a r₁ z₁=lc R) (h₂ : shell a r₂ z₂=lc R) :
    band r₁ r₂ z₁ z₂ ⊆ closedBall (X 0 a 0) R := by
  rintro x ⟨u,hu,θ,rfl⟩
  exact ⟨X_in_H3 _ _ _, ball_iff.mpr (shell_interpolation hu h₁ h₂)⟩

theorem exact_cut_circle {a b R : ℝ} {z : ℝ → ℝ} (C : Cut a b R z) :
    {x | ∃ r≥b, x∈circleAt r (z r)} ∩ sphere (X 0 a 0) R = circleAt C.r (z C.r) := by
  ext x
  constructor
  · rintro ⟨⟨r,hr,θ,rfl⟩,hs⟩
    have he := (C.boundary r hr).mp (sphere_iff.mp hs.2)
    subst r
    exact ⟨θ,rfl⟩
  · rintro ⟨θ,rfl⟩
    exact ⟨⟨C.r,C.admissible,θ,rfl⟩,X_in_H3 _ _ _,sphere_iff.mpr C.onSphere⟩

theorem zEnd_offset {a b r : ℝ} (hb : 0<b) (hr : b≤r) (up : Bool) :
    |zEnd a b up r-planeZ a up|=tail b r := by
  cases up <;> simp [zEnd,planeZ,abs_of_nonneg (tail_positive_at hb hr).le]

theorem cutoff_radius_near {a b R : ℝ} (up : Bool) (hb : 0<b)
    (C : Cut a b R (zEnd a b up)) (P : Cut a 0 R (fun _ => planeZ a up))
    (hR : 1≤R-2*a) : |C.r-P.r| ≤ 2*tail b C.r := by
  have he : lc C.r-lc P.r = lc (planeZ a up-a)-lc (zEnd a b up C.r-a) := by
    have h := C.onSphere
    have h' := P.onSphere
    unfold shell at h h'
    linarith only [h,h']
  apply (lc_lower _ _ (hR.trans C.lower) (hR.trans P.lower)).trans
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h := lc_lip (planeZ a up-a) (zEnd a b up C.r-a)
  rw [show planeZ a up-a-(zEnd a b up C.r-a)=-(zEnd a b up C.r-planeZ a up) by ring,
    abs_neg,zEnd_offset hb C.admissible up] at h
  exact h

theorem cutoff_tail {a b R K : ℝ} (hK : 0<K) {z : ℝ → ℝ}
    (C : Cut a b R z) (hR : b+1≤R-2*a)
    (h : ∀ r≥b+1, tail b r ≤ K*exp (-3*r)) :
    tail b C.r ≤ (K*exp (6*a))*exp (-3*R) := by
  apply (h _ (hR.trans C.lower)).trans
  rw [mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [C.lower])) hK.le

theorem cutoff_pair_near {a b₁ b₂ R : ℝ} (up : Bool) (h₁ : 0<b₁) (h₂ : 0<b₂)
    (C₁ : Cut a b₁ R (zEnd a b₁ up)) (C₂ : Cut a b₂ R (zEnd a b₂ up))
    (P : Cut a 0 R (fun _ => planeZ a up)) (hR : 1≤R-2*a) :
    |C₂.r-C₁.r| ≤ 2*(tail b₁ C₁.r+tail b₂ C₂.r) ∧
    |zEnd a b₂ up C₂.r-zEnd a b₁ up C₁.r| ≤ tail b₁ C₁.r+tail b₂ C₂.r := by
  have hX := cutoff_radius_near up h₁ C₁ P hR
  have hY := cutoff_radius_near up h₂ C₂ P hR
  have hZ := abs_sub_le C₂.r P.r C₁.r
  rw [abs_sub_comm P.r C₁.r] at hZ
  refine ⟨by linarith only [hX,hY,hZ],?_⟩
  have he := abs_sub_le (zEnd a b₂ up C₂.r) (planeZ a up) (zEnd a b₁ up C₁.r)
  rw [abs_sub_comm (planeZ a up),zEnd_offset h₁ C₁.admissible up,
    zEnd_offset h₂ C₂.admissible up] at he
  linarith only [he]

def bandIntegrand (r₁ r₂ z₁ z₂ u : ℝ) : ℝ :=
  let r := meridInterp u r₁ r₂
  sinh r*sqrt ((r₂-r₁)^2+(cosh r*(z₂-z₁))^2)

def bandArea (r₁ r₂ z₁ z₂ : ℝ) : ℝ := 2*π*(∫ u in (0:ℝ)..1, bandIntegrand r₁ r₂ z₁ z₂ u)

theorem cosh_le_exp {r : ℝ} (hr : 0 ≤ r) : cosh r ≤ exp r := by
  rw [cosh_eq]
  linarith only [exp_le_exp.mpr (show -r≤r by linarith)]

theorem sqrt_sum_sq_le (x y : ℝ) : sqrt (x^2+y^2) ≤ |x|+|y| := by
  rw [sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  nlinarith only [sq_abs x,sq_abs y,mul_nonneg (abs_nonneg x) (abs_nonneg y)]

theorem band_estimate {R r₁ r₂ z₁ z₂ : ℝ} (hr₁ : r₁ ∈ Icc 0 R) (hr₂ : r₂ ∈ Icc 0 R) :
    0 ≤ bandArea r₁ r₂ z₁ z₂ ∧ bandArea r₁ r₂ z₁ z₂ ≤
      2*π*(exp R*(|r₂-r₁|+exp R*|z₂-z₁|)) := by
  unfold bandArea
  let f := bandIntegrand r₁ r₂ z₁ z₂
  have hC : Continuous f := by unfold f bandIntegrand meridInterp; fun_prop
  have hb (u : ℝ) (hu : u∈Icc (0:ℝ) 1) :
      0≤f u ∧ f u ≤ exp R*(|r₂-r₁|+exp R*|z₂-z₁|) := by
    have hr := interp_mem hu hr₁ hr₂
    have hs := (sinh_nonneg_iff.mpr hr.1)
    have hc := (cosh_le_exp hr.1).trans (exp_le_exp.mpr hr.2)
    refine ⟨mul_nonneg hs (sqrt_nonneg _),?_⟩
    apply mul_le_mul ((sinh_lt_cosh _).le.trans hc) _ (sqrt_nonneg _) (exp_pos _).le
    apply (sqrt_sum_sq_le _ _).trans
    rw [abs_mul,abs_of_pos (cosh_pos _)]
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
  constructor
  · apply mul_nonneg (by positivity)
    exact intervalIntegral.integral_nonneg (by norm_num) fun u hu => (hb u hu).1
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    have H := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1)
      (hC.intervalIntegrable (μ := volume) _ _) (continuous_const.intervalIntegrable (μ := volume) _ _)
      (fun u hu => (hb u hu).2)
    simpa only [intervalIntegral.integral_const,sub_zero,one_smul] using H

#print axioms cutoff_pair_near
#print axioms band_inside
#print axioms band_estimate

end
end GromovArea
