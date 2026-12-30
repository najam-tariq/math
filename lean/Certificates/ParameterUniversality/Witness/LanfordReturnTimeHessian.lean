import Witness.LanfordUniformTimeJet
import Witness.LanfordRealReturn
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

private def dT (H : ℝ×ℝ → ℝ) := planePartial (1,0) H
private def dX (H : ℝ×ℝ → ℝ) := planePartial (0,1) H

private theorem deriv_time_partial {H : ℝ×ℝ→ℝ} (hH : ContDiff ℝ shapeSmoothOrder H) (t x : ℝ) :
    deriv (fun s => H (s,x)) t = dT H (t,x) := by
  simpa only [iteratedDeriv_one,iterate_one,dT,timeDirection] using
    timeSlice_iteratedDeriv_eq_planePartial hH 1 t x

private theorem deriv_space_partial {H : ℝ×ℝ→ℝ} (hH : ContDiff ℝ shapeSmoothOrder H) (t x : ℝ) :
    deriv (fun y => H (t,y)) x = dX H (t,x) := by
  simpa only [iteratedDeriv_one,iterate_one,dX] using
    spaceSlice_iteratedDeriv_eq_planePartial hH 1 t x

private theorem joint_moving_hasDerivAt {H : ℝ×ℝ→ℝ} {X : ℝ→ℝ} {t v : ℝ}
    (hH : ContDiff ℝ shapeSmoothOrder H) (hX : HasDerivAt X v t) :
    HasDerivAt (fun s => H (s,X s)) (dT H (t,X t)+dX H (t,X t)*v) t := by
  have h := (hH.differentiable (by simp [shapeSmoothOrder]) (t,X t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk hX)
  have he : ((1:ℝ),v)=(1,0)+v • (((0:ℝ),(1:ℝ))) := by ext <;> simp
  rw [he,map_add,map_smul] at h
  simpa only [id_eq,dT,dX,planePartial,smul_eq_mul,mul_comm] using h

/-- Nonstationary moving evaluation, with the two mixed terms identified.
The one-return Hessian uses exactly these terms at its two evaluations. -/
private theorem joint_moving_second {H : ℝ×ℝ→ℝ} {X : ℝ→ℝ}
    (hH : ContDiff ℝ shapeSmoothOrder H) (hX : ContDiff ℝ shapeSmoothOrder X) (t : ℝ) :
    let z := (t,X t)
    let v := deriv X t
    let a := deriv (deriv X) t
    deriv (deriv (fun s => H (s,X s))) t =
      dT (dT H) z + 2*dX (dT H) z*v + dX (dX H) z*v^2 + dX H z*a := by
  intro z v a
  have hX' := (contDiff_infty_iff_deriv.mp hX).2
  have hhX (s : ℝ) : HasDerivAt X (deriv X s) s :=
    (hX.differentiable (by simp [shapeSmoothOrder]) s).hasDerivAt
  have he : deriv (fun s => H (s,X s)) =
      fun s => dT H (s,X s)+dX H (s,X s)*deriv X s :=
    funext fun s => (joint_moving_hasDerivAt hH (hhX s)).deriv
  have hT := joint_moving_hasDerivAt (planePartial_smooth hH (1,0)) (hhX t)
  have hS := joint_moving_hasDerivAt (planePartial_smooth hH (0,1)) (hhX t)
  have hV := (hX'.differentiable (by simp) t).hasDerivAt
  have hCalc : HasDerivAt (fun s => dT H (s,X s)+dX H (s,X s)*deriv X s)
    ((dT (dT H) z+dX (dT H) z*v)+((dT (dX H) z+dX (dX H) z*v)*v+dX H z*a)) t :=
    hT.add (hS.mul hV)
  rw [he,hCalc.deriv]
  have hsym : dT (dX H) z=dX (dT H) z :=
    congrFun (planePartial_commute hH (1,0) (0,1)) z
  change dT (dT H) z+dX (dT H) z*v+
    ((dT (dX H) z+dX (dX H) z*v)*v+dX H z*a)=_
  rw [hsym]
  ring

private theorem joint_moving_second_slices {H : ℝ×ℝ→ℝ} {X : ℝ→ℝ}
    (hH : ContDiff ℝ shapeSmoothOrder H) (hX : ContDiff ℝ shapeSmoothOrder X) (t : ℝ) :
    let f := fun x => H (t,x)
    let h := fun x => deriv (fun s => H (s,x)) t
    let g := fun x => deriv (deriv (fun s => H (s,x))) t
    let y := X t
    let v := deriv X t
    let a := deriv (deriv X) t
    deriv (deriv (fun s => H (s,X s))) t =
      g y+2*deriv h y*v+deriv (deriv f) y*v^2+deriv f y*a := by
  intro f h g y v a
  rw [joint_moving_second hH hX t]
  have hG : g y=dT (dT H) (t,y) := by
    change deriv (deriv (fun s => H (s,y))) t=_
    rw [show deriv (fun s => H (s,y))=fun s => dT H (s,y) from
      funext fun s => deriv_time_partial hH s y]
    exact deriv_time_partial (planePartial_smooth hH (1,0)) t y
  have hh : deriv h y=dX (dT H) (t,y) := by
    change deriv (fun x => deriv (fun s => H (s,x)) t) y=_
    rw [show (fun x => deriv (fun s => H (s,x)) t) = fun x => dT H (t,x) from
      funext fun x => deriv_time_partial hH t x]
    exact deriv_space_partial (planePartial_smooth hH (1,0)) t y
  have hf : deriv f y=dX H (t,y) := deriv_space_partial hH t y
  have hf' : deriv (deriv f) y=dX (dX H) (t,y) := by
    rw [show deriv f=fun x => dX H (t,x) from
      funext fun x => deriv_space_partial hH t x]
    exact deriv_space_partial (planePartial_smooth hH (0,1)) t y
  rw [hG,hh,hf',hf]

/-- The part of the return's second time variation quadratic in the
first direction; the separately transported acceleration is linear. -/
def normalizedRealReturnCurvature (F h : ℝ → ℝ) (x : ℝ) : ℝ :=
  let s := F 1
  let u := s*x
  let v := F u
  let p := h 1*x
  let q := h u+deriv F u*p
  let z := 2*deriv h u*p+deriv (deriv F) u*p^2
  (2*deriv h v*q+deriv (deriv F) v*q^2+deriv F v*z-
    2*normalizedRealReturnTangent F h x*h 1)/s

private theorem second_deriv_mul_at {f g : ℝ→ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ shapeSmoothOrder f t) (hg : ContDiffAt ℝ shapeSmoothOrder g t) :
    deriv (deriv (fun s => f s*g s)) t =
      deriv (deriv f) t*g t+2*deriv f t*deriv g t+f t*deriv (deriv g) t := by
  have deriv_smooth (j : ℝ → ℝ) (hj : ContDiffAt ℝ shapeSmoothOrder j t) :
      DifferentiableAt ℝ (deriv j) t := by
    have hd : ContDiffAt ℝ 1 (fun y => fderiv ℝ j y) t :=
      hj.fderiv_right (show (1:WithTop ℕ∞)+1≤ shapeSmoothOrder from WithTop.coe_le_coe.mpr le_top)
    have he := (ContinuousLinearMap.apply ℝ ℝ (1:ℝ)).contDiff.contDiffAt.comp t hd
    simpa only [Function.comp_def,ContinuousLinearMap.apply_apply,fderiv_apply_one_eq_deriv] using
      he.differentiableAt one_ne_zero
  have hF := deriv_smooth f hf
  have hG := deriv_smooth g hg
  have hLe : (1:WithTop ℕ∞)≤ shapeSmoothOrder := WithTop.coe_le_coe.mpr le_top
  have hFe := (hf.of_le hLe).eventually (by simp)
  have hGe := (hg.of_le hLe).eventually (by simp)
  have hEq : deriv (fun s => f s*g s) =ᶠ[𝓝 t] fun s => deriv f s*g s+f s*deriv g s := by
    filter_upwards [hFe,hGe] with s hs hs'
    exact (hs.differentiableAt one_ne_zero).hasDerivAt.mul
      ((hs'.differentiableAt one_ne_zero).hasDerivAt) |>.deriv
  have hCalc : HasDerivAt (fun y => deriv f y*g y+f y*deriv g y)
      ((deriv (deriv f) t*g t+deriv f t*deriv g t)+
        (deriv f t*deriv g t+f t*deriv (deriv g) t)) t :=
    (hF.hasDerivAt.mul (hg.differentiableAt (by simp [shapeSmoothOrder])).hasDerivAt).add
      ((hf.differentiableAt (by simp [shapeSmoothOrder])).hasDerivAt.mul hG.hasDerivAt)
  rw [hEq.deriv_eq,hCalc.deriv]
  ring

/-- The first time variation of the exact normalized real return
is its tangent at the actual time slice. -/
theorem normalizedRealReturn_first_time {H : ℝ×ℝ → ℝ}
    (hH : ContDiff ℝ shapeSmoothOrder H) (t x : ℝ) (hs : H (t,1)≠0) :
    let F := fun y => H (t,y)
    let h := fun y => deriv (fun s => H (s,y)) t
    deriv (fun s => normalizedRealReturn (fun y => H (s,y)) x) t =
      normalizedRealReturnTangent F h x := by
  intro F h
  let s := fun t' => H (t',1)
  let U := fun t' => s t'*x
  let V := fun t' => H (t',U t')
  let W := fun t' => H (t',V t')
  let R := fun t' => W t'/s t'
  have hS : ContDiff ℝ shapeSmoothOrder s := hH.comp (contDiff_id.prodMk contDiff_const)
  have hU : ContDiff ℝ shapeSmoothOrder U := hS.mul contDiff_const
  have hV : ContDiff ℝ shapeSmoothOrder V := hH.comp (contDiff_id.prodMk hU)
  have hW : ContDiff ℝ shapeSmoothOrder W := hH.comp (contDiff_id.prodMk hV)
  have hhU (τ : ℝ) : deriv U τ=deriv s τ*x :=
    (((hS.differentiable (by simp [shapeSmoothOrder]) τ).hasDerivAt).mul_const x).deriv
  have hVel (Y : ℝ→ℝ) (hY : ContDiff ℝ shapeSmoothOrder Y) :
      deriv (fun τ => H (τ,Y τ)) t = h (Y t)+deriv F (Y t)*deriv Y t := by
    have hh := (joint_moving_hasDerivAt hH
      (hY.differentiable (by simp [shapeSmoothOrder]) t).hasDerivAt).deriv
    rwa [←deriv_time_partial hH,←deriv_space_partial hH] at hh
  have hVelR : deriv R t=normalizedRealReturnTangent F h x := by
    have hD : HasDerivAt R ((deriv W t*s t-W t*deriv s t)/(s t)^2) t :=
      (hW.differentiable (by simp [shapeSmoothOrder]) t).hasDerivAt.div
        (hS.differentiable (by simp [shapeSmoothOrder]) t).hasDerivAt hs
    rw [hD.deriv]
    change (deriv W t*s t-W t*deriv s t)/(s t)^2=_
    rw [hVel V hV,hVel U hU,hhU,normalizedRealReturnTangent_apply]
    change ((h (F (F 1*x))+deriv F (F (F 1*x))*(h (F 1*x)+deriv F (F 1*x)*(h 1*x)))*F 1-
      W t*h 1)/(F 1)^2=_
    change F 1≠0 at hs
    have he : W t=F (F (F 1*x)) := rfl
    rw [he]
    unfold normalizedRealReturn
    field_simp
    ring
  exact hVelR

/-- Exact second time variation of a normalized real return at a
nonstationary time. No assumption of analytic time or zero velocity. -/
theorem normalizedRealReturn_second_time {H : ℝ×ℝ → ℝ}
    (hH : ContDiff ℝ shapeSmoothOrder H) (t x : ℝ) (hs : H (t,1)≠0) :
    let F := fun y => H (t,y)
    let h := fun y => deriv (fun s => H (s,y)) t
    let g := fun y => deriv (deriv (fun s => H (s,y))) t
    deriv (deriv (fun s => normalizedRealReturn (fun y => H (s,y)) x)) t =
      normalizedRealReturnTangent F g x+normalizedRealReturnCurvature F h x := by
  intro F h g
  let s := fun t' => H (t',1)
  let U := fun t' => s t'*x
  let V := fun t' => H (t',U t')
  let W := fun t' => H (t',V t')
  let R := fun t' => W t'/s t'
  have hS : ContDiff ℝ shapeSmoothOrder s := hH.comp (contDiff_id.prodMk contDiff_const)
  have hU : ContDiff ℝ shapeSmoothOrder U := hS.mul contDiff_const
  have hV : ContDiff ℝ shapeSmoothOrder V := hH.comp (contDiff_id.prodMk hU)
  have hW : ContDiff ℝ shapeSmoothOrder W := hH.comp (contDiff_id.prodMk hV)
  have hr : ContDiffAt ℝ shapeSmoothOrder R t := hW.contDiffAt.div hS.contDiffAt hs
  have hhU (τ : ℝ) : deriv U τ=deriv s τ*x :=
    (((hS.differentiable (by simp [shapeSmoothOrder]) τ).hasDerivAt).mul_const x).deriv
  have haccU : deriv (deriv U) t=g 1*x := by
    rw [show deriv U=fun τ => deriv s τ*x from funext hhU]
    exact ((((contDiff_infty_iff_deriv.mp hS).2.differentiable (by simp) t).hasDerivAt).mul_const x).deriv
  have hVel (Y : ℝ→ℝ) (hY : ContDiff ℝ shapeSmoothOrder Y) :
      deriv (fun τ => H (τ,Y τ)) t = h (Y t)+deriv F (Y t)*deriv Y t := by
    have hh := (joint_moving_hasDerivAt hH
      (hY.differentiable (by simp [shapeSmoothOrder]) t).hasDerivAt).deriv
    rwa [←deriv_time_partial hH,←deriv_space_partial hH] at hh
  have hVelR : deriv R t=normalizedRealReturnTangent F h x :=
    normalizedRealReturn_first_time hH t x hs
  have hEq : (fun τ => R τ*s τ) =ᶠ[𝓝 t] W := by
    filter_upwards [(hS.continuous.continuousAt : ContinuousAt s t).eventually_ne hs] with τ hτ
    exact div_mul_cancel₀ (W τ) hτ
  have hProd := second_deriv_mul_at hr hS.contDiffAt
  rw [hEq.deriv.deriv_eq] at hProd
  have hAccW := joint_moving_second_slices hH hV t
  have hAccV := joint_moving_second_slices hH hU t
  dsimp only at hAccW hAccV
  rw [hAccV,hVel U hU,hhU,haccU] at hAccW
  rw [hVelR] at hProd
  change deriv (deriv R) t = _
  rw [normalizedRealReturnTangent_apply,normalizedRealReturnCurvature]
  change F 1≠0 at hs
  have hp : deriv (deriv W) t=
      deriv (deriv R) t*F 1+2*normalizedRealReturnTangent F h x*h 1+normalizedRealReturn F x*g 1 := hProd
  change deriv (deriv W) t = g (F (F 1*x))+2*deriv h (F (F 1*x))*
      (h (F 1*x)+deriv F (F 1*x)*(h 1*x))+
      deriv (deriv F) (F (F 1*x))*(h (F 1*x)+deriv F (F 1*x)*(h 1*x))^2+
      deriv F (F (F 1*x))*(g (F 1*x)+2*deriv h (F 1*x)*(h 1*x)+
        deriv (deriv F) (F 1*x)*(h 1*x)^2+deriv F (F 1*x)*(g 1*x)) at hAccW
  field_simp
  linear_combination hAccW-hp

#print axioms normalizedRealReturn_first_time
#print axioms normalizedRealReturn_second_time

/-- Uniform curvature forcing on the real local chart. A first spatial
jet of the velocity suffices for this weak estimate. -/
theorem normalizedRealReturnCurvature_bound {F h : ℝ → ℝ} {M N : ℝ}
    (hM : 0≤M) (hN : 0≤N) (hs : (1:ℝ)/4≤|F 1|)
    (hMap : MapsTo F (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1))
    (hF₁ : ∀ x∈Icc (-1:ℝ) 1, |deriv F x|≤4)
    (hF₂ : ∀ x∈Icc (-1:ℝ) 1, |deriv (deriv F) x|≤M)
    (hh : FiniteJetBound 1 h (Icc (-1:ℝ) 1) N) :
    ∀ x∈Icc (-1:ℝ) 1, |normalizedRealReturnCurvature F h x|≤4*(218+29*M)*N^2 := by
  let I := Icc (-1:ℝ) 1
  have h1 : (1:ℝ)∈I := by norm_num [I]
  have h₀ : 0 < |F 1| := lt_of_lt_of_le (by norm_num) hs
  have hScale : |F 1|≤1 := abs_le.mpr (hMap h1)
  have hv₀ (y : ℝ) (hy : y∈I) : |h y|≤N := by simpa only [iteratedDeriv_zero] using hh 0 (by norm_num) y hy
  have hv₁ (y : ℝ) (hy : y∈I) : |deriv h y|≤N := by simpa only [iteratedDeriv_one] using hh 1 le_rfl y hy
  intro x hx
  let u := F 1*x
  let v := F u
  let p := h 1*x
  let q := h u+deriv F u*p
  let z := 2*deriv h u*p+deriv (deriv F) u*p^2
  have hu : u∈I := by
    apply abs_le.mp
    change |F 1*x|≤1
    rw [abs_mul]
    exact mul_le_one₀ hScale (abs_nonneg _) (abs_le.mpr hx)
  have hv : v∈I := hMap hu
  have hp : |p|≤N := by
    change |h 1*x|≤N
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hx)).trans (hv₀ 1 h1)
  have hq : |q|≤5*N := by
    change |h u+deriv F u*p|≤_
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact (add_le_add (hv₀ u hu) (mul_le_mul (hF₁ u hu) hp (abs_nonneg _) (by norm_num))).trans_eq (by ring)
  have hp₂ : |p^2|≤N^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hp _
  have hq₂ : |q^2|≤(5*N)^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hq _
  have hz : |z|≤(2+M)*N^2 := by
    change |2*deriv h u*p+deriv (deriv F) u*p^2|≤_
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (add_le_add
      (mul_le_mul (mul_le_mul_of_nonneg_left (hv₁ u hu) (by norm_num)) hp (abs_nonneg _) (show 0≤2*N by positivity))
      (mul_le_mul (hF₂ u hu) hp₂ (abs_nonneg _) hM)).trans_eq (by ring)
  have hR : |normalizedRealReturn F x|≤4 := by
    change |F v/F 1|≤4
    rw [abs_div,div_le_iff₀ h₀]
    have hv' := abs_le.mpr (hMap hv)
    linarith only [hv',hs]
  have hT : |normalizedRealReturnTangent F h x|≤100*N := by
    have he : normalizedRealReturnTangent F h x =
        (h v+deriv F v*q-normalizedRealReturn F x*h 1)/F 1 := by
      rw [normalizedRealReturnTangent_apply]
      dsimp only [u,v,p,q]
      ring
    rw [he,abs_div,div_le_iff₀ h₀]
    refine (abs_sub _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    rw [abs_mul,abs_mul]
    have ha := add_le_add (add_le_add (hv₀ v hv) (mul_le_mul (hF₁ v hv) hq (abs_nonneg _) (by norm_num)))
      (mul_le_mul hR (hv₀ 1 h1) (abs_nonneg _) (by norm_num))
    have hb := mul_le_mul_of_nonneg_left hs (show 0≤100*N by positivity)
    linarith only [ha,hb]
  change |(2*deriv h v*q+deriv (deriv F) v*q^2+deriv F v*z-
    2*normalizedRealReturnTangent F h x*h 1)/F 1|≤_
  rw [abs_div,div_le_iff₀ h₀]
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have ha := mul_le_mul (mul_le_mul_of_nonneg_left (hv₁ v hv) (by norm_num)) hq
    (abs_nonneg _) (show 0≤2*N by positivity)
  have hb := mul_le_mul (hF₂ v hv) hq₂ (abs_nonneg _) hM
  have hc := mul_le_mul (hF₁ v hv) hz (abs_nonneg _) (by norm_num)
  have hd := mul_le_mul (mul_le_mul_of_nonneg_left hT (by norm_num)) (hv₀ 1 h1)
    (abs_nonneg _) (show 0≤2*(100*N) by positivity)
  have he := mul_le_mul_of_nonneg_left hs (show 0≤4*(218+29*M)*N^2 by positivity)
  nlinarith only [ha,hb,hc,hd,he]

#print axioms normalizedRealReturnCurvature_bound

end
end FeigenbaumTangency
