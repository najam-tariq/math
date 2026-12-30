import Witness.LanfordThirdJetPrincipal

namespace FeigenbaumTangency
open Set Function
noncomputable section

def realTangentRankOneShape (F : ℝ→ℝ) (x : ℝ) : ℝ :=
  (deriv F (F (F 1*x))*deriv F (F 1*x)*x-normalizedRealReturn F x+1)/F 1

private theorem realTangentRankOneShape_mem {F : ℝ→ℝ}
    (hF : ContDiff ℝ shapeSmoothOrder F) (he : Function.Even F) (hF0 : F 0=1) (hs : F 1≠0) :
    realTangentRankOneShape F ∈ oldSmoothEvenDirections := by
  let u := fun x : ℝ => F 1*x
  let v := F ∘ u
  have hu : ContDiff ℝ shapeSmoothOrder u := contDiff_const.mul contDiff_id
  have hv : ContDiff ℝ shapeSmoothOrder v := hF.comp hu
  have hd := (contDiff_infty_iff_deriv.mp hF).2
  have hR : ContDiff ℝ shapeSmoothOrder (normalizedRealReturn F) := (hF.comp hv).div_const _
  refine ⟨(((hd.comp hv).mul (hd.comp hu)).mul contDiff_id |>.sub hR |>.add contDiff_const).div_const _,?_,?_⟩
  · intro x
    unfold realTangentRankOneShape
    simp only [mul_neg,he (F 1*x),even_derivative_odd he (F 1*x),normalizedRealReturn_even he x]
    ring
  · unfold realTangentRankOneShape normalizedRealReturn
    simp only [mul_zero,hF0,div_self hs,zero_sub,neg_add_cancel,zero_div]

def realTangentRankOneOnDirections {F : ℝ→ℝ}
    (hF : ContDiff ℝ shapeSmoothOrder F) (he : Function.Even F) (hF0 : F 0=1) (hs : F 1≠0) :
    oldSmoothEvenDirections →ₗ[ℝ] oldSmoothEvenDirections where
  toFun h := h.val 1 • ⟨realTangentRankOneShape F,realTangentRankOneShape_mem hF he hF0 hs⟩
  map_add' f g := by change (f.val 1+g.val 1) • _ = _; rw [add_smul]
  map_smul' r f := by change (r*f.val 1) • _ = r • (f.val 1 • _); rw [mul_smul]

def realTangentWeakPrincipalOnDirections {F : ℝ→ℝ}
    (hF : ContDiff ℝ shapeSmoothOrder F) (he : Function.Even F) (hF0 : F 0=1) (hs : F 1≠0) :
    oldSmoothEvenDirections →ₗ[ℝ] oldSmoothEvenDirections :=
  normalizedRealTangentOnDirections hF he hF0 hs-realTangentRankOneOnDirections hF he hF0 hs

theorem realTangentWeakPrincipal_apply {F : ℝ→ℝ}
    (hF : ContDiff ℝ shapeSmoothOrder F) (he : Function.Even F) (hF0 : F 0=1) (hs : F 1≠0)
    (h : oldSmoothEvenDirections) (x : ℝ) :
    (realTangentWeakPrincipalOnDirections hF he hF0 hs h).val x=
      (h.val (F (F 1*x))-h.val 1+deriv F (F (F 1*x))*h.val (F 1*x))/F 1 := by
  change normalizedRealReturnTangent F h.val x-h.val 1*realTangentRankOneShape F x=_
  rw [normalizedRealReturnTangent_apply]
  dsimp only [realTangentRankOneShape]
  ring

/-- The rough principal part on continuous old-interval directions
already grows more slowly than the square of the expanding rate. -/
theorem realTangentWeakPrincipal_bound {F : ℝ→ℝ}
    (hF : ContDiff ℝ shapeSmoothOrder F) (he : Function.Even F) (hF0 : F 0=1)
    (hs : (389:ℝ)/1000≤|F 1|)
    (hU : MapsTo (fun x => F 1*x) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1))
    (hV : MapsTo (fun x => F (F 1*x)) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1))
    (hFd : ∀ x∈Icc (-1:ℝ) 1, |deriv F x|≤(38:ℝ)/10)
    (h : oldSmoothEvenDirections) :
    oldDirectionJetNorm 0 (realTangentWeakPrincipalOnDirections hF he hF0
      (abs_pos.mp (lt_of_lt_of_le (by norm_num) hs)) h)≤15*oldDirectionJetNorm 0 h := by
  let Q := realTangentWeakPrincipalOnDirections hF he hF0
      (abs_pos.mp (lt_of_lt_of_le (by norm_num) hs))
  let E := oldDirectionJetNorm 0 h
  have hE : 0≤E := oldDirectionJetNorm_nonneg _ _
  apply (oldRealFullJet_norm_iff 0 (Q h).val (Q h).property.1 (mul_nonneg (by norm_num) hE)).2
  intro j hj x hx
  have hj' : j=0 := Nat.eq_zero_of_le_zero hj
  have hh (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) : |h.val x|≤E := by
    simpa only [iteratedDeriv_zero] using oldDirectionJetNorm_bound 0 h 0 le_rfl x hx
  rw [hj',iteratedDeriv_zero,realTangentWeakPrincipal_apply,abs_div]
  have hS : 0 < |F 1| := lt_of_lt_of_le (by norm_num) hs
  apply (div_le_iff₀ hS).2
  calc
    _ ≤ |h.val (F (F 1*x))|+|h.val 1|+|deriv F (F (F 1*x))*h.val (F 1*x)| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
    _ ≤ E+E+((38:ℝ)/10)*E := by
      rw [abs_mul]
      exact add_le_add (add_le_add (hh _ (hV hx)) (hh 1 (by norm_num)))
        (mul_le_mul (hFd _ (hV hx)) (hh _ (hU hx)) (abs_nonneg _) (by norm_num))
    _ ≤ 15*E*|F 1| := by
      have ht := mul_le_mul_of_nonneg_left hs (show 0≤15*E by positivity)
      linarith only [ht,hE]

/-- On any bounded fifth-jet window with a uniform denominator margin, the
rank-one complement maps the weakest norm into fourth jets uniformly. -/
theorem realTangentRankOne_bound_of_fifth {B : ℝ} (hB : 0≤B) :
    ∃ C≥0, ∀ {F : ℝ→ℝ} (hF : ContDiff ℝ shapeSmoothOrder F) (he : Function.Even F)
      (hF0 : F 0=1) (hs : (389:ℝ)/1000≤|F 1|)
      (hU : MapsTo (fun x => F 1*x) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1))
      (hV : MapsTo (fun x => F (F 1*x)) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1)),
      FiniteJetBound 5 F (Icc (-1:ℝ) 1) B → ∀ h : oldSmoothEvenDirections,
      oldDirectionJetNorm 4 (realTangentRankOneOnDirections hF he hF0
        (abs_pos.mp (lt_of_lt_of_le (by norm_num) hs)) h) ≤ C*oldDirectionJetNorm 0 h := by
  let I := Icc (-1:ℝ) 1
  let D := (24:ℝ)*B
  let V := max 1 D
  let H := 24*V^4*B
  let K := (16:ℝ)*16*H*D+3*H+1
  have hD : 0≤D := by dsimp only [D]; positivity
  have hV₁ : 1≤V := le_max_left _ _
  have hV₀ : 0≤V := zero_le_one.trans hV₁
  have hH : 0≤H := by dsimp only [H]; positivity
  have hK : 0≤K := by dsimp only [K]; positivity
  refine ⟨3*K,by positivity,?_⟩
  intro F hF he hF0 hs hU hV hB₅ h
  let s := F 1
  let u := fun x : ℝ => s*x
  let v := F ∘ u
  have hnz : s≠0 := abs_pos.mp (lt_of_lt_of_le (by norm_num) hs)
  have hsInv : |s⁻¹|≤(3:ℝ) := by
    rw [abs_inv,inv_le_comm₀ (lt_of_lt_of_le (by norm_num) hs) (by norm_num)]
    exact (by norm_num : (3:ℝ)⁻¹≤389/1000).trans hs
  have hs1 : |s|≤1 := by
    have hh : s∈I := by
      simpa only [s,mul_one] using hU (by norm_num : (1:ℝ)∈Icc (-1:ℝ) 1)
    exact abs_le.mpr hh
  have hu : ContDiff ℝ shapeSmoothOrder u := contDiff_const.mul contDiff_id
  have hv : ContDiff ℝ shapeSmoothOrder v := hF.comp hu
  have hd := (contDiff_infty_iff_deriv.mp hF).2
  have hJu : FiniteJetBound 4 u I 1 :=
    finiteJet_bound_scaled_id.weaken le_rfl hs1
  have hJv : FiniteJetBound 4 v I V := by
    apply (FiniteJetBound.comp_fixed hF hu hU hB le_rfl
      (hB₅.weaken (by decide : (4:ℕ)≤5) le_rfl) hJu).weaken le_rfl
    norm_num
    exact le_max_right _ _
  have hD₁ : FiniteJetBound 4 (deriv F ∘ u) I D := by
    convert FiniteJetBound.comp_fixed hd hu hU hB le_rfl hB₅.derivative hJu using 1
    norm_num [D]
  have hD₂ : FiniteJetBound 4 (deriv F ∘ v) I H := by
    convert FiniteJetBound.comp_fixed hd hv hV hB hV₁ hB₅.derivative hJv using 1
  have hOut : FiniteJetBound 4 (F ∘ v) I H := by
    convert FiniteJetBound.comp_fixed hF hv hV hB hV₁
      (hB₅.weaken (by decide : (4:ℕ)≤5) le_rfl) hJv using 1
  have hReturn : FiniteJetBound 4 (normalizedRealReturn F) I (3*H) := by
    have hh := (hOut.const_mul_real s⁻¹).weaken le_rfl (mul_le_mul_of_nonneg_right hsInv hH)
    convert hh using 1
    funext x
    change F (F (F 1*x))/F 1=s⁻¹*F (F (s*x))
    rw [div_eq_mul_inv,mul_comm]
  have hId : FiniteJetBound 4 (id : ℝ→ℝ) I 1 := by
    simpa only [one_mul,id_eq,abs_one] using
      (finiteJet_bound_scaled_id (m:=4) (c:=(1:ℝ)))
  let f := fun x => deriv F (v x)*deriv F (u x)*x
  have hf : ContDiff ℝ shapeSmoothOrder f := ((hd.comp hv).mul (hd.comp hu)).mul contDiff_id
  have hfB : FiniteJetBound 4 f I ((16:ℝ)*16*H*D) := by
    have hh := (((hD₂.mul (hd.comp hv) (hd.comp hu) hH hD hD₁).mul
      ((hd.comp hv).mul (hd.comp hu)) contDiff_id (by positivity) zero_le_one hId))
    convert hh using 1
    norm_num
    ring
  have hNorm : ContDiff ℝ shapeSmoothOrder (normalizedRealReturn F) := (hF.comp hv).div_const _
  have hOne : FiniteJetBound 4 (fun _ : ℝ => (1:ℝ)) I 1 := by
    intro j hj x hx
    by_cases heq : j=0
    · simp [heq]
    · simp [iteratedDeriv_const,heq]
  have hShape : FiniteJetBound 4 (realTangentRankOneShape F) I (3*K) := by
    have hNum := (hfB.sub hf hNorm hReturn).add (hf.sub hNorm) contDiff_const hOne
    have hh := (hNum.const_mul_real s⁻¹).weaken le_rfl (mul_le_mul_of_nonneg_right hsInv hK)
    convert hh using 1
    funext x
    change (f x-normalizedRealReturn F x+1)/s=s⁻¹*(f x-normalizedRealReturn F x+1)
    rw [div_eq_mul_inv,mul_comm]
  let w := realTangentRankOneOnDirections hF he hF0 hnz h
  have hh1 : |h.val 1|≤oldDirectionJetNorm 0 h := by
    simpa only [iteratedDeriv_zero] using
      oldDirectionJetNorm_bound 0 h 0 le_rfl 1 (by norm_num)
  apply (oldRealFullJet_norm_iff 4 w.val w.property.1
    (mul_nonneg (by positivity) (oldDirectionJetNorm_nonneg _ _))).2
  change FiniteJetBound 4 (fun x => h.val 1*realTangentRankOneShape F x) I _
  exact (hShape.const_mul_real (h.val 1)).weaken le_rfl (by
    rw [mul_comm (3*K)]
    exact mul_le_mul_of_nonneg_right hh1 (by positivity))

/-- The actual local maps have a uniformly bounded weak principal block
and a uniformly smoothing complement, under the fifth spatial bound. -/
theorem LanfordBranchSetup.real_nearby_tangent_blocks
    {u : ℝ} {ν : ℕ → ℝ} {F ψ W U : ℝ → ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (HB : LanfordCoefficientEnclosure u ν)
    {J : ℝ} (hJ : 0≤J) :
    ∃ C≥0, ∀ w : oldSmoothEvenDirections, oldDirectionJetNorm 4 w≤(1:ℝ)/100 →
      (∀ x∈Icc (-1:ℝ) 1, |iteratedDeriv 5 (F+w.val) x|≤J) →
      ∃ (Q R : oldSmoothEvenDirections →ₗ[ℝ] oldSmoothEvenDirections),
        (∀ h, (Q h+R h).val=normalizedRealReturnTangent (F+w.val) h.val) ∧
        (∀ h, oldDirectionJetNorm 0 (Q h)≤15*oldDirectionJetNorm 0 h) ∧
        ∀ h, oldDirectionJetNorm 4 (R h)≤C*oldDirectionJetNorm 0 h := by
  let I := Icc (-1:ℝ) 1
  obtain ⟨M,_,hFj⟩ := exists_finite_jet_bound B.branch.smoothF 4 (isCompact_Icc (a:=(-1:ℝ)) (b:=1))
  let E := max (M+1/100) J
  have hE : 0≤E := hJ.trans (le_max_right _ _)
  obtain ⟨C,hC,hRank⟩ := realTangentRankOne_bound_of_fifth hE
  refine ⟨C,hC,fun w hw hW5 => ?_⟩
  let G := F+w.val
  let s := G 1
  let x₁ := fun x : ℝ => s*x
  let x₂ := G ∘ x₁
  have hsmooth : ContDiff ℝ shapeSmoothOrder G := B.branch.smoothF.add w.property.1
  have he : Function.Even G := fun x => by
    simp only [G,Pi.add_apply,B.chart.evenF x,w.property.2.1 x]
  have hG₀ : G 0=1 := by
    simp only [G,Pi.add_apply,B.branch.critical_value,w.property.2.2,add_zero]
  have h1 : (1:ℝ)∈I := by norm_num [I]
  have hw1 : |w.val 1|≤(1:ℝ)/100 := by
    simpa only [iteratedDeriv_zero] using
      (oldDirectionJetNorm_bound 4 w 0 (by norm_num) 1 h1).trans hw
  have hsM : (389:ℝ)/1000≤|s| := by
    change (389:ℝ)/1000 ≤ |F 1+w.val 1|
    have hh := B.scale_interval.1
    have hu := (abs_le.mp hw1).2
    rw [B.branch.right_endpoint,abs_of_neg (by linarith only [hh,hu])]
    linarith only [hh,hu]
  have hsn : s≠0 := abs_pos.mp (lt_of_lt_of_le (by norm_num) hsM)
  have hMap : MapsTo G I I := B.small_even_perturbation_maps_old w
    ⟨oldDirectionJetNorm_nonneg _ _,hw.trans (by norm_num)⟩
    ((oldDirectionJetNorm_bound 4 w).weaken (by decide : 2≤4) le_rfl)
  have hsScale : |s|≤1 := abs_le.mpr (hMap h1)
  have hMap₁ : MapsTo x₁ I I := by
    intro x hx
    apply abs_le.mp
    change |s*x|≤1
    rw [abs_mul]
    exact mul_le_one₀ hsScale (abs_nonneg _) (abs_le.mpr hx)
  have hMap₂ : MapsTo x₂ I I := hMap.comp hMap₁
  have hD (x : ℝ) (hx : x∈I) : |deriv G x|≤(38:ℝ)/10 := by
    have hF := (B.slope_abs_upper HB (abs_le.mpr hx)).trans
      (mul_le_of_le_one_right (by norm_num) (abs_le.mpr hx))
    have hW : |deriv w.val x|≤(1:ℝ)/100 := by
      simpa only [iteratedDeriv_one] using
        (oldDirectionJetNorm_bound 4 w 1 (by norm_num) x hx).trans hw
    change |deriv (fun x => F x+w.val x) x|≤_
    rw [deriv_fun_add (B.branch.smoothF.differentiable (by simp [shapeSmoothOrder]) x)
      (w.property.1.differentiable (by simp [shapeSmoothOrder]) x)]
    exact (abs_add_le _ _).trans ((add_le_add hF hW).trans (by norm_num))
  have hJet : FiniteJetBound 5 G I E := by
    intro j hj x hx
    by_cases h : j≤4
    · refine (show |iteratedDeriv j G x|≤M+1/100 from ?_).trans (le_max_left _ _)
      exact (FiniteJetBound.add B.branch.smoothF w.property.1 (show FiniteJetBound 4 F I M from hFj)
        ((oldDirectionJetNorm_bound 4 w).weaken le_rfl hw)) j h x hx
    · have hh : j=5 := by omega
      exact (hh ▸ hW5 x hx).trans (le_max_right _ _)
  let Q := realTangentWeakPrincipalOnDirections hsmooth he hG₀ hsn
  let R := realTangentRankOneOnDirections hsmooth he hG₀ hsn
  refine ⟨Q,R,fun h => ?_,?_,?_⟩
  · have hh : Q h+R h=normalizedRealTangentOnDirections hsmooth he hG₀ hsn h := by
      change normalizedRealTangentOnDirections hsmooth he hG₀ hsn h-R h+R h=_
      exact sub_add_cancel _ _
    rw [hh]
    rfl
  · exact realTangentWeakPrincipal_bound hsmooth he hG₀ hsM hMap₁ hMap₂ hD
  · exact hRank hsmooth he hG₀ hsM hMap₁ hMap₂ hJet

#print axioms LanfordBranchSetup.real_nearby_tangent_blocks

#print axioms realTangentRankOne_bound_of_fifth

#print axioms realTangentWeakPrincipal_apply
#print axioms realTangentWeakPrincipal_bound

end
end FeigenbaumTangency
