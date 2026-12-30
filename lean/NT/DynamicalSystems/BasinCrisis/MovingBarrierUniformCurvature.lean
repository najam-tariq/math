import NT.DynamicalSystems.BasinCrisis.MovingBarrierSecondBand

namespace BasinCrisis

open Function Set Real
noncomputable section

private theorem abs_mul_le_mul_of_bounds {x y a b : ℝ} (hx : |x|≤a) (hy : |y|≤b) :
    |x*y|≤a*b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem abs_sq_bound {x a : ℝ} (h : |x|≤a) : |x^2|≤a^2 := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

set_option maxHeartbeats 2250000 in
/-- A fixed neighborhood works for a family of perturbed maps.
Only the value and first phase derivative of the barrier slope
need be small: the second phase derivative is paid for by the
outgoing horizontal distance to the axis. -/
theorem movingBarrierBottom_uniform_second_lower
    {F : BarrierRealState→BarrierRealState} {α : ℝ} (hF : ContDiff ℝ 2 F)
    (hAxis : CriticalBarrierAxis F α) {l : ℝ→ℝ} (hl : ContDiff ℝ 2 l)
    {r a b c B M κ : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hℓ : ∀ θ, |l θ|≤a) (hℓ₁ : ∀ θ, |deriv l θ|≤b)
    (hℓ₂ : ∀ θ, |deriv (deriv l) θ|≤c)
    (hDF : ∀ θ z, |z|≤r → ‖fderiv ℝ F (movingBarrierBottomInput l θ z)‖≤B)
    (hDD : ∀ θ z, |z|≤r → ‖sheetSecond F (movingBarrierBottomInput l θ z)‖≤M)
    (hκ : ∀ θ z, |z|≤r →
      κ ≤ (sheetSecond F (movingBarrierBottomInput l θ z) barrierHorizontalUnit barrierHorizontalUnit).2.2) :
    let C := 2*Real.pi
    let S := M+B*C*a
    let m := κ-2*M*a-B*C*a-(C*B^2+S)*a-2*B^2*b-(B*r)*(c*B^2+b*S)
    ∀ θ z, |z|≤r →
      m ≤ deriv (deriv (fun x => shiftedFeedbackHeight F (movingBarrierGraph l) x θ 0)) z := by
  dsimp only
  intro θ z hz
  let C := 2*Real.pi
  let S := M+B*C*a
  let p := movingBarrierBottomInput l θ z
  let u := movingBarrierBottomTangent l θ z
  let w := movingBarrierBottomAcceleration l θ z
  let x := barrierHorizontalUnit
  let L := fderiv ℝ F p
  let W := sheetSecond F p
  let d₁ := L u
  let d₂ := W u u+L w
  let y := F p
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hx : ‖x‖=1 := by norm_num [x,barrierHorizontalUnit,Prod.norm_def]
  have hδ : |Real.cos (C*z)*l θ|≤a :=
    ((abs_mul_le_mul_of_bounds (Real.abs_cos_le_one _) (hℓ θ))).trans_eq (one_mul _)
  have hu : ‖u‖=1 := by
    change max ‖(1:ℝ)‖ (max ‖(0:ℝ)‖ ‖Real.cos (C*z)*l θ‖)=1
    rw [norm_one,norm_zero,max_eq_right (norm_nonneg _),Real.norm_eq_abs,max_eq_left (hδ.trans ha₁)]
  have hux : ‖u-x‖≤a := by
    change max ‖(1:ℝ)-1‖ (max ‖(0:ℝ)-0‖ ‖Real.cos (C*z)*l θ-0‖) ≤ _
    simpa only [sub_self,sub_zero,norm_zero,Real.norm_eq_abs,
      max_eq_right (abs_nonneg (Real.cos (C*z)*l θ))] using hδ
  have hw : ‖w‖≤C*a := by
    change max ‖(0:ℝ)‖ (max ‖(0:ℝ)‖ ‖(-C*Real.sin (C*z))*l θ‖) ≤ _
    rw [norm_zero,max_eq_right (norm_nonneg _),max_eq_right (norm_nonneg _),Real.norm_eq_abs]
    have h := abs_mul_le_mul_of_bounds (show |-C|≤C by rw [abs_neg,abs_of_nonneg hC])
      (Real.abs_sin_le_one (C*z))
    rw [mul_one] at h
    exact abs_mul_le_mul_of_bounds h (hℓ θ)
  have hF₁ : ‖d₁‖≤B := by
    have hh := (L.le_opNorm u).trans (mul_le_mul_of_nonneg_right (hDF θ z hz) (norm_nonneg _))
    simpa only [hu,mul_one] using hh
  have hbiv (v t : BarrierRealState) : ‖W v t‖≤M*‖v‖*‖t‖ :=
    (sheet_second_apply_bound F p v t).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hDD θ z hz) (norm_nonneg _)) (norm_nonneg _))
  have hLw : ‖L w‖≤B*C*a := by
    exact ((L.le_opNorm w).trans (mul_le_mul (hDF θ z hz) hw (norm_nonneg _) hB)).trans_eq (by ring)
  have hF₂ : ‖d₂‖≤S := by
    have hh := hbiv u u
    rw [hu,mul_one,mul_one] at hh
    exact (norm_add_le _ _).trans (add_le_add hh hLw)
  have hW : ‖W u u-W x x‖≤2*M*a := by
    have e : W u u-W x x=W (u-x) u+W x (u-x) := by
      rw [map_sub,ContinuousLinearMap.sub_apply,map_sub]
      abel
    rw [e]
    have h₁ := hbiv (u-x) u
    have h₂ := hbiv x (u-x)
    rw [hu,mul_one] at h₁
    rw [hx,mul_one] at h₂
    have hc := mul_le_mul_of_nonneg_left hux hM
    exact ((norm_add_le _ _).trans (add_le_add (h₁.trans hc) (h₂.trans hc))).trans_eq (by ring)
  have hY₂ : κ-2*M*a-B*C*a≤d₂.2.2 := by
    have h₁ := (norm_snd_le (W u u-W x x).2).trans ((norm_snd_le _).trans hW)
    have h₂ := (norm_snd_le (L w).2).trans ((norm_snd_le _).trans hLw)
    change ‖(W u u).2.2-(W x x).2.2‖≤_ at h₁
    rw [Real.norm_eq_abs] at h₁ h₂
    change _ ≤ (W u u).2.2+(L w).2.2
    exact (by linarith [(abs_le.mp h₁).1,(abs_le.mp h₂).1,hκ θ z hz])
  have hX : |y.1|≤B*r := by
    let X (t : ℝ) := (F (movingBarrierBottomInput l θ t)).1
    let U (t : ℝ) := movingBarrierBottomTangent l θ t
    have hX0 : X 0=0 := by
      unfold X movingBarrierBottomInput
      simp only [movingBarrierProfile_zero,zero_mul,hAxis.orbit]
    have hXd (t : ℝ) : HasDerivAt X ((fderiv ℝ F (movingBarrierBottomInput l θ t) (U t)).1) t :=
      barrier_read_along_curve_hasDerivAt (hF.differentiable (by norm_num)) barrierHorizontalRead
        (movingBarrierBottomInput_hasDerivAt l θ) t
    have hUd (t : ℝ) : ‖U t‖ ≤ 1 := by
      have hh := abs_mul_le_mul_of_bounds (Real.abs_cos_le_one (C*t)) (hℓ θ)
      change max ‖(1:ℝ)‖ (max ‖(0:ℝ)‖ ‖Real.cos (C*t)*l θ‖)≤1
      rw [norm_one,norm_zero,max_eq_right (norm_nonneg _),Real.norm_eq_abs]
      exact max_le le_rfl ((hh.trans_eq (one_mul a)).trans ha₁)
    have hcomp (t : ℝ) (ht : t ∈ Icc (-r) r) :
        ‖(fderiv ℝ F (movingBarrierBottomInput l θ t) (U t)).1‖≤B := by
      let D := fderiv ℝ F (movingBarrierBottomInput l θ t)
      exact (norm_fst_le (D (U t))).trans
        (((D.le_opNorm (U t)).trans (mul_le_mul (hDF θ t (abs_le.mpr ht)) (hUd t)
          (norm_nonneg _) hB)).trans_eq (mul_one _))
    have hh := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hXd t).hasDerivWithinAt) hcomp
      (show (0:ℝ)∈Icc (-r) r from ⟨by linarith,hr⟩) (abs_le.mp hz)
    rw [hX0,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hz hB)
  have hX₁ : |d₁.1|≤B := by
    simpa only [Real.norm_eq_abs] using (norm_fst_le d₁).trans hF₁
  have hA₁ : |d₁.2.1|≤B := by
    simpa only [Real.norm_eq_abs] using (norm_fst_le d₁.2).trans ((norm_snd_le d₁).trans hF₁)
  have hX₂ : |d₂.1|≤S := by
    simpa only [Real.norm_eq_abs] using (norm_fst_le d₂).trans hF₂
  have hA₂ : |d₂.2.1|≤S := by
    simpa only [Real.norm_eq_abs] using (norm_fst_le d₂.2).trans ((norm_snd_le d₂).trans hF₂)
  let U := movingBarrierProfile y.1
  let U₁ := Real.cos (C*y.1)*d₁.1
  let U₂ := -C*Real.sin (C*y.1)*d₁.1^2+Real.cos (C*y.1)*d₂.1
  let V := l y.2.1
  let V₁ := deriv l y.2.1*d₁.2.1
  let V₂ := deriv (deriv l) y.2.1*d₁.2.1^2+deriv l y.2.1*d₂.2.1
  have hU : |U|≤B*r := (movingBarrierProfile_abs_le _).trans hX
  have hU₁ : |U₁|≤B := (abs_mul_le_mul_of_bounds (Real.abs_cos_le_one _) hX₁).trans_eq (one_mul _)
  have hU₂ : |U₂|≤C*B^2+S := by
    have hh := abs_mul_le_mul_of_bounds (show |-C|≤C by rw [abs_neg,abs_of_nonneg hC])
      (Real.abs_sin_le_one (C*y.1))
    rw [mul_one] at hh
    exact (abs_add_le _ _).trans (add_le_add (abs_mul_le_mul_of_bounds hh (abs_sq_bound hX₁))
      ((abs_mul_le_mul_of_bounds (Real.abs_cos_le_one _) hX₂).trans_eq (one_mul _)))
  have hV₁ : |V₁|≤B*b := (abs_mul_le_mul_of_bounds (hℓ₁ _) hA₁).trans_eq (mul_comm _ _)
  have hV₂ : |V₂|≤c*B^2+b*S := (abs_add_le _ _).trans
    (add_le_add (abs_mul_le_mul_of_bounds (hℓ₂ _) (abs_sq_bound hA₁)) (abs_mul_le_mul_of_bounds (hℓ₁ _) hA₂))
  have h₁ : U₂*V≤(C*B^2+S)*a := (le_abs_self _).trans (abs_mul_le_mul_of_bounds hU₂ (hℓ _))
  have h₂ : 2*U₁*V₁≤2*B^2*b := (le_abs_self _).trans
    ((abs_mul_le_mul_of_bounds (abs_mul_le_mul_of_bounds (by norm_num : |(2:ℝ)|≤2) hU₁) hV₁).trans_eq (by ring))
  have h₃ : U*V₂≤(B*r)*(c*B^2+b*S) := (le_abs_self _).trans (abs_mul_le_mul_of_bounds hU hV₂)
  rw [movingBarrierBottom_second_derivative hF hl θ z]
  change κ-2*M*a-B*C*a-(C*B^2+S)*a-2*B^2*b-(B*r)*(c*B^2+b*S) ≤ d₂.2.2-(U₂*V+2*U₁*V₁+U*V₂)
  linarith only [hY₂,h₁,h₂,h₃]

#print axioms movingBarrierBottom_uniform_second_lower

end
end BasinCrisis
