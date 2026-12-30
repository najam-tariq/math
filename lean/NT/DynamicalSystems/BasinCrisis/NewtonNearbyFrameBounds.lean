import NT.DynamicalSystems.BasinCrisis.CoupledNewtonResidual

namespace BasinCrisis

noncomputable section

private theorem phaseBound (u : NewtonFrameVec) : ‖u.1‖ ≤ ‖u‖ :=
  le_max_left _ _
private theorem slowBound (u : NewtonFrameVec) : ‖u.2.2‖ ≤ ‖u‖ :=
  (le_max_right _ _).trans (le_max_right _ _)

private theorem scale_near_one {h : ℂ} {ρ : ℝ}
    (hh : ‖h‖ ≤ ρ) (hρ : ρ ≤ 1/4) :
    ‖Complex.exp h-1‖ ≤ 2*ρ ∧ ‖Complex.exp h‖ ≤ 3/2 := by
  have he := (Complex.norm_exp_sub_one_le (hh.trans (hρ.trans (by norm_num)))).trans
    (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤2))
  have hn := norm_sub_norm_le (Complex.exp h) (1:ℂ)
  rw [norm_one] at hn
  exact ⟨he,by linarith⟩

/-- The full shifted frame inverse is bounded and close to the
identity near the reference tangent, tilt and scale. -/
theorem newtonCoupledFrame_inverse_near {t : NewtonFrameVec} (ht : t.1 ≠ 0)
    {P h : ℂ} {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1/4)
    (hT : ‖t-newtonTangentUnit‖ ≤ ρ) (hP : ‖P‖ ≤ ρ) (hH : ‖h‖ ≤ ρ)
    (u : NewtonFrameVec) :
    ‖(newtonCoupledFrame t ht P h).symm u-u‖ ≤ 4*ρ*‖u‖ ∧
    ‖(newtonCoupledFrame t ht P h).symm u‖ ≤ 2*‖u‖ := by
  let v := (newtonBaseFrame t ht).symm u
  let S := newtonSlowFrame P h
  have hv := newtonBaseFrame_inverse_bounds ht hρ hT u
  have hh : ‖-h‖ ≤ ρ := by simpa only [norm_neg] using hH
  have hscale := (scale_near_one hh hρ).1
  have heq : S.symm v-v =
      (0,-P*v.2.2,(Complex.exp (-h)-1)*v.2.2) := by
    rw [Complex.exp_neg]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change v.1-v.1 = 0
      exact sub_self _
    · change v.2.1-P*v.2.2-v.2.1 = -P*v.2.2
      ring
    · change (Complex.exp h)⁻¹*v.2.2-v.2.2 = _
      ring
  have hb : ‖S.symm v-v‖ ≤ 2*ρ*‖v‖ := by
    rw [heq]
    apply norm_newtonFrameVec_le
    · change ‖(0:ℂ)‖ ≤ _
      simp only [norm_zero]
      positivity
    · change ‖-P*v.2.2‖ ≤ _
      rw [norm_mul,norm_neg]
      have hp : ‖P‖ ≤ 2*ρ := by linarith
      exact mul_le_mul hp (slowBound v) (norm_nonneg _) (by positivity)
    · change ‖(Complex.exp (-h)-1)*v.2.2‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul hscale (slowBound v) (norm_nonneg _) (by positivity)
  have hm : ‖S.symm v-u‖ ≤ 4*ρ*‖u‖ := by
    rw [show S.symm v-u=(S.symm v-v)+(v-u) by abel]
    exact (norm_add_le _ _).trans ((add_le_add
      (hb.trans (mul_le_mul_of_nonneg_left hv.1 (by positivity))) hv.2).trans_eq (by ring))
  change ‖S.symm v-u‖ ≤ _ ∧ ‖S.symm v‖ ≤ _
  refine ⟨hm,?_⟩
  have hs := norm_sub_norm_le (S.symm v) u
  have hmul := mul_le_mul_of_nonneg_right hρ (norm_nonneg u)
  nlinarith

/-- Near-reference ambient parameter columns stay near their correct
reference values after reading them in the shifted frame. -/
theorem newtonFrame_parameter_column_close {t : NewtonFrameVec} (ht : t.1 ≠ 0)
    {P h : ℂ} {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1/4)
    (hT : ‖t-newtonTangentUnit‖ ≤ ρ) (hP : ‖P‖ ≤ ρ) (hH : ‖h‖ ≤ ρ)
    {v v₀ : NewtonFrameVec} (hv : ‖v-v₀‖ ≤ ρ) :
    ‖(newtonCoupledFrame t ht P h).symm v-v₀‖ ≤ (2+4*‖v₀‖)*ρ := by
  let M := newtonCoupledFrame t ht P h
  have h₁ := (newtonCoupledFrame_inverse_near ht hρ₀ hρ hT hP hH (v-v₀)).2
  have h₂ := (newtonCoupledFrame_inverse_near ht hρ₀ hρ hT hP hH v₀).1
  have he : M.symm v-v₀ = M.symm (v-v₀)+(M.symm v₀-v₀) := by rw [map_sub]; abel
  change ‖M.symm v-v₀‖ ≤ _
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add (h₁.trans (mul_le_mul_of_nonneg_left hv (by norm_num))) h₂).trans_eq (by ring))

/-- Quantify the actual three retained shears using only the phase and
slow entries of the ambient columns. The fast expansion degree need
not be small. This permits the literal reference phase shear. -/
theorem newtonFrame_retained_shears_small
    {A : NewtonFrameVec →ₗ[ℂ] NewtonFrameVec} {t : NewtonFrameVec} (ht : t.1 ≠ 0)
    {P h h' : ℂ} {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1/4)
    (hT : ‖t-newtonTangentUnit‖ ≤ ρ) (hP : ‖P‖ ≤ ρ) (hH : ‖h‖ ≤ ρ) (hH' : ‖h'‖ ≤ ρ)
    (hf : ‖(A newtonFastUnit).1‖ ≤ 2*ρ)
    (hs : ‖(A newtonSlowUnit).1‖ ≤ ρ) (hc : ‖(A newtonFastUnit).2.2‖ ≤ ρ) :
    let f := (newtonBaseFrame t ht).symm (A newtonFastUnit)
    let g := (newtonBaseFrame t ht).symm (A newtonSlowUnit)
    ‖f.1‖ ≤ 4*ρ ∧
      ‖Complex.exp h*(P*f.1+g.1)‖ ≤ 5*ρ ∧
      ‖Complex.exp (-h')*f.2.2‖ ≤ 3*ρ := by
  let f := (newtonBaseFrame t ht).symm (A newtonFastUnit)
  let g := (newtonBaseFrame t ht).symm (A newtonSlowUnit)
  have h₁ : ‖t.1-1‖ ≤ ρ := (phaseBound (t-newtonTangentUnit)).trans hT
  have h₃ : ‖t.2.2‖ ≤ ρ := by
    simpa only [newtonTangentUnit,Prod.snd_sub,sub_zero] using
      (slowBound (t-newtonTangentUnit)).trans hT
  have hNorm := norm_sub_norm_le (1:ℂ) t.1
  rw [norm_one,norm_sub_rev] at hNorm
  have htMin : (1/2:ℝ) ≤ ‖t.1‖ := by linarith
  have hU : ‖f.1‖ ≤ 4*ρ := by
    change ‖(A newtonFastUnit).1/t.1‖ ≤ _
    rw [norm_div]
    exact ((div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num : (0:ℝ)<1/2) htMin).trans
      (div_le_div_of_nonneg_right hf (by norm_num))).trans_eq (by ring)
  have hG : ‖g.1‖ ≤ 2*ρ := by
    change ‖(A newtonSlowUnit).1/t.1‖ ≤ _
    rw [norm_div]
    exact ((div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num : (0:ℝ)<1/2) htMin).trans
      (div_le_div_of_nonneg_right hs (by norm_num))).trans_eq (by ring)
  have hsmall : (4*ρ)*ρ ≤ ρ := by
    have hh := mul_le_mul_of_nonneg_right hρ hρ₀
    nlinarith
  have hF : ‖f.2.2‖ ≤ 2*ρ := by
    change ‖(A newtonFastUnit).2.2-f.1*t.2.2‖ ≤ _
    have hm : ‖f.1*t.2.2‖ ≤ ρ := by
      rw [norm_mul]
      exact (mul_le_mul hU h₃ (norm_nonneg _) (by positivity)).trans hsmall
    exact (norm_sub_le _ _).trans ((add_le_add hc hm).trans_eq (by ring))
  refine ⟨hU,?_,?_⟩
  · change ‖Complex.exp h*(P*f.1+g.1)‖ ≤ _
    have hp : ‖P*f.1‖ ≤ ρ := by
      rw [norm_mul,mul_comm]
      exact (mul_le_mul hU hP (norm_nonneg _) (by positivity)).trans hsmall
    have hsum : ‖P*f.1+g.1‖ ≤ 3*ρ :=
      (norm_add_le _ _).trans ((add_le_add hp hG).trans_eq (by ring))
    rw [norm_mul]
    exact (mul_le_mul (scale_near_one hH hρ).2 hsum (norm_nonneg _) (by norm_num)).trans (by linarith)
  · change ‖Complex.exp (-h')*f.2.2‖ ≤ _
    have hh : ‖-h'‖ ≤ ρ := by simpa only [norm_neg] using hH'
    rw [norm_mul]
    exact (mul_le_mul (scale_near_one hh hρ).2 hF (norm_nonneg _) (by norm_num)).trans_eq (by ring)

#print axioms newtonCoupledFrame_inverse_near
#print axioms newtonFrame_parameter_column_close
#print axioms newtonFrame_retained_shears_small

end
end BasinCrisis
