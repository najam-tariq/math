import NT.DynamicalSystems.BasinCrisis.CoupledNewtonFrame

namespace BasinCrisis

noncomputable section

/-- Cube norm on the three coordinate components. -/
theorem norm_newtonFrameVec_le {u : NewtonFrameVec} {r : ℝ}
    (h₁ : ‖u.1‖ ≤ r) (h₂ : ‖u.2.1‖ ≤ r) (h₃ : ‖u.2.2‖ ≤ r) :
    ‖u‖ ≤ r := by
  rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff]
  exact ⟨h₁,h₂,h₃⟩

private theorem newtonFrameVec_phase_le (u : NewtonFrameVec) : ‖u.1‖ ≤ ‖u‖ :=
  le_max_left _ _

private theorem newtonFrameVec_fast_le (u : NewtonFrameVec) : ‖u.2.1‖ ≤ ‖u‖ :=
  (le_max_left _ _).trans (le_max_right _ _)

private theorem newtonFrameVec_slow_le (u : NewtonFrameVec) : ‖u.2.2‖ ≤ ‖u‖ :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- The tangent frame is quantitative, not just invertible. The
phase projection is bounded away from zero, and the inverse is
close to the identity at the literal reference tangent. -/
theorem newtonBaseFrame_inverse_bounds {t : NewtonFrameVec} (ht : t.1 ≠ 0)
    {δ : ℝ} (hδ : δ ≤ 1/4) (h : ‖t - newtonTangentUnit‖ ≤ δ) (u : NewtonFrameVec) :
    ‖(newtonBaseFrame t ht).symm u‖ ≤ (4/3)*‖u‖ ∧
      ‖(newtonBaseFrame t ht).symm u - u‖ ≤ (4/3)*δ*‖u‖ := by
  let k := u.1 / t.1
  have ht₁ : ‖t.1 - 1‖ ≤ δ := (newtonFrameVec_phase_le (t-newtonTangentUnit)).trans h
  have htl := norm_sub_norm_le (1 : ℂ) t.1
  rw [norm_one, norm_sub_rev] at htl
  have htl' : (3/4 : ℝ) ≤ ‖t.1‖ := by linarith
  have hk : ‖k‖ ≤ (4/3)*‖u‖ := by
    dsimp [k]
    rw [norm_div]
    calc
      _ ≤ ‖u.1‖ / (3/4) := div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) htl'
      _ ≤ ‖u‖ / (3/4) := div_le_div_of_nonneg_right (newtonFrameVec_phase_le u) (by norm_num)
      _ = _ := by ring
  have hidentity : (newtonBaseFrame t ht).symm u - u = k • (newtonTangentUnit - t) := by
    have hdiv : k * t.1 = u.1 := div_mul_cancel₀ _ ht
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change k - u.1 = k * (1 - t.1)
      linear_combination hdiv
    · change u.2.1 - k * t.2.1 - u.2.1 = k * (0 - t.2.1)
      ring
    · change u.2.2 - k * t.2.2 - u.2.2 = k * (0 - t.2.2)
      ring
  have herr : ‖(newtonBaseFrame t ht).symm u - u‖ ≤ (4/3)*δ*‖u‖ := by
    rw [hidentity, norm_smul, norm_sub_rev]
    exact (mul_le_mul hk h (norm_nonneg _) (by positivity)).trans_eq (by ring)
  refine ⟨?_, herr⟩
  have hv := norm_sub_norm_le ((newtonBaseFrame t ht).symm u) u
  nlinarith [mul_le_mul_of_nonneg_right hδ (norm_nonneg u)]

/-- The normal block read from the actual derivative is near the
diagonal whenever the two derivative columns and the tangent frame
are close to their literal reference values. -/
theorem actual_newton_normal_near {A : NewtonFrameVec →ₗ[ℂ] NewtonFrameVec} {t : NewtonFrameVec}
    {L δ : ℝ} (ht : t.1 ≠ 0) (hδ' : δ ≤ 1/4)
    (htan : ‖t - newtonTangentUnit‖ ≤ δ)
    (hf : ‖A newtonFastUnit - (0, (L : ℂ), 0)‖ ≤ δ)
    (hs : ‖A newtonSlowUnit - newtonSlowUnit‖ ≤ δ)
    (hsmall : (4/3)*δ ≤ 1/8) :
    NearNormalBlock (newtonNormalBlock A t ht) L := by
  let B := newtonBaseFrame t ht
  let f₀ : NewtonFrameVec := (0, (L : ℂ), 0)
  let s₀ := newtonSlowUnit
  have hf₀ : B.symm f₀ = f₀ := by
    change ((0:ℂ)/t.1, (L : ℂ) - ((0:ℂ)/t.1)*t.2.1, 0-((0:ℂ)/t.1)*t.2.2) = _
    simp [f₀]
  have hs₀ : B.symm s₀ = s₀ := by
    change ((0:ℂ)/t.1, 0-((0:ℂ)/t.1)*t.2.1, 1-((0:ℂ)/t.1)*t.2.2) = _
    simp [s₀, newtonSlowUnit]
  have hf' : ‖B.symm (A newtonFastUnit) - f₀‖ ≤ 1/8 := by
    rw [← hf₀, ← map_sub]
    exact ((newtonBaseFrame_inverse_bounds ht hδ' htan _).1.trans
      (mul_le_mul_of_nonneg_left hf (by norm_num))).trans hsmall
  have hs' : ‖B.symm (A newtonSlowUnit) - s₀‖ ≤ 1/8 := by
    rw [← hs₀, ← map_sub]
    exact ((newtonBaseFrame_inverse_bounds ht hδ' htan _).1.trans
      (mul_le_mul_of_nonneg_left hs (by norm_num))).trans hsmall
  refine ⟨(newtonFrameVec_fast_le _).trans hf', ?_, ?_, (newtonFrameVec_slow_le _).trans hs'⟩
  · simpa only [newtonNormalBlock, B, s₀, newtonSlowUnit, Prod.fst_sub, Prod.snd_sub, sub_zero] using
      (newtonFrameVec_fast_le _).trans hs'
  · simpa only [newtonNormalBlock, B, f₀, Prod.fst_sub, Prod.snd_sub, sub_zero] using
      (newtonFrameVec_slow_le _).trans hf'

/-- If the retained linear rows have been solved, the *actual* new
defect consists of the two known omissions and the genuine Taylor
remainder. In particular no shear is part of the dropped error. -/
theorem coupled_newton_actual_defect
    (M : NewtonFrameVec ≃ₗ[ℂ] NewtonFrameVec)
    (e eNew dE imageStep pμ pν ξ ξ' retained R : NewtonFrameVec) (m v d : ℂ)
    (hstep : M.symm imageStep = retained + ξ.1 • M.symm dE +
      (0, 0, (Complex.exp d - 1)*ξ.2.2))
    (hsolve : M.symm e + retained + m • M.symm pμ + v • M.symm pν - ξ' = 0)
    (hTaylor : eNew = e + imageStep + m • pμ + v • pν - M ξ' + R) :
    eNew = ξ.1 • dE + M (0, 0, (Complex.exp d - 1)*ξ.2.2) + R := by
  have h₁ := congrArg M hstep
  simp only [LinearEquiv.apply_symm_apply, map_add, map_smul] at h₁
  have h₂ := congrArg M hsolve
  simp only [LinearEquiv.apply_symm_apply, map_add, map_smul, map_sub, map_zero] at h₂
  rw [hTaylor, h₁]
  rw [show e + (M retained + ξ.1 • dE + M (0, 0, (Complex.exp d - 1)*ξ.2.2)) +
        m • pμ + v • pν - M ξ' + R =
      (e + M retained + m • pμ + v • pν - M ξ') +
        (ξ.1 • dE + M (0, 0, (Complex.exp d - 1)*ξ.2.2) + R) by abel, h₂, zero_add]

/-- The two omitted terms are products of the old defect quantities
and the correction, so neither creates a new linear error. -/
theorem coupled_newton_actual_defect_bound
    (M : NewtonFrameVec ≃ₗ[ℂ] NewtonFrameVec)
    {eNew dE ξ R : NewtonFrameVec} {d : ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ u, ‖M u‖ ≤ C * ‖u‖)
    (hd : ‖d‖ ≤ 1)
    (he : eNew = ξ.1 • dE + M (0, 0, (Complex.exp d - 1)*ξ.2.2) + R) :
    ‖eNew‖ ≤ ‖ξ‖ * ‖dE‖ + 2*C*‖d‖*‖ξ‖ + ‖R‖ := by
  let w : NewtonFrameVec := (0, 0, (Complex.exp d - 1)*ξ.2.2)
  have hw : ‖w‖ ≤ 2*‖d‖*‖ξ‖ := by
    apply norm_newtonFrameVec_le
    · change ‖(0:ℂ)‖ ≤ _
      simp only [norm_zero]
      positivity
    · change ‖(0:ℂ)‖ ≤ _
      simp only [norm_zero]
      positivity
    · change ‖(Complex.exp d - 1)*ξ.2.2‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul (Complex.norm_exp_sub_one_le hd) (newtonFrameVec_slow_le ξ)
        (norm_nonneg _) (by positivity)
  have hterm : ‖M w‖ ≤ 2*C*‖d‖*‖ξ‖ :=
    ((hM w).trans (mul_le_mul_of_nonneg_left hw hC)).trans_eq (by ring)
  have hfirst : ‖ξ.1 • dE‖ ≤ ‖ξ‖ * ‖dE‖ :=
    (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right (newtonFrameVec_phase_le ξ) (norm_nonneg _))
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hfirst hterm)) le_rfl)

#print axioms newtonBaseFrame_inverse_bounds
#print axioms actual_newton_normal_near
#print axioms coupled_newton_actual_defect
#print axioms coupled_newton_actual_defect_bound

end
end BasinCrisis
