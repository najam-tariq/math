import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFirstStripMetric

namespace AutonomousStrange.BaseProjective

noncomputable section

/-- The unit-vector norms of the actual one-step matrix are bounded
by the two singular values of the diagonal stretch. -/
theorem scaledStep_norm_between (b α τ : ℝ) (hb₀ : 0 < b) (hb : 1 ≤ b)
    (θ : UnitAddCircle) (u : ℝ) :
    let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
    (b⁻¹)^2 ≤ ‖planeStep p θ (unitVector u)‖ ∧ ‖planeStep p θ (unitVector u)‖ ≤ b^2 := by
  dsimp only
  have hd := scaledJacobian_den b hb₀ α τ θ u
  rw [orbitCurve_one] at hd
  let c := Real.cos (Real.pi*u)^2
  let s := Real.sin (Real.pi*u)^2
  have hcs : c+s=1 := Real.cos_sq_add_sin_sq _
  change _ = (b⁻¹)^4*c+b^4*s at hd
  have hcoef : (b⁻¹)^4 ≤ b^4 := pow_le_pow_left₀ (inv_nonneg.mpr hb₀.le)
    ((inv_le_one_of_one_le₀ hb).trans hb) 4
  constructor
  · apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [hd,← pow_mul]
    change (b⁻¹)^4 ≤ (b⁻¹)^4*c+b^4*s
    calc
      _ = (b⁻¹)^4*c+(b⁻¹)^4*s := by rw [← mul_add,hcs,mul_one]
      _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hcoef (by unfold s; positivity))
  · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [hd,← pow_mul]
    change (b⁻¹)^4*c+b^4*s ≤ b^4
    calc
      _ ≤ b^4*c+b^4*s := add_le_add
        (mul_le_mul_of_nonneg_right hcoef (by unfold c; positivity)) (le_refl _)
      _ = _ := by rw [← mul_add,hcs,mul_one]

/-- A forward step at any phase and any two fibers has chord
multiplier at most b⁴. -/
theorem scaledFiberForward_chord_global (b α τ : ℝ) (hb₀ : 0 < b) (hb : 1 ≤ b)
    (θ x y : UnitAddCircle) :
    let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
    fiberChord (fiberForward p θ x) (fiberForward p θ y) ≤ b^4*fiberChord x y := by
  dsimp only
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk_surjective y
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let d := fiberChord (fiberForward p θ (u:UnitAddCircle)) (fiberForward p θ (v:UnitAddCircle))
  have hLow : (b⁻¹)^4 ≤ ‖planeStep p θ (unitVector u)‖*‖planeStep p θ (unitVector v)‖ := by
    rw [show (b⁻¹)^4=(b⁻¹)^2*(b⁻¹)^2 by ring]
    exact mul_le_mul (scaledStep_norm_between b α τ hb₀ hb θ u).1
      (scaledStep_norm_between b α τ hb₀ hb θ v).1 (by positivity) (norm_nonneg _)
  have h := (mul_le_mul_of_nonneg_left hLow (show 0 ≤ d from fiberChord_nonneg _ _)).trans_eq
    (fiberChord_change p θ u v)
  have h' := (le_div_iff₀ (show 0 < (b⁻¹)^4 by positivity)).mpr h
  simpa only [div_eq_mul_inv,inv_pow,inv_inv,mul_comm] using h'

private theorem scaledFiberBackward_chord_of_norm (b α τ : ℝ) (hb₀ : 0 < b)
    (θ x y : UnitAddCircle) (c : ℝ)
    (hc : ∀ (u v : ℝ), (u:UnitAddCircle)=fiberBackward (α,scaleAnisotropy b hb₀,τ) θ x →
      (v:UnitAddCircle)=fiberBackward (α,scaleAnisotropy b hb₀,τ) θ y →
      let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
      ‖planeStep p θ (unitVector u)‖*‖planeStep p θ (unitVector v)‖ ≤ c) :
    let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
    fiberChord (fiberBackward p θ x) (fiberBackward p θ y) ≤ c*fiberChord x y := by
  dsimp only
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  obtain ⟨u,hu⟩ := QuotientAddGroup.mk_surjective (fiberBackward p θ x)
  obtain ⟨v,hv⟩ := QuotientAddGroup.mk_surjective (fiberBackward p θ y)
  have h := fiberChord_change p θ u v
  rw [hu,hv,fiberForward_backward,fiberForward_backward] at h
  refine h.symm.le.trans ?_
  rw [mul_comm c]
  exact mul_le_mul_of_nonneg_left (hc u v hu hv) (fiberChord_nonneg _ _)

/-- The unconditional chord bound is the same for the inverse step. -/
theorem scaledFiberBackward_chord_global (b α τ : ℝ) (hb₀ : 0 < b) (hb : 1 ≤ b)
    (θ x y : UnitAddCircle) :
    let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
    fiberChord (fiberBackward p θ x) (fiberBackward p θ y) ≤ b^4*fiberChord x y := by
  apply scaledFiberBackward_chord_of_norm b α τ hb₀ θ x y
  intro u v _ _
  rw [show b^4=b^2*b^2 by ring]
  exact mul_le_mul (scaledStep_norm_between b α τ hb₀ hb θ u).2
    (scaledStep_norm_between b α τ hb₀ hb θ v).2 (norm_nonneg _) (by positivity)

/-- For the inverse map the smaller multiplier uses the recovered
fibers. It does not require the step to avoid the critical phase. -/
theorem scaledFiberBackward_chord_good_outputs (b α τ : ℝ) (hb₀ : 0 < b) (hb : 4 ≤ b)
    (θ x y : UnitAddCircle) :
    let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
    fiberBackward p θ x∈firstExpanding b → fiberBackward p θ y∈firstExpanding b →
    fiberChord (fiberBackward p θ x) (fiberBackward p θ y) ≤ b⁻¹*fiberChord x y := by
  dsimp only
  intro hx hy
  apply scaledFiberBackward_chord_of_norm b α τ hb₀ θ x y
  intro u v hu hv
  have h : 4/b ≤ 1 := (div_le_iff₀ hb₀).mpr (by simpa using hb)
  have h₂ : (2/b)*(2/b) ≤ b⁻¹ := by
    rw [show (2/b)*(2/b)=(4/b)*b⁻¹ by ring]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hb₀.le)
  exact (mul_le_mul (firstStep_norm_on_E b hb₀ hb α τ θ u (hu.symm ▸ hx))
    (firstStep_norm_on_E b hb₀ hb α τ θ v (hv.symm ▸ hy))
    (norm_nonneg _) (by positivity)).trans h₂

#print axioms scaledStep_norm_between
#print axioms scaledFiberForward_chord_global
#print axioms scaledFiberBackward_chord_global
#print axioms scaledFiberBackward_chord_good_outputs

end
end AutonomousStrange.BaseProjective
