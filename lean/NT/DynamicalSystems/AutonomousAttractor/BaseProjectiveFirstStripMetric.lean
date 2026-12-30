import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveInitialTwistExclusion
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveContraction

namespace AutonomousStrange.BaseProjective

open Set Function
noncomputable section

def fiberForward (p : Parameter) (θ x : UnitAddCircle) : UnitAddCircle :=
  stretch p.2.1 x + BaseSine.forcing θ + (p.2.2:UnitAddCircle)

/-- The inverse of the fiber map at its input phase. -/
def fiberBackward (p : Parameter) (θ x : UnitAddCircle) : UnitAddCircle :=
  (stretch p.2.1).symm (x-(p.2.2:UnitAddCircle)-BaseSine.forcing θ)

@[simp] theorem fiberBackward_forward (p : Parameter) (θ x : UnitAddCircle) :
    fiberBackward p θ (fiberForward p θ x)=x := by
  simp [fiberBackward,fiberForward]

@[simp] theorem fiberForward_backward (p : Parameter) (θ x : UnitAddCircle) :
    fiberForward p θ (fiberBackward p θ x)=x := by
  simp [fiberBackward,fiberForward]

theorem firstContracting_subset_not_expanding {b : ℝ} (hb : 1 < b) :
    firstContracting b ⊆ (firstExpanding b)ᶜ := by
  intro x hx
  exact fun he => Set.disjoint_left.mp (firstScale_closed_regions b hb).2.2.2.2 he hx

theorem firstFiber_forward_traps (b : ℝ) (hb : 0 < b) (h₄ : 4 ≤ b) (α τ : ℝ)
    {θ x : UnitAddCircle} (hθ : θ∉firstCritical b τ) (hx : x∈firstContracting b) :
    fiberForward (α,scaleAnisotropy b hb,τ) θ x∈firstContracting b := by
  have hs := firstContracting_subset_not_expanding (by linarith only [h₄] : 1 < b)
  exact interior_subset (firstScale_trapping_interior b hb h₄ α τ θ x hθ (hs hx))

theorem firstFiber_backward_traps (b : ℝ) (hb : 0 < b) (h₄ : 4 ≤ b) (α τ : ℝ)
    {θ y : UnitAddCircle} (hθ : θ∉firstCritical b τ) (hy : y∈firstExpanding b) :
    fiberBackward (α,scaleAnisotropy b hb,τ) θ y∈firstExpanding b := by
  let p : Parameter := (α,scaleAnisotropy b hb,τ)
  by_contra hn
  have hc : y∈firstContracting b := by
    have hh := interior_subset (firstScale_trapping_interior b hb h₄ α τ θ (fiberBackward p θ y) hθ hn)
    change fiberForward p θ (fiberBackward p θ y)∈firstContracting b at hh
    simpa only [fiberForward_backward] using hh
  exact (firstContracting_subset_not_expanding (by linarith only [h₄] : 1 < b) hc) hy

/-- Chord length on the doubled-angle projective circle. Using the
chord makes the determinant-one identity exact even across a seam. -/
def fiberChord (x y : UnitAddCircle) : ℝ :=
  ‖(phaseCircle x:ℂ)-(phaseCircle y:ℂ)‖

theorem fiberChord_nonneg (x y : UnitAddCircle) : 0 ≤ fiberChord x y := norm_nonneg _

theorem fiberChord_le_two (x y : UnitAddCircle) : fiberChord x y ≤ 2 := by
  have h := norm_sub_le (phaseCircle x:ℂ) (phaseCircle y:ℂ)
  rw [Circle.norm_coe,Circle.norm_coe] at h
  exact h.trans_eq (by norm_num)

theorem fiber_dist_le_chord (x y : UnitAddCircle) : dist x y ≤ fiberChord x y/4 := by
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mpr
  simpa only [mul_comm] using phaseCircle_chord_lower x y

/-- The chord can also be bounded above by the shortest angular lift,
not the difference of arbitrary representatives. -/
theorem fiberChord_le_dist (x y : UnitAddCircle) : fiberChord x y ≤ 2*Real.pi*dist x y := by
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk_surjective y
  let k : ℤ := round (u-v)
  rw [fiberChord,phaseCircle_coe_character,phaseCircle_coe_character,dist_eq_norm,
    ← AddCircle.coe_sub,UnitAddCircle.norm_eq,← clockCharacter_sub_int u k]
  refine (clockCharacter_lipschitz (u-k) v).trans_eq ?_
  change 2*Real.pi*|(u-(k:ℝ))-v|=2*Real.pi*|(u-v)-(k:ℝ)|
  rw [show (u-(k:ℝ))-v=(u-v)-(k:ℝ) by ring]

theorem fiberChord_change (p : Parameter) (θ : UnitAddCircle) (u v : ℝ) :
    fiberChord (fiberForward p θ (u:UnitAddCircle)) (fiberForward p θ (v:UnitAddCircle)) *
      (‖planeStep p θ (unitVector u)‖*‖planeStep p θ (unitVector v)‖) =
        fiberChord (u:UnitAddCircle) (v:UnitAddCircle) := by
  unfold fiberChord
  rw [← circleLine_unitVector u,← circleLine_unitVector v]
  change ‖(phaseCircle ((baseReturn p (θ,circleLine (unitVector u) (unitVector_ne u))).2):ℂ)-
    (phaseCircle ((baseReturn p (θ,circleLine (unitVector v) (unitVector_ne v))).2):ℂ)‖ *
      (‖planeStep p θ (unitVector u)‖*‖planeStep p θ (unitVector v)‖) = _
  rw [← circleLine_step p θ (unitVector u) (unitVector_ne u),
    ← circleLine_step p θ (unitVector v) (unitVector_ne v)]
  simp only [phaseCircle_line]
  rw [lineUnit_chord, lineUnit_chord, wedge_step,
    show ‖unitVector u‖=1 from Circle.norm_coe _,show ‖unitVector v‖=1 from Circle.norm_coe _,
    mul_one,div_one]
  exact div_mul_cancel₀ _ (mul_ne_zero
    (norm_ne_zero_iff.mpr (planeStep_ne _ _ (unitVector_ne u)))
    (norm_ne_zero_iff.mpr (planeStep_ne _ _ (unitVector_ne v))))

theorem firstStep_norm_on_C (b : ℝ) (hb : 0 < b) (α τ : ℝ)
    (θ : UnitAddCircle) (u : ℝ) (hu : (u:UnitAddCircle)∈firstContracting b) :
    b ≤ ‖planeStep (α,scaleAnisotropy b hb,τ) θ (unitVector u)‖ := by
  have hd := scaledJacobian_den b hb α τ θ u
  rw [orbitCurve_one] at hd
  change (b⁻¹)^2 ≤ verticalWeight (u:UnitAddCircle) at hu
  rw [verticalWeight_coe] at hu
  apply (sq_le_sq₀ hb.le (norm_nonneg _)).mp
  rw [hd]
  calc
    _ = b^4*(b⁻¹)^2 := by field_simp [hb.ne']
    _ ≤ b^4*Real.sin (Real.pi*u)^2 := mul_le_mul_of_nonneg_left hu (by positivity)
    _ ≤ _ := le_add_of_nonneg_left (by positivity)

theorem firstStep_norm_on_E (b : ℝ) (hb : 0 < b) (h₄ : 4 ≤ b) (α τ : ℝ)
    (θ : UnitAddCircle) (u : ℝ) (hu : (u:UnitAddCircle)∈firstExpanding b) :
    ‖planeStep (α,scaleAnisotropy b hb,τ) θ (unitVector u)‖ ≤ 2/b := by
  have hd := scaledJacobian_den b hb α τ θ u
  rw [orbitCurve_one] at hd
  change verticalWeight (u:UnitAddCircle) ≤ (b⁻¹)^6 at hu
  rw [verticalWeight_coe] at hu
  have hi : 0 < b⁻¹ := inv_pos.mpr hb
  have hi₁ : b⁻¹ ≤ 1 := (inv_lt_one₀ hb).mpr (by linarith only [h₄]) |>.le
  have h₄₂ : (b⁻¹)^4 ≤ (b⁻¹)^2 := by
    calc
      _ = (b⁻¹)^2*(b⁻¹)^2 := by ring
      _ ≤ (b⁻¹)^2*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hi.le hi₁) (by positivity)
      _ = _ := mul_one _
  have hcos : Real.cos (Real.pi*u)^2 ≤ 1 := by
    linarith only [Real.cos_sq_add_sin_sq (Real.pi*u),sq_nonneg (Real.sin (Real.pi*u))]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [hd]
  calc
    _ ≤ (b⁻¹)^4*1+b^4*(b⁻¹)^6 :=
      add_le_add (mul_le_mul_of_nonneg_left hcos (by positivity))
        (mul_le_mul_of_nonneg_left hu (by positivity))
    _ = (b⁻¹)^4+(b⁻¹)^2 := by field_simp [hb.ne']
    _ ≤ (b⁻¹)^2+(b⁻¹)^2 := add_le_add h₄₂ (le_refl _)
    _ ≤ (2/b)^2 := by rw [div_eq_mul_inv,mul_pow]; nlinarith only [sq_nonneg b⁻¹]

theorem firstFiber_forward_contracts_chord (b : ℝ) (hb : 0 < b) (α τ : ℝ) (θ : UnitAddCircle)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstContracting b) :
    fiberChord (fiberForward (α,scaleAnisotropy b hb,τ) θ x)
      (fiberForward (α,scaleAnisotropy b hb,τ) θ y) ≤ (b⁻¹)^2*fiberChord x y := by
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk_surjective y
  let p : Parameter := (α,scaleAnisotropy b hb,τ)
  let d := fiberChord (fiberForward p θ (u:UnitAddCircle)) (fiberForward p θ (v:UnitAddCircle))
  have hl : b^2 ≤ ‖planeStep p θ (unitVector u)‖*‖planeStep p θ (unitVector v)‖ := by
    rw [pow_two]
    exact mul_le_mul (firstStep_norm_on_C b hb α τ θ u hx)
      (firstStep_norm_on_C b hb α τ θ v hy) hb.le (norm_nonneg _)
  have hh : d*b^2 ≤ fiberChord (u:UnitAddCircle) (v:UnitAddCircle) :=
    (mul_le_mul_of_nonneg_left hl (fiberChord_nonneg _ _)).trans_eq (fiberChord_change p θ u v)
  have hh' := (le_div_iff₀ (sq_pos_of_pos hb)).mpr hh
  simpa only [div_eq_mul_inv,← inv_pow,mul_comm] using hh'

theorem firstFiber_backward_contracts_chord (b : ℝ) (hb : 0 < b) (h₄ : 4 ≤ b) (α τ : ℝ)
    {θ : UnitAddCircle} (hθ : θ∉firstCritical b τ) {x y : UnitAddCircle}
    (hx : x∈firstExpanding b) (hy : y∈firstExpanding b) :
    fiberChord (fiberBackward (α,scaleAnisotropy b hb,τ) θ x)
      (fiberBackward (α,scaleAnisotropy b hb,τ) θ y) ≤ (2/b)^2*fiberChord x y := by
  let p : Parameter := (α,scaleAnisotropy b hb,τ)
  obtain ⟨u,hu⟩ := QuotientAddGroup.mk_surjective (fiberBackward p θ x)
  obtain ⟨v,hv⟩ := QuotientAddGroup.mk_surjective (fiberBackward p θ y)
  have hux : (u:UnitAddCircle)∈firstExpanding b := hu.symm ▸ firstFiber_backward_traps b hb h₄ α τ hθ hx
  have hvy : (v:UnitAddCircle)∈firstExpanding b := hv.symm ▸ firstFiber_backward_traps b hb h₄ α τ hθ hy
  have hnorm : ‖planeStep p θ (unitVector u)‖*‖planeStep p θ (unitVector v)‖ ≤ (2/b)^2 := by
    rw [pow_two]
    exact mul_le_mul (firstStep_norm_on_E b hb h₄ α τ θ u hux)
      (firstStep_norm_on_E b hb h₄ α τ θ v hvy) (norm_nonneg _) (by positivity)
  have h := fiberChord_change p θ u v
  rw [hu,hv,fiberForward_backward,fiberForward_backward] at h
  calc
    _ = fiberChord x y*(‖planeStep p θ (unitVector u)‖*‖planeStep p θ (unitVector v)‖) := h.symm
    _ ≤ fiberChord x y*(2/b)^2 := mul_le_mul_of_nonneg_left hnorm (fiberChord_nonneg _ _)
    _ = _ := by ring

#print axioms firstFiber_forward_traps
#print axioms firstFiber_backward_traps
#print axioms firstFiber_forward_contracts_chord
#print axioms firstFiber_backward_contracts_chord
#print axioms fiberChord_le_dist

end
end AutonomousStrange.BaseProjective
