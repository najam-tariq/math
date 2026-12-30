import NT.DynamicalSystems.BasinCrisis.ShiftedPhysicalParameterDerivative

namespace BasinCrisis

open Set Function Filter Real
open scoped Topology
noncomputable section

def parameterReferenceLiftHeight (ε η μ x z : ℝ) : ℝ :=
  criticalReferenceLiftHeight ε η x z-ε*μ

theorem parameterReferenceLiftHeight_eq (k : ℕ) (δ ε η : ℝ) (p : PhysicalSheetInput) :
    ((physicalSheetMap (physicalReferenceFamily k δ ε η)) p).1.1.2 =
      parameterReferenceLiftHeight ε η p.1.2.1 p.2 p.1.1.2 := by
  unfold physicalSheetMap physicalSheetForwardCenter physicalReferenceFamily physicalReferenceCenter
    referenceCenterLift parameterReferenceLiftHeight criticalReferenceLiftHeight
  dsimp only
  ring

private theorem shiftedPhysicalInput_height_mem {l : ℝ→ℝ} {a : ℝ}
    (h₀ : ∀ θ, |l θ|≤a) (ha : a≤1) (μ ν x θ w : ℝ) (hw : w∈Icc 0 highTop) :
    (shiftedPhysicalInput (movingBarrierGraph l) μ ν x θ w).1.1.2∈Icc (-2:ℝ) 2 := by
  have hB : |movingBarrierGraph l (x,θ)|≤a := by
    rw [movingBarrierGraph,abs_mul]
    exact (mul_le_mul (movingBarrierProfile_abs_global x) (h₀ θ) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hb := abs_le.mp (hB.trans ha)
  have hH : highTop≤1 := by norm_num
  change w+movingBarrierGraph l (x,θ)∈Icc (-2:ℝ) 2
  exact ⟨by linarith [hw.1,hb.1],by linarith [hw.2,hb.2]⟩

/-- Uniform height-value comparison for the actual parameter
family, with the reference read at the same physical parameter. -/
theorem shiftedPhysicalHeight_parameter_value_error (T : PhysicalSheetInput→PhysicalSheetInput)
    (k : ℕ) (δ ε η μ ν x θ w : ℝ) {D e a b : ℝ}
    (hε : 0≤ε) (hD : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤D)
    {l : ℝ→ℝ} (hl : Differentiable ℝ l) (hℓ : ∀ θ, |l θ|≤a) (hℓ₁ : ∀ θ, |deriv l θ|≤b)
    (ha : a≤1) (hw : w∈Icc 0 highTop)
    (hNear : ‖T (shiftedPhysicalInput (movingBarrierGraph l) μ ν x θ w)-
      (physicalSheetMap (physicalReferenceFamily k δ ε η))
        (shiftedPhysicalInput (movingBarrierGraph l) μ ν x θ w)‖≤e) :
    |shiftedPhysicalHeight T (movingBarrierGraph l) μ ν x θ w-
      parameterReferenceLiftHeight ε η μ x w| ≤ e+(2+ε*D)*a := by
  let p := shiftedPhysicalInput (movingBarrierGraph l) μ ν x θ w
  let q := T p
  let ref := physicalSheetMap (physicalReferenceFamily k δ ε η)
  have he := ((barrierPhysicalHeightRead.le_opNorm (q-ref p)).trans
    (mul_le_of_le_one_left (norm_nonneg _) barrierPhysicalHeightRead_norm)).trans hNear
  rw [map_sub,Real.norm_eq_abs] at he
  change |q.1.1.2-(ref p).1.1.2|≤e at he
  rw [parameterReferenceLiftHeight_eq] at he
  have h₀ : |q.1.1.2-parameterReferenceLiftHeight ε η μ x p.1.1.2|≤e := he
  have h₁ : |parameterReferenceLiftHeight ε η μ x p.1.1.2-parameterReferenceLiftHeight ε η μ x w|≤
      (1+ε*D)*a := by
    have hp := shiftedPhysicalInput_height_mem hℓ ha μ ν x θ w hw
    have hw₂ : w∈Icc (-2:ℝ) 2 := ⟨by linarith [hw.1],hw.2.trans (by norm_num)⟩
    have hh := criticalReferenceLiftHeight_height_error (η:=η) hε hD x hp hw₂
    have hD₀ : 0≤D := (abs_nonneg _).trans (hD 0 (by norm_num))
    rw [parameterReferenceLiftHeight,parameterReferenceLiftHeight,sub_sub_sub_cancel_right]
    apply hh.trans
    rw [show (shiftedPhysicalInput (movingBarrierGraph l) μ ν x θ w).1.1.2-w=movingBarrierGraph l (x,θ) by
      unfold shiftedPhysicalInput; ring]
    exact mul_le_mul_of_nonneg_left (movingBarrierGraph_value_derivative_bounds hl hℓ hℓ₁ _).1
      (by positivity)
  have hb := (movingBarrierGraph_value_derivative_bounds hl hℓ hℓ₁ (q.2,q.1.1.1)).1
  change |q.1.1.2-movingBarrierGraph l (q.2,q.1.1.1)-parameterReferenceLiftHeight ε η μ x w|≤_
  have ee : q.1.1.2-movingBarrierGraph l (q.2,q.1.1.1)-parameterReferenceLiftHeight ε η μ x w =
    (q.1.1.2-parameterReferenceLiftHeight ε η μ x p.1.1.2)+
    (parameterReferenceLiftHeight ε η μ x p.1.1.2-parameterReferenceLiftHeight ε η μ x w)-
    movingBarrierGraph l (q.2,q.1.1.1) := by ring
  rw [ee]
  exact ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h₀ h₁)) hb)).trans_eq (by ring)

theorem parameterReferenceLiftHeight_top {ε η ρ μ : ℝ}
    (P : GoodParameters ε η ρ) (hμ : -ρ≤μ) (x : ℝ) :
    parameterReferenceLiftHeight ε η μ x highTop ≤ highTop-ε*(radial highTop-2*η-ρ) := by
  have hh := criticalReferenceLiftHeight_top P x
  have hm := mul_le_mul_of_nonneg_left hμ P.positive_step.le
  unfold parameterReferenceLiftHeight
  linarith only [hh,hm]

set_option maxHeartbeats 1800000 in
/-- A negative height-parameter derivative lifts the entire lower
edge strictly above zero on the precritical side. Top and vertical
margins use the same parameterized reference on this band. -/
theorem shiftedPhysicalHeight_strict_precritical
    (T : PhysicalSheetInput→PhysicalSheetInput) (k : ℕ) (δ ν μc μ : ℝ)
    {ε η ρ D e a b : ℝ} (param : GoodParameters ε η ρ)
    (hμ : -ρ≤μ) (hBefore : μ<μc)
    (hD : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤D)
    {l : ℝ→ℝ} (hl : Differentiable ℝ l) (hℓ : ∀ θ, |l θ|≤a) (hℓ₁ : ∀ θ, |deriv l θ|≤b) (ha : a≤1)
    (hParamBudget : e+(a+b)*e<ε)
    (hTopBudget : e+(2+ε*D)*a<ε*(radial highTop-2*η-ρ))
    (hVerticalBudget : e+(a+b)*e<1-ε*D)
    (hCritical : ∀ x θ, |x|≤1/2 → 0≤ shiftedPhysicalHeight T (movingBarrierGraph l) μc ν x θ 0)
    (hSmooth : ∀ m x θ w, m∈Icc μ μc → |x|≤1/2 → w∈Icc 0 highTop →
      DifferentiableAt ℝ T (shiftedPhysicalInput (movingBarrierGraph l) m ν x θ w))
    (h0 : ∀ x θ w, |x|≤1/2 → w∈Icc 0 highTop →
      let p := shiftedPhysicalInput (movingBarrierGraph l) μ ν x θ w
      ‖T p-(physicalSheetMap (physicalReferenceFamily k δ ε η)) p‖≤e)
    (h1 : ∀ m x θ w, m∈Icc μ μc → |x|≤1/2 → w∈Icc 0 highTop →
      let p := shiftedPhysicalInput (movingBarrierGraph l) m ν x θ w
      ‖fderiv ℝ T p-fderiv ℝ (physicalSheetMap (physicalReferenceFamily k δ ε η)) p‖≤e) :
    let χ := ε-e-(a+b)*e
    ∀ x θ w, |x|≤1/2 → w∈Icc 0 highTop →
      χ*(μc-μ)≤ shiftedPhysicalHeight T (movingBarrierGraph l) μ ν x θ w ∧
      shiftedPhysicalHeight T (movingBarrierGraph l) μ ν x θ w∈Ioo 0 highTop := by
  dsimp only
  let χ := ε-e-(a+b)*e
  have hχ : 0<χ := by dsimp [χ]; linarith only [hParamBudget]
  have hχμ : 0<χ*(μc-μ) := mul_pos hχ (sub_pos.mpr hBefore)
  have hH : 0<highTop := by norm_num
  have hZero : (0:ℝ)∈Icc 0 highTop := ⟨le_rfl,hH.le⟩
  have hTop : highTop∈Icc 0 highTop := ⟨hH.le,le_rfl⟩
  have hm : μ∈Icc μ μc := ⟨le_rfl,hBefore.le⟩
  have hmc : μc∈Icc μ μc := ⟨hBefore.le,le_rfl⟩
  intro x θ w hx hw
  let f (m : ℝ) := shiftedPhysicalHeight T (movingBarrierGraph l) m ν x θ 0
  let g (m : ℝ) := f m+χ*m
  have hpar (m : ℝ) (hm : m∈Icc μ μc) :
      DifferentiableAt ℝ f m ∧ deriv f m ≤ -χ := by
    have hh := shiftedPhysicalHeight_parameter_upper T k δ ε η m ν x θ 0 hl hℓ hℓ₁
      (hSmooth m x θ 0 hm hx hZero) (h1 m x θ 0 hm hx hZero)
    exact ⟨hh.1,hh.2.trans_eq (by unfold χ; ring)⟩
  have hg (m : ℝ) (hm : m∈Icc μ μc) : HasDerivAt g (deriv f m+χ) m := by
    simpa only [mul_one] using ((hpar m hm).1.hasDerivAt.add ((hasDerivAt_id m).const_mul χ))
  have hanti : AntitoneOn g (Icc μ μc) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun m hm => (hg m hm).continuousAt.continuousWithinAt)
      (fun m hm => (hg m (interior_subset hm)).differentiableAt.differentiableWithinAt)
      (fun m hm => by rw [(hg m (interior_subset hm)).deriv]; linarith [(hpar m (interior_subset hm)).2])
  have hB : χ*(μc-μ)≤f μ := by
    have hh := hanti hm hmc hBefore.le
    change f μc+χ*μc≤f μ+χ*μ at hh
    have h0 := hCritical x θ hx
    change 0≤f μc at h0
    linarith only [hh,h0]
  let G := shiftedPhysicalHeight T (movingBarrierGraph l) μ ν x θ
  have hVertical (z : ℝ) (hz : z∈Icc 0 highTop) :
      DifferentiableAt ℝ G z ∧ 0<deriv G z := by
    have hp := shiftedPhysicalInput_height_mem hℓ ha μ ν x θ z hz
    have hed := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hD _ hp)) param.positive_step.le
    have hh := shiftedPhysicalHeight_vertical_lower T k δ ε η μ ν x θ z hl hℓ hℓ₁
      (hSmooth μ x θ z hm hx hz) (h1 μ x θ z hm hx hz)
    have hed' : ε*deriv radial (z+movingBarrierGraph l (x,θ))≤ε*D := hed
    exact ⟨hh.1,by linarith only [hh.2,hed',hVerticalBudget]⟩
  have hmono : MonotoneOn G (Icc 0 highTop) :=
    (strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun z hz => (hVertical z hz).1.continuousAt.continuousWithinAt)
      (fun z hz => (hVertical z (interior_subset hz)).2)).monotoneOn
  have htop : G highTop<highTop := by
    have hh := shiftedPhysicalHeight_parameter_value_error T k δ ε η μ ν x θ highTop
      param.positive_step.le hD hl hℓ hℓ₁ ha hTop (h0 x θ highTop hx hTop)
    change |G highTop-parameterReferenceLiftHeight ε η μ x highTop|≤_ at hh
    linarith only [(abs_le.mp hh).2,parameterReferenceLiftHeight_top param hμ x,hTopBudget]
  have hb' : χ*(μc-μ)≤G w := hB.trans (hmono hZero hw hw.1)
  exact ⟨hb',hχμ.trans_le hb',(hmono hw hTop hw.2).trans_lt htop⟩

#print axioms shiftedPhysicalHeight_parameter_value_error
#print axioms shiftedPhysicalHeight_strict_precritical

end
end BasinCrisis
