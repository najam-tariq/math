import NT.DynamicalSystems.BasinCrisis.MovingBarrierReferenceMargins

namespace BasinCrisis

open Set Real
noncomputable section

private theorem movingBarrier_shifted_input_height_mem {l : ℝ→ℝ} {a : ℝ}
    (hℓ : ∀ θ, |l θ|≤a) (ha : a≤1) (x θ w : ℝ) (hw : w∈Icc 0 highTop) :
    w+movingBarrierGraph l (x,θ)∈Icc (-2:ℝ) 2 := by
  have hval : |movingBarrierGraph l (x,θ)|≤a := by
    rw [movingBarrierGraph,abs_mul]
    exact (mul_le_mul (movingBarrierProfile_abs_global x) (hℓ θ) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hl := abs_le.mp (hval.trans ha)
  have htop : highTop≤1 := by norm_num
  exact ⟨by linarith [hw.1,hl.1],by linarith [hw.2,hl.2]⟩

/-- Compare values of the shifted height with the unshifted
reference on the same normalized rectangle. -/
theorem shiftedFeedbackHeight_reference_value_error
    (F : BarrierRealState→BarrierRealState) (k : ℕ) (δ ν ε η : ℝ)
    {D e a b : ℝ} (hε : 0 ≤ ε) (hD : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤D)
    {l : ℝ→ℝ} (hl : Differentiable ℝ l) (hℓ : ∀ θ, |l θ|≤a) (hℓ₁ : ∀ θ, |deriv l θ|≤b)
    (ha : a≤1) (x θ w : ℝ) (hw : w∈Icc 0 highTop)
    (hNear : ‖F (barrierUnshift (movingBarrierGraph l) (x,θ,w))-
      referenceRealLift k δ ν ε η 0 (barrierUnshift (movingBarrierGraph l) (x,θ,w))‖≤e) :
    |shiftedFeedbackHeight F (movingBarrierGraph l) x θ w-criticalReferenceLiftHeight ε η x w| ≤
      e+(2+ε*D)*a := by
  let d := movingBarrierGraph l
  let p := barrierUnshift d (x,θ,w)
  let q := F p
  let ref := referenceRealLift k δ ν ε η 0
  have h₀ : |q.2.2-criticalReferenceLiftHeight ε η x p.2.2|≤e := by
    have hh := (norm_snd_le (q-ref p).2).trans ((norm_snd_le _).trans hNear)
    change ‖q.2.2-(ref p).2.2‖≤e at hh
    rw [Real.norm_eq_abs,criticalReferenceLiftHeight_eq] at hh
    exact hh
  have h₁ : |criticalReferenceLiftHeight ε η x p.2.2-criticalReferenceLiftHeight ε η x w|≤
      (1+ε*D)*a := by
    have hp := movingBarrier_shifted_input_height_mem hℓ ha x θ w hw
    have hw₂ : w∈Icc (-2:ℝ) 2 := ⟨by linarith [hw.1],hw.2.trans (by norm_num)⟩
    have h := criticalReferenceLiftHeight_height_error (η:=η) hε hD x hp hw₂
    have hD₀ : 0≤D := (abs_nonneg _).trans (hD 0 (by norm_num))
    apply h.trans
    rw [add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left (movingBarrierGraph_value_derivative_bounds hl hℓ hℓ₁ _).1
      (by positivity)
  have h₂ : |d (q.1,q.2.1)|≤a := (movingBarrierGraph_value_derivative_bounds hl hℓ hℓ₁ _).1
  change |q.2.2-d (q.1,q.2.1)-criticalReferenceLiftHeight ε η x w|≤_
  have e₁ : q.2.2-d (q.1,q.2.1)-criticalReferenceLiftHeight ε η x w =
      (q.2.2-criticalReferenceLiftHeight ε η x p.2.2) +
      (criticalReferenceLiftHeight ε η x p.2.2-criticalReferenceLiftHeight ε η x w)-
      d (q.1,q.2.1) := by ring
  rw [e₁]
  exact ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h₀ h₁)) h₂)).trans_eq (by ring)

/-- A derivative error from the reference controls the entire
shifted height derivative, including the two outgoing base terms. -/
theorem shiftedFeedbackHeight_reference_vertical_lower
    (F : BarrierRealState→BarrierRealState) (k : ℕ) (δ ν ε η : ℝ)
    {D e a b : ℝ} (hε : 0 ≤ ε) (hD : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤D)
    {l : ℝ→ℝ} (hl : Differentiable ℝ l) (hℓ : ∀ θ, |l θ|≤a) (hℓ₁ : ∀ θ, |deriv l θ|≤b)
    (ha : a≤1) (x θ w : ℝ) (hw : w∈Icc 0 highTop)
    (hF : DifferentiableAt ℝ F (barrierUnshift (movingBarrierGraph l) (x,θ,w)))
    (hNear : ‖fderiv ℝ F (barrierUnshift (movingBarrierGraph l) (x,θ,w))-
      fderiv ℝ (referenceRealLift k δ ν ε η 0) (barrierUnshift (movingBarrierGraph l) (x,θ,w))‖≤e) :
    DifferentiableAt ℝ (shiftedFeedbackHeight F (movingBarrierGraph l) x θ) w ∧
      1-ε*D-e-(a+b)*e ≤ deriv (shiftedFeedbackHeight F (movingBarrierGraph l) x θ) w := by
  let d := movingBarrierGraph l
  let p := barrierUnshift d (x,θ,w)
  let v := fderiv ℝ F p barrierHeightUnit
  let R := fderiv ℝ (referenceRealLift k δ ν ε η 0) p
  have hu : ‖barrierHeightUnit‖=1 := by norm_num [barrierHeightUnit,Prod.norm_def]
  have he := ((fderiv ℝ F p-R).le_opNorm barrierHeightUnit).trans
    (mul_le_mul_of_nonneg_right hNear (norm_nonneg _))
  rw [hu,mul_one,ContinuousLinearMap.sub_apply,referenceRealLift_vertical_column] at he
  have hbase : ‖(v.1,v.2.1)‖≤e := by
    have h₁ := (norm_fst_le (v-(0,0,1-ε*deriv radial p.2.2))).trans he
    have h₂ := (norm_fst_le (v-(0,0,1-ε*deriv radial p.2.2)).2).trans
      ((norm_snd_le (v-(0,0,1-ε*deriv radial p.2.2))).trans he)
    change ‖v.1-0‖≤e at h₁
    change ‖v.2.1-0‖≤e at h₂
    rw [sub_zero] at h₁ h₂
    exact max_le h₁ h₂
  have hy : 1-ε*D-e ≤ v.2.2 := by
    have hh := (norm_snd_le (v-(0,0,1-ε*deriv radial p.2.2)).2).trans
      ((norm_snd_le (v-(0,0,1-ε*deriv radial p.2.2))).trans he)
    change ‖v.2.2-(1-ε*deriv radial p.2.2)‖≤e at hh
    rw [Real.norm_eq_abs] at hh
    have hp := movingBarrier_shifted_input_height_mem hℓ ha x θ w hw
    have hrad := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hD _ hp)) hε
    change ε*deriv radial p.2.2 ≤ ε*D at hrad
    linarith only [(abs_le.mp hh).1,hrad]
  have hdiff : Differentiable ℝ d :=
    ((movingBarrierProfile_contDiff 1).differentiable_one.comp differentiable_fst).mul
      (hl.comp differentiable_snd)
  have hb := (hdiff ((F p).1,(F p).2.1)).hasFDerivAt
  exact ⟨(shiftedFeedbackHeight_hasDerivAt hF.hasFDerivAt hb).differentiableAt,
    shiftedFeedbackHeight_deriv_bound hF.hasFDerivAt hb hy
      (movingBarrierGraph_value_derivative_bounds hl hℓ hℓ₁ _).2 hbase⟩

set_option maxHeartbeats 1600000 in
/-- The local curvature margin, explicit compact off-axis margin,
inward upper edge, and full vertical feedback margin imply critical
trapping on a fundamental horizontal interval. -/
theorem reference_margin_shifted_trapping
    (F : BarrierRealState→BarrierRealState) (k : ℕ) (δ ν : ℝ) {ε η ρ : ℝ}
    (param : GoodParameters ε η ρ) {α : ℝ} (hAxis : CriticalBarrierAxis F α) (hF : ContDiff ℝ 2 F)
    {l : ℝ→ℝ} (hl : ContDiff ℝ 2 l)
    (hSlope : ∀ θ, movingBarrierMultiplier F θ*l (θ+α)=l θ+movingBarrierForcing F θ)
    {r a b c B M κ D e : ℝ}
    (hr : 0 < r) (hr₁ : r ≤ 1/2)
    (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hb : 0 ≤ b) (hc : 0 ≤ c) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hℓ : ∀ θ, |l θ|≤a) (hℓ₁ : ∀ θ, |deriv l θ|≤b)
    (hℓ₂ : ∀ θ, |deriv (deriv l) θ|≤c)
    (hDF : ∀ θ z, |z|≤r → ‖fderiv ℝ F (movingBarrierBottomInput l θ z)‖≤B)
    (hDD : ∀ θ z, |z|≤r → ‖sheetSecond F (movingBarrierBottomInput l θ z)‖≤M)
    (hκ : ∀ θ z, |z|≤r →
      κ ≤ (sheetSecond F (movingBarrierBottomInput l θ z) barrierHorizontalUnit barrierHorizontalUnit).2.2)
    (hD : ∀ z ∈ Icc (-2:ℝ) 2, |deriv radial z|≤D)
    (hBudgetFar : e+(2+ε*D)*a ≤ (ε*η*(1-Real.cos ((2*Real.pi)*r)))/2)
    (hBudgetTop : e+(2+ε*D)*a < ε*(radial highTop-2*η))
    (hBudgetVertical : e+(a+b)*e < 1-ε*D)
    (h0 : ∀ x θ w, |x|≤1/2 → w∈Icc 0 highTop →
      let p := barrierUnshift (movingBarrierGraph l) (x,θ,w)
      ‖F p-referenceRealLift k δ ν ε η 0 p‖ ≤ e)
    (h1 : ∀ x θ w, |x|≤1/2 → w∈Icc 0 highTop →
      let p := barrierUnshift (movingBarrierGraph l) (x,θ,w)
      ‖fderiv ℝ F p-fderiv ℝ (referenceRealLift k δ ν ε η 0) p‖≤e) :
    let C := 2*Real.pi
    let S := M+B*C*a
    let m := κ-2*M*a-B*C*a-(C*B^2+S)*a-2*B^2*b-(B*r)*(c*B^2+b*S)
    0 < m →
    (∃ q : ℝ, 0 < q ∧ ∀ x θ, |x|≤1/2 → q*x^2 ≤ shiftedFeedbackHeight F (movingBarrierGraph l) x θ 0) ∧
    ∀ x θ w, |x|≤1/2 → w∈Icc 0 highTop →
      shiftedFeedbackHeight F (movingBarrierGraph l) x θ w∈Ico 0 highTop ∧
      (shiftedFeedbackHeight F (movingBarrierGraph l) x θ w=0 ↔ x=0 ∧ w=0) := by
  dsimp only
  intro hm
  let R (x θ : ℝ) := shiftedFeedbackHeight F (movingBarrierGraph l) x θ 0
  let C := 2*Real.pi
  let S := M+B*C*a
  let m := κ-2*M*a-B*C*a-(C*B^2+S)*a-2*B^2*b-(B*r)*(c*B^2+b*S)
  let far := ε*η*(1-Real.cos ((2*Real.pi)*r))
  have hlD := hl.differentiable (by norm_num)
  have hSecond := movingBarrierBottom_uniform_second_lower hF hAxis hl hr.le ha ha₁ hb hc hB hM
    hℓ hℓ₁ hℓ₂ hDF hDD hκ
  have hlocal (x θ : ℝ) (hx : |x|≤r) : m/2*x^2 ≤ R x θ := by
    have hJ : ContDiff ℝ 2 (fun z : ℝ => (z,θ,(0:ℝ))) := by fun_prop
    have hC : ContDiff ℝ 2 (fun z => R z θ) :=
      (((barrierShift_contDiff (movingBarrierGraph_contDiff hl)).comp
        (hF.comp ((barrierUnshift_contDiff (movingBarrierGraph_contDiff hl)).comp hJ))).snd.snd)
    have hD₁ := hC.differentiable (by norm_num)
    have hD₂ := hC.differentiable_deriv_two
    have h0' := hAxis.bottom_double_zero hlD hSlope θ
    exact barrier_residual_quadratic (R:=fun z => R z θ) hr.le h0'.1 h0'.2.deriv
      (fun z _ => (hD₁ z).hasDerivAt) (fun z _ => (hD₂ z).hasDerivAt)
      (fun z hz => hSecond θ z (abs_le.mpr hz)) x (abs_le.mp hx)
  obtain ⟨hFarPos,hFar⟩ := criticalReferenceLiftHeight_far_margin param.positive_step param.positive_forcing hr hr₁
  have hH : 0<highTop := by norm_num
  have h0H : (0:ℝ)∈Icc 0 highTop := ⟨le_rfl,hH.le⟩
  obtain ⟨q,hq,hBot⟩ := barrier_residual_global (R:=R)
    (Rref:=fun x (_ : ℝ) => criticalReferenceLiftHeight ε η x 0)
    (by norm_num : (0:ℝ)<1/2) hm hFarPos hlocal
    (fun x θ hx hx₁ => hFar x hx.le hx₁)
    (fun x θ _ hx => (shiftedFeedbackHeight_reference_value_error F k δ ν ε η param.positive_step.le
      hD hlD hℓ hℓ₁ ha₁ x θ 0 h0H (h0 x θ 0 hx h0H)).trans hBudgetFar)
  refine ⟨⟨q,hq,hBot⟩,?_⟩
  have hTopBand : highTop∈Icc 0 highTop := ⟨hH.le,le_rfl⟩
  let G := shiftedFeedbackHeight F (movingBarrierGraph l)
  have htop (x θ : ℝ) (hx : |x|≤1/2) : G x θ highTop<highTop := by
    have h := shiftedFeedbackHeight_reference_value_error F k δ ν ε η param.positive_step.le
      hD hlD hℓ hℓ₁ ha₁ x θ highTop hTopBand (h0 x θ highTop hx hTopBand)
    change |G x θ highTop-criticalReferenceLiftHeight ε η x highTop|≤_ at h
    linarith only [(abs_le.mp h).2,hBudgetTop,criticalReferenceLiftHeight_top param x]
  have hShift (x θ w : ℝ) (hx : |x|≤1/2) (hw : w∈Icc 0 highTop) :
      DifferentiableAt ℝ (G x θ) w ∧ 1-ε*D-e-(a+b)*e ≤ deriv (G x θ) w :=
    shiftedFeedbackHeight_reference_vertical_lower F k δ ν ε η param.positive_step.le hD hlD hℓ hℓ₁ ha₁
      x θ w hw (hF.differentiable (by norm_num) _) (h1 x θ w hx hw)
  have hPos : 0<1-ε*D-e-(a+b)*e := by linarith only [hBudgetVertical]
  exact shifted_barrier_band hH hq hBot (hAxis.bottom_zero l) htop
    (fun x θ w hx hw => (hShift x θ w hx hw).1)
    (fun x θ w hx hw => hPos.trans_le (hShift x θ w hx ⟨hw.1.le,hw.2.le⟩).2)

#print axioms shiftedFeedbackHeight_reference_value_error
#print axioms shiftedFeedbackHeight_reference_vertical_lower
#print axioms reference_margin_shifted_trapping

end
end BasinCrisis
