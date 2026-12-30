import NT.DynamicalSystems.BasinCrisis.MovingBarrierContact
import NT.DynamicalSystems.BasinCrisis.MovingBarrierSlopeSeries
import NT.DynamicalSystems.BasinCrisis.ReferenceLiftRobustCone
import NT.DynamicalSystems.BasinCrisis.SheetSecondChain
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option maxSynthPendingDepth 25
set_option synthInstance.maxHeartbeats 300000

namespace BasinCrisis

open Set Function Real
noncomputable section

abbrev barrierPhaseUnit : BarrierRealState := (0,1,0)

def barrierAxisPoint (θ : ℝ) : BarrierRealState := (0,θ,0)

def barrierHorizontalRead : BarrierRealState →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ (ℝ×ℝ)

def barrierHeightRead : BarrierRealState →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ))

theorem barrierHorizontalRead_norm : ‖barrierHorizontalRead‖ ≤ 1 :=
  ContinuousLinearMap.norm_fst_le _ _ _

theorem barrierHeightRead_norm : ‖barrierHeightRead‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro p
  change ‖p.2.2‖ ≤ 1*‖p‖
  rw [one_mul]
  exact (norm_snd_le _).trans (norm_snd_le _)

def barrierAxisCoefficient (F : BarrierRealState→BarrierRealState)
    (P : BarrierRealState →L[ℝ] ℝ) (θ : ℝ) : ℝ :=
  P (fderiv ℝ F (barrierAxisPoint θ) barrierHorizontalUnit)

def barrierAxisCoefficientD (F : BarrierRealState→BarrierRealState)
    (P : BarrierRealState →L[ℝ] ℝ) (θ : ℝ) : ℝ :=
  P (sheetSecond F (barrierAxisPoint θ) barrierPhaseUnit barrierHorizontalUnit)

def barrierAxisCoefficientDD (F : BarrierRealState→BarrierRealState)
    (P : BarrierRealState →L[ℝ] ℝ) (θ : ℝ) : ℝ :=
  P ((fderiv ℝ (sheetSecond F) (barrierAxisPoint θ)) barrierPhaseUnit barrierPhaseUnit barrierHorizontalUnit)

private theorem barrierAxisPoint_hasDerivAt (θ : ℝ) : HasDerivAt barrierAxisPoint barrierPhaseUnit θ :=
  (hasDerivAt_const θ (0:ℝ)).prodMk ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ (0:ℝ)))

theorem barrierAxisCoefficient_hasDerivAt (F : BarrierRealState→BarrierRealState)
    (P : BarrierRealState →L[ℝ] ℝ) (hF : ContDiff ℝ 2 F) (θ : ℝ) :
    HasDerivAt (barrierAxisCoefficient F P) (barrierAxisCoefficientD F P θ) θ := by
  let R := P.comp (ContinuousLinearMap.apply ℝ BarrierRealState barrierHorizontalUnit)
  have h := (hF.fderiv_right (m:=1) (by norm_num)).differentiable_one (barrierAxisPoint θ)
  exact R.hasFDerivAt.comp_hasDerivAt θ (h.hasFDerivAt.comp_hasDerivAt θ (barrierAxisPoint_hasDerivAt θ))

theorem barrierAxisCoefficientD_hasDerivAt (F : BarrierRealState→BarrierRealState)
    (P : BarrierRealState →L[ℝ] ℝ) (hF : ContDiff ℝ 3 F) (θ : ℝ) :
    HasDerivAt (barrierAxisCoefficientD F P) (barrierAxisCoefficientDD F P θ) θ := by
  let R : (BarrierRealState→L[ℝ]BarrierRealState→L[ℝ]BarrierRealState) →L[ℝ] ℝ :=
    (P.comp (ContinuousLinearMap.apply ℝ BarrierRealState barrierHorizontalUnit)).comp
      (ContinuousLinearMap.apply ℝ (BarrierRealState→L[ℝ]BarrierRealState) barrierPhaseUnit)
  have h₂ : ContDiff ℝ 2 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have h₃ : ContDiff ℝ 1 (sheetSecond F) := h₂.fderiv_right (by norm_num)
  change HasDerivAt (fun z => R (sheetSecond F (barrierAxisPoint z)))
    (R ((fderiv ℝ (sheetSecond F) (barrierAxisPoint θ)) barrierPhaseUnit)) θ
  exact R.hasFDerivAt.comp_hasDerivAt θ
    ((h₃.differentiable_one (barrierAxisPoint θ)).hasFDerivAt.comp_hasDerivAt θ (barrierAxisPoint_hasDerivAt θ))

theorem barrierAxisCoefficientDD_continuous (F : BarrierRealState→BarrierRealState)
    (P : BarrierRealState →L[ℝ] ℝ) (hF : ContDiff ℝ 3 F) :
    Continuous (barrierAxisCoefficientDD F P) := by
  let R := ((P.comp (ContinuousLinearMap.apply ℝ BarrierRealState barrierHorizontalUnit)).comp
    (ContinuousLinearMap.apply ℝ (BarrierRealState→L[ℝ]BarrierRealState) barrierPhaseUnit)).comp
    (ContinuousLinearMap.apply ℝ (BarrierRealState→L[ℝ]BarrierRealState→L[ℝ]BarrierRealState) barrierPhaseUnit)
  have h₂ : ContDiff ℝ 2 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have h₃ : ContDiff ℝ 1 (sheetSecond F) := h₂.fderiv_right (by norm_num)
  have haxis : Continuous barrierAxisPoint :=
    continuous_iff_continuousAt.mpr fun θ => (barrierAxisPoint_hasDerivAt θ).continuousAt
  exact R.continuous.comp ((h₃.continuous_fderiv (by norm_num)).comp haxis)

theorem barrierAxisCoefficient_periodic (F : BarrierRealState→BarrierRealState)
    (P : BarrierRealState →L[ℝ] ℝ) (hF : Differentiable ℝ F)
    (hDeck : ∀ p, F (p+barrierPhaseUnit)=F p+barrierPhaseUnit) :
    Periodic (barrierAxisCoefficient F P) 1 := by
  intro θ
  have e : barrierAxisPoint (θ+1)=barrierAxisPoint θ+barrierPhaseUnit := by
    simp [barrierAxisPoint,barrierPhaseUnit,Prod.mk_add_mk]
  unfold barrierAxisCoefficient
  rw [e,fderiv_eq_of_translation F hF _ _ hDeck]

private theorem barrierUnit_horizontal_norm : ‖barrierHorizontalUnit‖=1 := by
  norm_num [barrierHorizontalUnit,Prod.norm_def]
private theorem barrierUnit_phase_norm : ‖barrierPhaseUnit‖=1 := by
  norm_num [barrierPhaseUnit,Prod.norm_def]

theorem barrierAxisCoefficient_error (F G : BarrierRealState→BarrierRealState)
    (P : BarrierRealState→L[ℝ]ℝ) (hP : ‖P‖≤1) (θ e : ℝ)
    (he : ‖fderiv ℝ F (barrierAxisPoint θ)-fderiv ℝ G (barrierAxisPoint θ)‖≤e) :
    ‖barrierAxisCoefficient F P θ-barrierAxisCoefficient G P θ‖≤e := by
  let D := fderiv ℝ F (barrierAxisPoint θ)-fderiv ℝ G (barrierAxisPoint θ)
  have hb := P.le_opNorm (D barrierHorizontalUnit)
  have hD := D.le_opNorm barrierHorizontalUnit
  rw [barrierUnit_horizontal_norm,mul_one] at hD
  calc
    _ = ‖P (D barrierHorizontalUnit)‖ := by unfold D barrierAxisCoefficient; rw [ContinuousLinearMap.sub_apply,map_sub]
    _ ≤ ‖P‖*‖D barrierHorizontalUnit‖ := hb
    _ ≤ ‖D barrierHorizontalUnit‖ := mul_le_of_le_one_left (norm_nonneg _) hP
    _ ≤ e := hD.trans he

theorem barrierAxisCoefficientD_error (F G : BarrierRealState→BarrierRealState)
    (P : BarrierRealState→L[ℝ]ℝ) (hP : ‖P‖≤1) (θ e : ℝ)
    (he : ‖sheetSecond F (barrierAxisPoint θ)-sheetSecond G (barrierAxisPoint θ)‖≤e) :
    ‖barrierAxisCoefficientD F P θ-barrierAxisCoefficientD G P θ‖≤e := by
  let D := sheetSecond F (barrierAxisPoint θ)-sheetSecond G (barrierAxisPoint θ)
  have hD₁ := D.le_opNorm barrierPhaseUnit
  have hD₂ := (D barrierPhaseUnit).le_opNorm barrierHorizontalUnit
  rw [barrierUnit_phase_norm,mul_one] at hD₁
  rw [barrierUnit_horizontal_norm,mul_one] at hD₂
  calc
    _ = ‖P (D barrierPhaseUnit barrierHorizontalUnit)‖ := by
      unfold D barrierAxisCoefficientD
      rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,map_sub]
    _ ≤ ‖P‖ * ‖D barrierPhaseUnit barrierHorizontalUnit‖ := P.le_opNorm _
    _ ≤ ‖D barrierPhaseUnit barrierHorizontalUnit‖ := mul_le_of_le_one_left (norm_nonneg _) hP
    _ ≤ e := hD₂.trans (hD₁.trans he)

theorem barrierAxisCoefficientDD_bound (F : BarrierRealState→BarrierRealState)
    (P : BarrierRealState→L[ℝ]ℝ) (hP : ‖P‖≤1) (θ M : ℝ)
    (hM : ‖fderiv ℝ (sheetSecond F) (barrierAxisPoint θ)‖≤M) :
    ‖barrierAxisCoefficientDD F P θ‖ ≤ M := by
  let D := fderiv ℝ (sheetSecond F) (barrierAxisPoint θ)
  have hB₁ := D.le_opNorm barrierPhaseUnit
  have hB₂ := (D barrierPhaseUnit).le_opNorm barrierPhaseUnit
  have hB₃ := (D barrierPhaseUnit barrierPhaseUnit).le_opNorm barrierHorizontalUnit
  rw [barrierUnit_phase_norm,mul_one] at hB₁ hB₂
  rw [barrierUnit_horizontal_norm,mul_one] at hB₃
  exact ((P.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hP)).trans
    (hB₃.trans (hB₂.trans (hB₁.trans hM)))

set_option maxHeartbeats 1500000 in
/-- Extract and solve the actual contact equation from the
normalized map's first two close jets on the axis and a uniform
cubic bound. The reference has constant horizontal multiplier
and zero horizontal-to-height derivative there. -/
theorem moving_barrier_from_normalized_axis_jets
    (F ref : BarrierRealState→BarrierRealState) (α mult0 e M : ℝ)
    (hF : ContDiff ℝ 3 F) (hRef : ContDiff ℝ 2 ref)
    (hAxis : CriticalBarrierAxis F α)
    (hDeck : ∀ p, F (p+barrierPhaseUnit)=F p+barrierPhaseUnit)
    (hmult0 : 3 ≤ mult0) (he : 0 ≤ e) (he₁ : e ≤ 1) (hM : 1 ≤ M)
    (hRefmult : ∀ θ, movingBarrierMultiplier ref θ=mult0)
    (hRefd : ∀ θ, movingBarrierForcing ref θ=0)
    (hNear₁ : ∀ θ, ‖fderiv ℝ F (barrierAxisPoint θ)-fderiv ℝ ref (barrierAxisPoint θ)‖ ≤ e)
    (hNear₂ : ∀ θ, ‖sheetSecond F (barrierAxisPoint θ)-sheetSecond ref (barrierAxisPoint θ)‖ ≤ e)
    (h₂ : ∀ θ, ‖sheetSecond F (barrierAxisPoint θ)‖ ≤ M)
    (h₃ : ∀ θ, ‖fderiv ℝ (sheetSecond F) (barrierAxisPoint θ)‖ ≤ M) :
    let N := M+M^2
    let q := Real.exp (-Real.log 2)
    let K := ∑' n : ℕ, (1+N*((n:ℝ)+1))*q^(n+1)
    let T : MovingBarrierSeriesMajorants q N := {}
    ∃ l : ℝ→ℝ, Periodic l 1 ∧ ContDiff ℝ 2 l ∧
      (∀ θ, movingBarrierMultiplier F θ*l (θ+α)=l θ+movingBarrierForcing F θ) ∧
      (∀ θ, ‖l θ‖ ≤ e*K) ∧ (∀ θ, ‖deriv l θ‖ ≤ e*K) ∧
      (∀ θ, ‖deriv (deriv l) θ‖ ≤ ∑' n, T.second n) ∧
      ∀ θ, shiftedFeedbackHeight F (movingBarrierGraph l) 0 θ 0=0 ∧
        HasDerivAt (fun z => shiftedFeedbackHeight F (movingBarrierGraph l) z θ 0) 0 0 := by
  dsimp only
  let mult := barrierAxisCoefficient F barrierHorizontalRead
  let mult1 := barrierAxisCoefficientD F barrierHorizontalRead
  let mult2 := barrierAxisCoefficientDD F barrierHorizontalRead
  let f := barrierAxisCoefficient F barrierHeightRead
  let f₁ := barrierAxisCoefficientD F barrierHeightRead
  let f₂ := barrierAxisCoefficientDD F barrierHeightRead
  let g := fun θ => Real.log (mult θ)
  let g₁ := fun θ => mult1 θ / mult θ
  let g₂ := fun θ => mult2 θ / mult θ - (g₁ θ)^2
  have hF₂ : ContDiff ℝ 2 F := hF.of_le (by norm_num)
  have hmultD (θ : ℝ) : HasDerivAt mult (mult1 θ) θ := barrierAxisCoefficient_hasDerivAt F _ hF₂ θ
  have hmultDD (θ : ℝ) : HasDerivAt mult1 (mult2 θ) θ := barrierAxisCoefficientD_hasDerivAt F _ hF θ
  have hmultC : Continuous mult2 := barrierAxisCoefficientDD_continuous F _ hF
  have hfD (θ : ℝ) : HasDerivAt f (f₁ θ) θ := barrierAxisCoefficient_hasDerivAt F _ hF₂ θ
  have hfDD (θ : ℝ) : HasDerivAt f₁ (f₂ θ) θ := barrierAxisCoefficientD_hasDerivAt F _ hF θ
  have hfC : Continuous f₂ := barrierAxisCoefficientDD_continuous F _ hF
  have hmult (θ : ℝ) : 2 ≤ mult θ := by
    have h := barrierAxisCoefficient_error F ref barrierHorizontalRead barrierHorizontalRead_norm θ e (hNear₁ θ)
    change ‖mult θ-movingBarrierMultiplier ref θ‖ ≤ e at h
    rw [hRefmult,Real.norm_eq_abs] at h
    linarith [(abs_le.mp h).1]
  have hmult0' (θ : ℝ) : 0 < mult θ := (by norm_num : (0:ℝ)<2).trans_le (hmult θ)
  have hgD (θ : ℝ) : HasDerivAt g (g₁ θ) θ := (hmultD θ).log (hmult0' θ).ne'
  have hgDD (θ : ℝ) : HasDerivAt g₁ (g₂ θ) θ := by
    apply ((hmultDD θ).div (hmultD θ) (hmult0' θ).ne').congr_deriv
    unfold g₂ g₁
    field_simp [(hmult0' θ).ne']
  have hgC : Continuous g₂ := by
    have hx : Continuous mult := continuous_iff_continuousAt.mpr fun θ => (hmultD θ).continuousAt
    have hx₁ : Continuous mult1 := continuous_iff_continuousAt.mpr fun θ => (hmultDD θ).continuousAt
    unfold g₂ g₁
    exact (hmultC.div hx (fun θ => (hmult0' θ).ne')).sub ((hx₁.div hx (fun θ => (hmult0' θ).ne')).pow 2)
  have hFdiff := hF.differentiable (by norm_num)
  have hmultPer := barrierAxisCoefficient_periodic F barrierHorizontalRead hFdiff hDeck
  have hgPer : Periodic g 1 := fun θ => congrArg Real.log (hmultPer θ)
  have hfPer : Periodic f 1 := barrierAxisCoefficient_periodic F barrierHeightRead hFdiff hDeck
  have hLog (θ : ℝ) : Real.log 2 ≤ g θ := Real.log_le_log (by norm_num) (hmult θ)
  have hmult1B (θ : ℝ) : ‖mult1 θ‖ ≤ M := by
    have hh := barrierAxisCoefficientD_error F (0:BarrierRealState→BarrierRealState)
      barrierHorizontalRead barrierHorizontalRead_norm θ M (by simpa [sheetSecond] using h₂ θ)
    simpa [mult1,barrierAxisCoefficientD,sheetSecond] using hh
  have hmult2B (θ : ℝ) : ‖mult2 θ‖ ≤ M :=
    barrierAxisCoefficientDD_bound F barrierHorizontalRead barrierHorizontalRead_norm θ M (h₃ θ)
  have hf₂B (θ : ℝ) : ‖f₂ θ‖ ≤ M :=
    barrierAxisCoefficientDD_bound F barrierHeightRead barrierHeightRead_norm θ M (h₃ θ)
  have hf₀B (θ : ℝ) : ‖f θ‖ ≤ e := by
    have hh := barrierAxisCoefficient_error F ref barrierHeightRead barrierHeightRead_norm θ e (hNear₁ θ)
    change ‖f θ-movingBarrierForcing ref θ‖≤e at hh
    rwa [hRefd,sub_zero] at hh
  have hf₁B (θ : ℝ) : ‖f₁ θ‖ ≤ e := by
    have e₀ : barrierAxisCoefficient ref barrierHeightRead = fun _ => (0:ℝ) := funext hRefd
    have hz := barrierAxisCoefficient_hasDerivAt ref barrierHeightRead hRef θ
    rw [e₀] at hz
    have hd₀ := hz.unique (hasDerivAt_const θ 0)
    have hh := barrierAxisCoefficientD_error F ref barrierHeightRead barrierHeightRead_norm θ e (hNear₂ θ)
    change ‖f₁ θ-barrierAxisCoefficientD ref barrierHeightRead θ‖≤e at hh
    rwa [hd₀,sub_zero] at hh
  have hdiv (θ z : ℝ) (hz : ‖z‖≤M) : ‖z/mult θ‖≤M := by
    rw [norm_div,Real.norm_of_nonneg (hmult0' θ).le]
    exact (div_le_self (norm_nonneg _) (by linarith [hmult θ])).trans hz
  have hg₁B (θ : ℝ) : ‖g₁ θ‖≤M := hdiv θ _ (hmult1B θ)
  have hg₂B (θ : ℝ) : ‖g₂ θ‖≤M+M^2 := by
    apply (norm_sub_le _ _).trans
    exact add_le_add (hdiv θ _ (hmult2B θ)) (by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hg₁B θ) 2)
  have hMM : M ≤ M+M^2 := le_add_of_nonneg_right (sq_nonneg _)
  obtain ⟨l,hp,hc,hEq,hSmall,hSmall₁,hBound₂⟩ := moving_barrier_slope_c2_mixed α
    (Real.log 2) (M+M^2) e (Real.log_pos (by norm_num)) he (he₁.trans (hM.trans hMM))
    hgPer hfPer hLog hgD hgDD hgC hfD hfDD hfC (fun θ => (hg₁B θ).trans hMM) hg₂B
    hf₀B hf₁B (fun θ => (hf₂B θ).trans hMM)
  have hSlope (θ : ℝ) : movingBarrierMultiplier F θ*l (θ+α)=l θ+movingBarrierForcing F θ := by
    have hh := hEq θ
    change Real.exp (Real.log (mult θ))*l (θ+α)=l θ+f θ at hh
    rwa [Real.exp_log (hmult0' θ)] at hh
  exact ⟨l,hp,hc,hSlope,hSmall,hSmall₁,hBound₂,
    hAxis.bottom_double_zero (hc.differentiable (by norm_num)) hSlope⟩

#print axioms barrierAxisCoefficientD_error
#print axioms moving_barrier_from_normalized_axis_jets

end
end BasinCrisis
