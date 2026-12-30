import NT.DynamicalSystems.BasinCrisis.MovingBarrierSmallSlope
import NT.DynamicalSystems.BasinCrisis.SheetChartJetBounds

set_option maxSynthPendingDepth 25
set_option synthInstance.maxHeartbeats 300000

namespace BasinCrisis

open Set Function Real
open scoped Topology
noncomputable section

theorem barrierAxisCoefficientDD_jet_error (F R : BarrierRealState→BarrierRealState)
    (hF : ContDiff ℝ 3 F) (hR : ContDiff ℝ 3 R)
    (P : BarrierRealState→L[ℝ]ℝ) (hP : ‖P‖≤1) (θ e : ℝ)
    (h : ‖iteratedFDeriv ℝ 3 (F-R) (barrierAxisPoint θ)‖≤e) :
    ‖barrierAxisCoefficientDD F P θ-barrierAxisCoefficientDD R P θ‖≤e := by
  have hEquality : sheetSecond (F-R)=sheetSecond F-sheetSecond R :=
    funext (chart_second_sub (hF.of_le (by norm_num)) (hR.of_le (by norm_num)))
  have hFc : ContDiff ℝ 1 (sheetSecond F) :=
    (hF.fderiv_right (m:=2) (by norm_num)).fderiv_right (by norm_num)
  have hRc : ContDiff ℝ 1 (sheetSecond R) :=
    (hR.fderiv_right (m:=2) (by norm_num)).fderiv_right (by norm_num)
  have hDiff :
      barrierAxisCoefficientDD (F-R) P θ =
        barrierAxisCoefficientDD F P θ-barrierAxisCoefficientDD R P θ := by
    unfold barrierAxisCoefficientDD
    rw [hEquality,fderiv_sub (hFc.differentiable_one _) (hRc.differentiable_one _),
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,map_sub]
  rw [←hDiff]
  apply barrierAxisCoefficientDD_bound (F-R) P hP θ e
  rw [←norm_iteratedFDeriv_fderiv,←norm_iteratedFDeriv_fderiv,←norm_iteratedFDeriv_fderiv,
    norm_iteratedFDeriv_zero] at h
  exact h

/-- All three small-slope bounds for the same contact equation.
Only the horizontal-to-height third jet needs to be small;
the third jet contributing to the multiplier can stay bounded. -/
theorem moving_barrier_from_small_axis_forcing
    (F ref : BarrierRealState→BarrierRealState) (α mult0 e M : ℝ)
    (hF : ContDiff ℝ 3 F) (hRef : ContDiff ℝ 3 ref)
    (hAxis : CriticalBarrierAxis F α)
    (hDeck : ∀ p, F (p+barrierPhaseUnit)=F p+barrierPhaseUnit)
    (hmult0 : 3≤ mult0) (he : 0≤e) (he₁ : e≤1) (hM : 1≤M)
    (hRefmult : ∀ θ, movingBarrierMultiplier ref θ=mult0)
    (hRefd : ∀ θ, movingBarrierForcing ref θ=0)
    (hNear₁ : ∀ θ, ‖fderiv ℝ F (barrierAxisPoint θ)-fderiv ℝ ref (barrierAxisPoint θ)‖≤e)
    (hNear₂ : ∀ θ, ‖sheetSecond F (barrierAxisPoint θ)-sheetSecond ref (barrierAxisPoint θ)‖≤e)
    (hNear₃ : ∀ θ, ‖iteratedFDeriv ℝ 3 (F-ref) (barrierAxisPoint θ)‖≤e)
    (h₂ : ∀ θ, ‖sheetSecond F (barrierAxisPoint θ)‖≤M)
    (h₃ : ∀ θ, ‖fderiv ℝ (sheetSecond F) (barrierAxisPoint θ)‖≤M) :
    let T : MovingBarrierSeriesMajorants (Real.exp (-Real.log 2)) (M+M^2) := {}
    ∃ l : ℝ→ℝ, Periodic l 1 ∧ ContDiff ℝ 2 l ∧
      (∀ θ, movingBarrierMultiplier F θ*l (θ+α)=l θ+movingBarrierForcing F θ) ∧
      (∀ θ, ‖l θ‖≤e*∑' n,T.term n) ∧ (∀ θ, ‖deriv l θ‖≤e*∑' n,T.first n) ∧
      (∀ θ, ‖deriv (deriv l) θ‖≤e*∑' n,T.second n) ∧
      ∀ θ, shiftedFeedbackHeight F (movingBarrierGraph l) 0 θ 0=0 ∧
        HasDerivAt (fun z => shiftedFeedbackHeight F (movingBarrierGraph l) z θ 0) 0 0 := by
  dsimp only
  let mult := barrierAxisCoefficient F barrierHorizontalRead
  let mult₁ := barrierAxisCoefficientD F barrierHorizontalRead
  let mult₂ := barrierAxisCoefficientDD F barrierHorizontalRead
  let d := barrierAxisCoefficient F barrierHeightRead
  let d₁ := barrierAxisCoefficientD F barrierHeightRead
  let d₂ := barrierAxisCoefficientDD F barrierHeightRead
  let g := fun θ => Real.log (mult θ)
  let g₁ := fun θ => mult₁ θ / mult θ
  let g₂ := fun θ => mult₂ θ / mult θ - (g₁ θ)^2
  have hF₂ : ContDiff ℝ 2 F := hF.of_le (by norm_num)
  have hR₂ : ContDiff ℝ 2 ref := hRef.of_le (by norm_num)
  have hmD (θ : ℝ) : HasDerivAt mult (mult₁ θ) θ := barrierAxisCoefficient_hasDerivAt F _ hF₂ θ
  have hmDD (θ : ℝ) : HasDerivAt mult₁ (mult₂ θ) θ := barrierAxisCoefficientD_hasDerivAt F _ hF θ
  have hdD (θ : ℝ) : HasDerivAt d (d₁ θ) θ := barrierAxisCoefficient_hasDerivAt F _ hF₂ θ
  have hdDD (θ : ℝ) : HasDerivAt d₁ (d₂ θ) θ := barrierAxisCoefficientD_hasDerivAt F _ hF θ
  have hm (θ : ℝ) : 2≤ mult θ := by
    have hh := barrierAxisCoefficient_error F ref barrierHorizontalRead barrierHorizontalRead_norm θ e (hNear₁ θ)
    change ‖mult θ-movingBarrierMultiplier ref θ‖≤e at hh
    rw [hRefmult,Real.norm_eq_abs] at hh
    linarith [(abs_le.mp hh).1]
  have hm₀ (θ : ℝ) : 0< mult θ := (by norm_num : (0:ℝ)<2).trans_le (hm θ)
  have hgD (θ : ℝ) : HasDerivAt g (g₁ θ) θ := (hmD θ).log (hm₀ θ).ne'
  have hgDD (θ : ℝ) : HasDerivAt g₁ (g₂ θ) θ := by
    apply ((hmDD θ).div (hmD θ) (hm₀ θ).ne').congr_deriv
    unfold g₂ g₁
    field_simp [(hm₀ θ).ne']
  have hgC : Continuous g₂ := by
    have hmc : Continuous mult := continuous_iff_continuousAt.mpr fun t => (hmD t).continuousAt
    have hm₁c : Continuous mult₁ := continuous_iff_continuousAt.mpr fun t => (hmDD t).continuousAt
    unfold g₂ g₁
    exact ((barrierAxisCoefficientDD_continuous F _ hF).div hmc (fun t => (hm₀ t).ne')).sub
      ((hm₁c.div hmc (fun t => (hm₀ t).ne')).pow 2)
  have hDiff := hF.differentiable (by norm_num)
  have hgP : Periodic g 1 := fun t => congrArg Real.log
    (barrierAxisCoefficient_periodic F barrierHorizontalRead hDiff hDeck t)
  have hdP : Periodic d 1 := barrierAxisCoefficient_periodic F _ hDiff hDeck
  have hdiv (t z : ℝ) (hz : ‖z‖≤M) : ‖z/mult t‖≤M := by
    rw [norm_div,Real.norm_of_nonneg (hm₀ t).le]
    exact (div_le_self (norm_nonneg _) ((by norm_num : (1:ℝ)≤2).trans (hm t))).trans hz
  have hg₁ (t : ℝ) : ‖g₁ t‖≤M := by
    apply hdiv
    have hh := barrierAxisCoefficientD_error F (0:BarrierRealState→BarrierRealState)
      barrierHorizontalRead barrierHorizontalRead_norm t M (by simpa [sheetSecond] using h₂ t)
    simpa [mult₁,barrierAxisCoefficientD,sheetSecond] using hh
  have hg₂ (t : ℝ) : ‖g₂ t‖≤M+M^2 := by
    apply (norm_sub_le _ _).trans
    exact add_le_add (hdiv t _ (barrierAxisCoefficientDD_bound F _ barrierHorizontalRead_norm t M (h₃ t)))
      (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hg₁ t) 2)
  have href₀ : barrierAxisCoefficient ref barrierHeightRead=fun _ => 0 := funext hRefd
  have href₁ : barrierAxisCoefficientD ref barrierHeightRead=fun _ => 0 := by
    funext t
    have hz := barrierAxisCoefficient_hasDerivAt ref barrierHeightRead hR₂ t
    rw [href₀] at hz
    exact hz.unique (hasDerivAt_const t 0)
  have href₂ : barrierAxisCoefficientDD ref barrierHeightRead=fun _ => 0 := by
    funext t
    have hz := barrierAxisCoefficientD_hasDerivAt ref barrierHeightRead hRef t
    rw [href₁] at hz
    exact hz.unique (hasDerivAt_const t 0)
  have hd₀ (t : ℝ) : ‖d t‖≤e := by
    have hh := barrierAxisCoefficient_error F ref _ barrierHeightRead_norm t e (hNear₁ t)
    rwa [href₀,sub_zero] at hh
  have hd₁ (t : ℝ) : ‖d₁ t‖≤e := by
    have hh := barrierAxisCoefficientD_error F ref _ barrierHeightRead_norm t e (hNear₂ t)
    rwa [href₁,sub_zero] at hh
  have hd₂ (t : ℝ) : ‖d₂ t‖≤e := by
    have hh := barrierAxisCoefficientDD_jet_error F ref hF hRef _ barrierHeightRead_norm t e (hNear₃ t)
    rwa [href₂,sub_zero] at hh
  have hMM : M≤M+M^2 := le_add_of_nonneg_right (sq_nonneg _)
  obtain ⟨l,hP,hC,hEq,h₀,h₁,h₂⟩ := moving_barrier_slope_c2_small α (Real.log 2) (M+M^2) e
    (Real.log_pos (by norm_num)) (hM.trans hMM) he hgP hdP
    (fun t => Real.log_le_log (by norm_num) (hm t)) hgD hgDD hgC hdD hdDD
    (barrierAxisCoefficientDD_continuous F _ hF) (fun t => (hg₁ t).trans hMM) hg₂ hd₀ hd₁ hd₂
  have hSlope (t : ℝ) : movingBarrierMultiplier F t*l (t+α)=l t+movingBarrierForcing F t := by
    have h := hEq t
    change Real.exp (Real.log (mult t))*l (t+α)=l t+d t at h
    rwa [Real.exp_log (hm₀ t)] at h
  exact ⟨l,hP,hC,hSlope,h₀,h₁,h₂,hAxis.bottom_double_zero (hC.differentiable (by norm_num)) hSlope⟩

#print axioms barrierAxisCoefficientDD_jet_error
#print axioms moving_barrier_from_small_axis_forcing

end
end BasinCrisis
