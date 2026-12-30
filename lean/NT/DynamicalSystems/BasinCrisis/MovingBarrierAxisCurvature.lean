import NT.DynamicalSystems.BasinCrisis.MovingBarrierSecondContact
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace BasinCrisis

open Set Filter Function
open scoped Topology
noncomputable section

private theorem barrierHorizontalUnit_norm : ‖barrierHorizontalUnit‖=1 := by
  norm_num [barrierHorizontalUnit,Prod.norm_def]

/-- There is no loss proportional to the second phase derivative
of the slope at the axis. The two remaining errors are proportional
to its value and its first phase derivative. -/
theorem CriticalBarrierAxis.bottom_second_lower_at_axis
    {F : BarrierRealState→BarrierRealState} {α : ℝ} (hF : CriticalBarrierAxis F α)
    (hC : ContDiff ℝ 2 F) {l : ℝ→ℝ} (hl : ContDiff ℝ 2 l)
    (θ : ℝ) {B M a b κ : ℝ} (_ha : 0 ≤ a) (ha₁ : a ≤ 1) (hb : 0 ≤ b)
    (ha0 : |l θ| ≤ a) (haPlus : |l (θ+α)| ≤ a) (hbPlus : |deriv l (θ+α)| ≤ b)
    (hB : ‖fderiv ℝ F (0,θ,0)‖ ≤ B) (hM : ‖sheetSecond F (0,θ,0)‖ ≤ M)
    (hκ : κ ≤ (sheetSecond F (0,θ,0) barrierHorizontalUnit barrierHorizontalUnit).2.2) :
    κ-3*M*a-2*B^2*b ≤ deriv (deriv (fun z => shiftedFeedbackHeight F (movingBarrierGraph l) z θ 0)) 0 := by
  let p : BarrierRealState := (0,θ,0)
  let u : BarrierRealState := (1,0,l θ)
  let x := barrierHorizontalUnit
  let W := sheetSecond F p
  let D := fderiv ℝ F p
  have hu : ‖u‖=1 := by
    change max ‖(1:ℝ)‖ (max ‖(0:ℝ)‖ ‖l θ‖)=1
    rw [norm_one,norm_zero,max_eq_right (norm_nonneg _),Real.norm_eq_abs,max_eq_left (ha0.trans ha₁)]
  have hx : ‖x‖=1 := barrierHorizontalUnit_norm
  have hux : ‖u-x‖ ≤ a := by
    change max ‖(1:ℝ)-1‖ (max ‖(0:ℝ)-0‖ ‖l θ-0‖) ≤ _
    rw [sub_self,sub_self,sub_zero,norm_zero,Real.norm_eq_abs,max_eq_right (abs_nonneg (l θ)),
      max_eq_right (abs_nonneg (l θ))]
    exact ha0
  have hM₀ : 0 ≤ M := (norm_nonneg (sheetSecond F (0,θ,0))).trans hM
  have hB₀ : 0 ≤ B := (norm_nonneg (fderiv ℝ F (0,θ,0))).trans hB
  have hbiv (v z : BarrierRealState) : ‖W v z‖ ≤ M*‖v‖*‖z‖ :=
    (sheet_second_apply_bound F p v z).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hM (norm_nonneg _)) (norm_nonneg _))
  have hdiff : ‖W u u-W x x‖ ≤ 2*M*a := by
    have e : W u u-W x x=W (u-x) u+W x (u-x) := by
      rw [map_sub,ContinuousLinearMap.sub_apply,map_sub]
      abel
    rw [e]
    have h1 := hbiv (u-x) u
    have h2 := hbiv x (u-x)
    rw [hu,mul_one] at h1
    rw [hx,mul_one] at h2
    have hh := mul_le_mul_of_nonneg_left hux hM₀
    exact ((norm_add_le _ _).trans (add_le_add (h1.trans hh) (h2.trans hh))).trans_eq (by ring)
  have hY : κ-2*M*a ≤ (W u u).2.2 := by
    have hh := (norm_snd_le (W u u-W x x).2).trans ((norm_snd_le _).trans hdiff)
    change ‖(W u u).2.2-(W x x).2.2‖ ≤ _ at hh
    rw [Real.norm_eq_abs] at hh
    linarith [(abs_le.mp hh).1]
  have hX : |(W u u).1| ≤ M := by
    have hh := (norm_fst_le (W u u)).trans (hbiv u u)
    rwa [Real.norm_eq_abs,hu,mul_one,mul_one] at hh
  have hβ : |(D u).2.1| ≤ B := by
    have hh := (norm_fst_le (D u).2).trans ((norm_snd_le _).trans ((D.le_opNorm u).trans
      (mul_le_mul_of_nonneg_right hB (norm_nonneg _))))
    rwa [Real.norm_eq_abs,hu,mul_one] at hh
  have hΛ : |movingBarrierMultiplier F θ| ≤ B := by
    have hh := (norm_fst_le (D x)).trans ((D.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hB (norm_nonneg _)))
    rw [Real.norm_eq_abs,hx,mul_one] at hh
    exact hh
  have ht₁ : (W u u).1*l (θ+α) ≤ M*a := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul hX haPlus (abs_nonneg _) hM₀
  have ht₂ : 2*movingBarrierMultiplier F θ*deriv l (θ+α)*(D u).2.1 ≤ 2*B^2*b := by
    apply (le_abs_self _).trans
    simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hΛ (by norm_num)) hbPlus
      (abs_nonneg _) (by positivity)) hβ (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [hF.bottom_second_derivative hC hl θ]
  change _ ≤ (W u u).2.2-(W u u).1*l (θ+α)-2*movingBarrierMultiplier F θ*deriv l (θ+α)*(D u).2.1
  linarith only [hY,ht₁,ht₂]

/-- The bottom residual is periodic in the phase of the actual
lift. The horizontal coordinate is held fixed. -/
theorem movingBarrierBottom_phase_periodic {F : BarrierRealState→BarrierRealState}
    (hDeck : ∀ p, F (p+barrierPhaseUnit)=F p+barrierPhaseUnit)
    {l : ℝ→ℝ} (hl : Periodic l 1) (z : ℝ) :
    Periodic (fun θ => shiftedFeedbackHeight F (movingBarrierGraph l) z θ 0) 1 := by
  intro θ
  have he : barrierUnshift (movingBarrierGraph l) (z,θ+1,0) =
      barrierUnshift (movingBarrierGraph l) (z,θ,0)+barrierPhaseUnit := by
    simp [barrierUnshift,movingBarrierGraph,Prod.mk_add_mk,hl θ]
  unfold shiftedFeedbackHeight
  dsimp only
  rw [he,hDeck]
  rcases F (barrierUnshift (movingBarrierGraph l) (z,θ,0)) with ⟨u,a,h⟩
  simp [barrierShift,movingBarrierGraph,Prod.mk_add_mk,hl a]

#print axioms CriticalBarrierAxis.bottom_second_lower_at_axis
#print axioms movingBarrierBottom_phase_periodic

end
end BasinCrisis
