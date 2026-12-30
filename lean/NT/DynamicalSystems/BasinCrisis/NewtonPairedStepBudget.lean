import NT.DynamicalSystems.BasinCrisis.NewtonActualPairedNonlinearStep
import NT.DynamicalSystems.BasinCrisis.NewtonActualMeshLinearComparison
import NT.DynamicalSystems.BasinCrisis.NewtonMixedMeshSchedule

namespace BasinCrisis
namespace CoupledNewtonData

open Metric Finset NewtonOldState

noncomputable section

/-- Uniform increase of the original one-angle inverse cost,
accounting for all Cauchy and cohomology subdivisions. -/
def newtonPairedRefineFactor (n : ℕ) : ℝ := max 16 ((4:ℝ)^(n+1))

def newtonPairedLossPrefactor (n : ℕ) : ℝ := newtonPairedRefineFactor n^1820

theorem newtonPairedRefineFactor_ge (n : ℕ) : 16 ≤ newtonPairedRefineFactor n := le_max_left _ _

theorem newtonPairedLossPrefactor_nonneg (n : ℕ) : 0 ≤ newtonPairedLossPrefactor n :=
  pow_nonneg ((by norm_num : (0:ℝ) ≤ 16).trans (newtonPairedRefineFactor_ge n)) _

/-- The Cauchy costs of all five original gaps are equal. -/
theorem newtonFiveWork_cauchy_eq (s w : ℝ) (i k l : ℕ) :
    1/((newtonFiveWork s w i k-newtonFiveWork s w i (k+1))/2) =
      1/((newtonFiveWork s w i l-newtonFiveWork s w i (l+1))/2) := by
  unfold newtonFiveWork
  rw [newtonWorkWidth_gap,newtonWorkWidth_gap]

private theorem literal_mesh_work_le_first_outer (s : ℝ) {w : ℝ} (hw : 0 < w) (i : ℕ) :
    newtonFiveWork s w i 0 ≤ newtonFiveOuter s w 0 := by
  rw [newtonFiveWork,newtonWorkWidth_outer]
  unfold newtonFiveOuter newtonMeshWidth
  have h := mul_le_mul_of_nonneg_left
    (pow_le_one₀ (n:=i) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)) hw.le
  norm_num
  linarith

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3500 in
/-- A summable mixed movement budget supplies all the smallness
tests for the refined nonlinear solve and leaves the original
tube radius available for Taylor expansion. -/
theorem paired_schedule_step_smallness
    {s w ε ρ C σ₂ D γ : ℝ} {n : ℕ} {K E movement : ℕ → ℝ}
    (base : NewtonLiteralMeshBudgets s w ε ρ C σ₂ D γ n K E movement)
    (pair : NewtonAngleMeshBudgets (1/2) (newtonPairedLossPrefactor n) 1820 K E movement)
    (hε : 0 < ε) (i : ℕ) :
    let J := newtonPairedRefineFactor n*K i
    E i ≤ 1/4 ∧ J^49*E i ≤ D ∧ J^57*E i ≤ 11/32 := by
  intro J
  let c := newtonPairedRefineFactor n
  have hc : 16 ≤ c := newtonPairedRefineFactor_ge n
  have hK₂ : 2 ≤ K i := by linarith [base.coeff i]
  have hK₀ : 0 ≤ K i := by linarith
  have hJ : 2 ≤ J := by
    change 2 ≤ c*K i
    have h := mul_le_mul_of_nonneg_right (show 1 ≤ c by linarith) hK₀
    rw [one_mul] at h
    exact hK₂.trans h
  have hJ₁ : 1 ≤ J := by linarith
  have hMv : movement i ≤ ∑' j, movement j := by
    simpa only [Finset.sum_singleton] using base.move_sum.sum_le_tsum ({i}:Finset ℕ) (fun j _ => base.move_nonneg j)
  have hSmall : 3*(J^1820*E i) ≤ movement i := by
    have h := pair.mixed_move i
    change 3*(c^1820*K i^1820)*E i ≤ movement i at h
    have he : J^1820=c^1820*K i^1820 := by change (c*K i)^1820=_; rw [mul_pow]
    rw [he]
    linarith only [h]
  have hAt (m : ℕ) (hm : m ≤ 1820) : 3*(J^m*E i) ≤ movement i :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hJ₁ hm) (base.error_nonneg i))
      (by norm_num : (0:ℝ) ≤ 3)).trans hSmall
  have h0 := hAt 0 (by decide)
  have h49 := hAt 49 (by decide)
  have h57 := hAt 57 (by decide)
  simp only [pow_zero,one_mul] at h0
  have hD : 0 ≤ D := (base.move_nonneg i).trans (hMv.trans base.move_room)
  exact ⟨by linarith [hMv.trans pair.room],by linarith [hMv.trans base.move_room],by linarith [hMv.trans pair.room]⟩

set_option maxHeartbeats 2650000 in
set_option maxRecDepth 4800 in
/-- The uniform one-angle and mixed budgets discharge the actual
saved pair step used by the angular induction. -/
theorem literal_realized_pair_step_from_budgets
    {A : NewtonDeckAmbient} {s w a α β L δ ε ρ r C σ σ₂ D γ τ : ℝ} {hw : 0 < w} {i n : ℕ}
    {K E movement : ℕ → ℝ}
    {X : NewtonLiteralStage A s w α L (E i) hw i}
    {Y : NewtonLiteralStage A s w β L (E i) hw i}
    {X' : NewtonLiteralStage A s w α L (E (i+1)) hw (i+1)}
    {Y' : NewtonLiteralStage A s w β L (E (i+1)) hw (i+1)}
    (P : NewtonLiteralStepWitness X X' δ ε ρ (K i)) (Q : NewtonLiteralStepWitness Y Y' δ ε ρ (K i))
    (tx : NewtonLiteralTubeData A a α L δ ε r C σ σ₂ ρ D)
    (ty : NewtonLiteralTubeData A a β L δ ε r C σ σ₂ ρ D)
    (higher : NewtonProjectedScaleJets A a β r C)
    (base : NewtonLiteralMeshBudgets s w ε ρ C σ₂ D γ n K E movement)
    (pair : NewtonAngleMeshBudgets (1/2) (newtonPairedLossPrefactor n) 1820 K E movement)
    (hs : 0 < s) (ha : s+w ≤ 1) (hOuter : newtonFiveOuter s w 0 ≤ a)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) (hn : τ ≤ n) (hε : 0 < ε)
    (hRoom : ρ+2*|α-β|+D ≤ r)
    (hXseed : dist X.view (newtonActiveSeed (newtonFiveWork s w i 0) α) ≤ D)
    (hYseed : dist Y.view (newtonActiveSeed (newtonFiveWork s w i 0) β) ≤ D)
    (hPair : literalCenteredPairSize X Y ≤ ∑ j ∈ range i, movement j*|α-β|)
    (hResidual : NewtonLiteralPairResidual X Y (E i*|α-β|)) :
    NewtonLiteralPairStep X Y X' Y' (newtonPairedLossPrefactor n*(K i)^1820) (E i) (E i*|α-β|) := by
  let c := newtonPairedRefineFactor n
  let J := c*K i
  let d := literalCenteredPairSize X Y
  let e := E i
  let mix := e*|α-β|
  let g := mix+e*(d+|α-β|)
  let W := newton_difference_widths hs hw (show w ≤ 1 by linarith) i
  have hw₁ : w ≤ 1 := by linarith
  have hc : 16 ≤ c := newtonPairedRefineFactor_ge n
  have ha₀ := (literal_mesh_work_le_first_outer s hw i).trans hOuter
  have hK₀ : 0 ≤ K i := by linarith [base.coeff i]
  have hOld : K i ≤ J := by
    have h := mul_le_mul_of_nonneg_right (show 1 ≤ c by linarith) hK₀
    simpa only [one_mul] using h
  have hJ : 2 ≤ J := (by linarith [base.coeff i] : 2 ≤ K i).trans hOld
  have h16 : 16*K i ≤ J := mul_le_mul_of_nonneg_right hc hK₀
  have h4 : (4:ℝ)^(n+1)*K i ≤ J :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hK₀
  have h4' : 4*K i ≤ J := (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 16) hK₀).trans h16
  have he : 0 ≤ e := base.error_nonneg i
  have hm : 0 ≤ mix := mul_nonneg he (abs_nonneg _)
  have hδ := abs_nonneg (α-β)
  have hd : 0 ≤ d := dist_nonneg
  have hg : 0 ≤ g := add_nonneg hm (mul_nonneg he (add_nonneg hd hδ))
  have hd' : d ≤ |α-β| := hPair.trans (by
    rw [← sum_mul]
    have h := (pair.summable_moves.sum_le_tsum (range i) (fun j _ => pair.moves j)).trans pair.room
    exact mul_le_of_le_one_left hδ (h.trans (by norm_num)))
  obtain ⟨he₁,hRoom₁,hSmall⟩ := paired_schedule_step_smallness base pair hε i
  have hRoom' : ρ+d+|α-β|+J^49*e ≤ r := by linarith
  have hJpos : 0 ≤ J := by linarith
  have hM : 0 ≤ J^49*e := mul_nonneg (pow_nonneg hJpos 49) he
  have hRoom₀ : ρ+d+|α-β| ≤ r := by linarith
  have hCauchy (k : ℕ) : 1/((newtonFiveWork s w i k-newtonFiveWork s w i (k+1))/2) ≤ K i := by
    rw [newtonFiveWork_cauchy_eq s w i k 2]
    exact base.cauchy i
  have hT := ((W.top_direction.trans W.top_slow).trans W.top_source).le
  have hU := (W.scale_solution.trans W.scale_source).le
  have hdRoom : 0 ≤ D := dist_nonneg.trans hXseed
  have hCK : 25*C ≤ J := (base.jet i).trans hOld
  have hHigher : NewtonProjectedScaleJets A a β r J := higher.mono
    ((by linarith [base.jet i,higher.nonneg] : C ≤ K i).trans hOld)
  have hLinear := literal_actual_mesh_linear_comparison P Q tx hs ha ha₀ hγ hα hn hε (base.coeff i) he (base.pivot i)
    hdRoom le_rfl hXseed (le_refl d) hResidual (hYseed.trans ty.frameRoom) hRoom₀ ty.jets ty.jets.bound_nonneg
    (base.jet i) h16 h4 he hm hCauchy (base.losses i) (base.firstTwo i)
    (base.third i D hdRoom le_rfl) hT hU
  have hResult := literal_witnessed_paired_nonlinear_step P Q hs hw₁ ha₀ (le_refl d) hResidual
    (hXseed.trans tx.frameRoom) (hYseed.trans ty.frameRoom) tx.radius_small hRoom'
    ty.jets hHigher hCK hJ he he₁ hm hSmall hK₀ h4' hCauchy hT hU hLinear.1 hLinear.2
  have hEpow : J^135*g ≤ J^1820*g :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (show 1 ≤ J by linarith) (by decide)) hg
  have hPow : J^1820 = newtonPairedLossPrefactor n*(K i)^1820 := by
    change (c*K i)^1820 = c^1820*(K i)^1820
    exact mul_pow _ _ _
  constructor
  · have hMove := hResult.2.1.trans hEpow
    rw [← hPow]
    change literalPairMovementSize X Y X' Y' ≤ J^1820*(mix+e*(|α-β|+d))
    rwa [add_comm |α-β| d]
  · rw [← hPow]
    change NewtonLiteralPairResidual X' Y' (J^1820*e*(mix+e*(|α-β|+d)))
    have heq : J^1820*e*(mix+e*(|α-β|+d)) = J^1820*(e*g) := by unfold g; ring
    rw [heq]
    exact hResult.1

#print axioms paired_schedule_step_smallness
#print axioms literal_realized_pair_step_from_budgets

end
end CoupledNewtonData
end BasinCrisis
