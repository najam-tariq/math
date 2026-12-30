import NT.DynamicalSystems.BasinCrisis.NewtonMixedMeshSchedule
import NT.DynamicalSystems.BasinCrisis.NewtonLiteralAnalyticSequence

namespace BasinCrisis
namespace CoupledNewtonData

open Set Filter Finset Metric
open scoped Topology

noncomputable section

/-- Center just the physical angular coordinate of the actual
observation, so the literal seeds agree for all rotation angles. -/
def newtonCenterAngle {s : ℝ} (α : ℝ) (x : NewtonLimitState s) : NewtonLimitState s :=
  (x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2-(α:ℂ))

theorem newtonCenterAngle_seed (s α : ℝ) :
    newtonCenterAngle α (newtonActiveSeed s α) = newtonActiveSeed s 0 := by
  simp [newtonCenterAngle,newtonActiveSeed]

theorem newtonCenterAngle_restrict {R s : ℝ} (h : s ≤ R) (α : ℝ) (x : NewtonLimitState R) :
    newtonActiveRestrict h (newtonCenterAngle α x) = newtonCenterAngle α (newtonActiveRestrict h x) :=
  rfl

theorem newtonCenterAngle_step_sub {R s : ℝ} (h : s ≤ R) (α : ℝ)
    (x : NewtonLimitState R) (y : NewtonLimitState s) :
    newtonCenterAngle α y-newtonActiveRestrict h (newtonCenterAngle α x) =
      y-newtonActiveRestrict h x := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
  change y.2.2.2.2-(α:ℂ)-(x.2.2.2.2-(α:ℂ)) = y.2.2.2.2-x.2.2.2.2
  ring

/-- The paired residual difference is measured on the two actual
work widths from the single-angle realization. No normalized
coordinate choices occur in this definition. -/
structure NewtonLiteralPairResidual {A : NewtonDeckAmbient} {s w α β L e₁ e₂ : ℝ}
    {hw : 0 < w} {i : ℕ}
    (X : NewtonLiteralStage A s w α L e₁ hw i)
    (Y : NewtonLiteralStage A s w β L e₂ hw i) (d : ℝ) : Prop where
  conjugacy : ∀ z : fourierStrip (newtonMeasuredOuter s w i),
    ‖newtonLiteralConjugacyDefect X.path.ambient X.path.k X.path.μ X.path.ν α z-
      newtonLiteralConjugacyDefect Y.path.ambient Y.path.k Y.path.μ Y.path.ν β z‖ ≤ d
  scale : ‖(newtonSampleScaleDefect X.old.slowFrame X.old.scaleLog-
    newtonSampleScaleDefect Y.old.slowFrame Y.old.scaleLog).val‖ ≤ d

theorem NewtonLiteralPairResidual.mono {A : NewtonDeckAmbient} {s w α β L e₁ e₂ d c : ℝ}
    {hw : 0 < w} {i : ℕ} {X : NewtonLiteralStage A s w α L e₁ hw i}
    {Y : NewtonLiteralStage A s w β L e₂ hw i} (h : NewtonLiteralPairResidual X Y d)
    (hle : d ≤ c) : NewtonLiteralPairResidual X Y c :=
  ⟨fun z => (h.conjugacy z).trans hle,h.scale.trans hle⟩

/-- Size of a difference of actual movements measured on the next
active strip. Centering the angle does not change either movement. -/
def literalPairMovementSize {A : NewtonDeckAmbient} {s w α β L e₁ e₂ e₁' e₂' : ℝ}
    {hw : 0 < w} {i : ℕ}
    (X : NewtonLiteralStage A s w α L e₁ hw i) (Y : NewtonLiteralStage A s w β L e₂ hw i)
    (X' : NewtonLiteralStage A s w α L e₁' hw (i+1)) (Y' : NewtonLiteralStage A s w β L e₂' hw (i+1)) : ℝ :=
  let r := newtonActiveRestrict (newtonWorkAtStep_restart_le hw i)
  dist (X'.view-r X.view) (Y'.view-r Y.view)

def literalCenteredPairSize {A : NewtonDeckAmbient} {s w α β L e₁ e₂ : ℝ}
    {hw : 0 < w} {i : ℕ} (X : NewtonLiteralStage A s w α L e₁ hw i)
    (Y : NewtonLiteralStage A s w β L e₂ hw i) : ℝ :=
  dist (newtonCenterAngle α X.view) (newtonCenterAngle β Y.view)

theorem literalCenteredPair_next_le {A : NewtonDeckAmbient} {s w α β L e₁ e₂ e₁' e₂' : ℝ}
    {hw : 0 < w} {i : ℕ}
    (X : NewtonLiteralStage A s w α L e₁ hw i) (Y : NewtonLiteralStage A s w β L e₂ hw i)
    (X' : NewtonLiteralStage A s w α L e₁' hw (i+1)) (Y' : NewtonLiteralStage A s w β L e₂' hw (i+1)) :
    literalCenteredPairSize X' Y' ≤ literalCenteredPairSize X Y+literalPairMovementSize X Y X' Y' := by
  let h := newtonWorkAtStep_restart_le (s:=s) hw i
  let a := newtonCenterAngle α X'.view
  let b := newtonCenterAngle β Y'.view
  let x := newtonActiveRestrict h (newtonCenterAngle α X.view)
  let y := newtonActiveRestrict h (newtonCenterAngle β Y.view)
  have he₁ : a-x = X'.view-newtonActiveRestrict h X.view := newtonCenterAngle_step_sub h α _ _
  have he₂ : b-y = Y'.view-newtonActiveRestrict h Y.view := newtonCenterAngle_step_sub h β _ _
  have hD : dist x y ≤ literalCenteredPairSize X Y := newtonActiveRestrict_dist_le h _ _
  change dist a b ≤ literalCenteredPairSize X Y+
    dist (X'.view-newtonActiveRestrict h X.view) (Y'.view-newtonActiveRestrict h Y.view)
  rw [← he₁,← he₂]
  simp only [dist_eq_norm] at hD ⊢
  rw [show a-b=(x-y)+((a-x)-(b-y)) by abel]
  exact (norm_add_le _ _).trans (add_le_add hD le_rfl)

/-- The expected one-step mixed estimates, on the chosen actual
successors. The residual estimate still requires the analytic
comparison with its stated uniform loss. -/
structure NewtonLiteralPairStep {A : NewtonDeckAmbient} {s w α β L e₁ e₂ e₁' e₂' : ℝ}
    {hw : 0 < w} {i : ℕ}
    (X : NewtonLiteralStage A s w α L e₁ hw i) (Y : NewtonLiteralStage A s w β L e₂ hw i)
    (X' : NewtonLiteralStage A s w α L e₁' hw (i+1)) (Y' : NewtonLiteralStage A s w β L e₂' hw (i+1))
    (loss E mix : ℝ) : Prop where
  movement : literalPairMovementSize X Y X' Y' ≤
    loss*(mix+E*(|α-β|+literalCenteredPairSize X Y))
  residual : NewtonLiteralPairResidual X' Y'
    (loss*E*(mix+E*(|α-β|+literalCenteredPairSize X Y)))

set_option maxHeartbeats 1000000 in
/-- Close the mixed induction for two realized sequences, once
their actual steps obey the two quantitative mixed inequalities. -/
theorem literal_two_angle_mesh_recurrence
    {A : NewtonDeckAmbient} {s w α β L q p : ℝ} {hw : 0 < w}
    {m : ℕ} {K E move : ℕ → ℝ}
    (budget : NewtonAngleMeshBudgets q p m K E move)
    (hK : ∀ i, 0 ≤ K i)
    (X : ∀ i, NewtonLiteralStage A s w α L (E i) hw i)
    (Y : ∀ i, NewtonLiteralStage A s w β L (E i) hw i)
    (hX : (X 0).view = newtonActiveSeed (newtonFiveWork s w 0 0) α)
    (hY : (Y 0).view = newtonActiveSeed (newtonFiveWork s w 0 0) β)
    (hInit : NewtonLiteralPairResidual (X 0) (Y 0) (E 0*|α-β|))
    (hStep : ∀ i, NewtonLiteralPairResidual (X i) (Y i) (E i*|α-β|) →
      literalCenteredPairSize (X i) (Y i) ≤ (∑ j ∈ range i, move j * |α-β|) →
      NewtonLiteralPairStep (X i) (Y i) (X (i+1)) (Y (i+1)) (p*K i^m) (E i) (E i*|α-β|)) :
    ∀ i, NewtonLiteralPairResidual (X i) (Y i) (E i*|α-β|) ∧
      literalCenteredPairSize (X i) (Y i) ≤ ∑ j ∈ range i, move j*|α-β| := by
  let δ := |α-β|
  have hδ : 0 ≤ δ := abs_nonneg _
  intro i
  induction i with
  | zero =>
    refine ⟨hInit,?_⟩
    rw [literalCenteredPairSize,hX,hY,newtonCenterAngle_seed,newtonCenterAngle_seed,dist_self]
    simp
  | succ i ih =>
    have hb := budget.summable_moves.sum_le_tsum (range i) (fun j _ => budget.moves j)
    have hq : ∑ j ∈ range i, move j ≤ 1 := (hb.trans budget.room).trans budget.cap_small.le
    have hd : literalCenteredPairSize (X i) (Y i) ≤ δ := by
      refine ih.2.trans ?_
      rw [← sum_mul]
      exact mul_le_of_le_one_left hδ hq
    let c := p*K i^m
    let e := E i
    have hc : 0 ≤ c := mul_nonneg budget.p_nonneg (pow_nonneg (hK i) _)
    have he : 0 ≤ e := budget.errors i
    have hsum : e*δ+e*(δ+literalCenteredPairSize (X i) (Y i)) ≤ 3*e*δ := by
      have h := mul_le_mul_of_nonneg_left hd he
      nlinarith
    have h := hStep i ih.1 ih.2
    constructor
    · apply h.residual.mono
      calc
        _ ≤ c*e*(3*e*δ) := mul_le_mul_of_nonneg_left hsum (mul_nonneg hc he)
        _ = (3*c*e^2)*δ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (budget.mixed_restart i) hδ
    · have hm := h.movement.trans (mul_le_mul_of_nonneg_left hsum hc)
      have hm' : literalPairMovementSize (X i) (Y i) (X (i+1)) (Y (i+1)) ≤ move i*δ :=
        (hm.trans_eq (by ring : c*(3*e*δ)=(3*c*e)*δ)).trans
          (mul_le_mul_of_nonneg_right (budget.mixed_move i) hδ)
      rw [sum_range_succ]
      exact (literalCenteredPair_next_le _ _ _ _).trans (add_le_add ih.2 hm')

#print axioms literalCenteredPair_next_le
#print axioms literal_two_angle_mesh_recurrence

end
end CoupledNewtonData
end BasinCrisis
