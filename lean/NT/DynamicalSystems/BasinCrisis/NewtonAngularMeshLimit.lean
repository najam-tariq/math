import NT.DynamicalSystems.BasinCrisis.NewtonRealizedAngleRecurrence
import NT.DynamicalSystems.BasinCrisis.DiophantineParameterTransfer

namespace BasinCrisis
namespace CoupledNewtonData

open Metric Set Filter Finset MeasureTheory
open scoped Topology

noncomputable section

def newtonAngularCorrection {s : ℝ} (α : ℝ) (x : NewtonLimitState s) : ℝ :=
  x.2.2.2.2.re-α

private theorem newtonAngularCorrection_continuous {s : ℝ} (α : ℝ) :
    Continuous (newtonAngularCorrection (s:=s) α) := by
  unfold newtonAngularCorrection
  fun_prop

theorem newtonAngularCorrection_dist_le {s α β D : ℝ} (x y : NewtonLimitState s)
    (hD : dist (newtonCenterAngle α x) (newtonCenterAngle β y) ≤ D) :
    dist (newtonAngularCorrection α x) (newtonAngularCorrection β y) ≤ D := by
  have h := (newtonActive_dist_components hD).2.2.2.2
  change ‖(x.2.2.2.2-(α:ℂ))-(y.2.2.2.2-(β:ℂ))‖ ≤ D at h
  rw [Real.dist_eq]
  change |(x.2.2.2.2.re-α)-(y.2.2.2.2.re-β)| ≤ D
  have h' := Complex.abs_re_le_norm ((x.2.2.2.2-(α:ℂ))-(y.2.2.2.2-(β:ℂ)))
  simp only [Complex.sub_re,Complex.ofReal_re] at h'
  exact h'.trans h

/-- Angular comparison for actual limit observations of two realized
meshes satisfying the checked mixed recurrence. -/
theorem literal_angular_correction_limit_bound
    {A : NewtonDeckAmbient} {s w α β L q p : ℝ} {hw : 0 < w} {m : ℕ} {K E move : ℕ → ℝ}
    (budget : NewtonAngleMeshBudgets q p m K E move)
    (hK : ∀ i, 0 ≤ K i)
    (X : ∀ i, NewtonLiteralStage A s w α L (E i) hw i)
    (Y : ∀ i, NewtonLiteralStage A s w β L (E i) hw i)
    (hX : (X 0).view = newtonActiveSeed (newtonFiveWork s w 0 0) α)
    (hY : (Y 0).view = newtonActiveSeed (newtonFiveWork s w 0 0) β)
    (hInit : NewtonLiteralPairResidual (X 0) (Y 0) (E 0*|α-β|))
    (hStep : ∀ i, NewtonLiteralPairResidual (X i) (Y i) (E i*|α-β|) →
      literalCenteredPairSize (X i) (Y i) ≤ (∑ j ∈ range i, move j * |α-β|) →
      NewtonLiteralPairStep (X i) (Y i) (X (i+1)) (Y (i+1)) (p*K i^m) (E i) (E i*|α-β|))
    (hr : ∀ i, s ≤ newtonFiveWork s w i 0) (x y : NewtonLimitState s)
    (hx : Tendsto (fun i => newtonActiveRestrict (hr i) (X i).view) atTop (𝓝 x))
    (hy : Tendsto (fun i => newtonActiveRestrict (hr i) (Y i).view) atTop (𝓝 y)) :
    dist (newtonAngularCorrection α x) (newtonAngularCorrection β y) ≤ q*dist α β := by
  have hδ : 0 ≤ |α-β| := abs_nonneg _
  have h := literal_two_angle_mesh_recurrence budget hK X Y hX hY hInit hStep
  have hxc := (newtonAngularCorrection_continuous (s:=s) α).continuousAt.tendsto.comp hx
  have hyc := (newtonAngularCorrection_continuous (s:=s) β).continuousAt.tendsto.comp hy
  rw [Real.dist_eq]
  apply le_of_tendsto' (hxc.dist hyc)
  intro i
  have hb := (h i).2
  rw [← sum_mul] at hb
  have hr' : ∑ j ∈ range i, move j ≤ q :=
    (budget.summable_moves.sum_le_tsum (range i) (fun j _ => budget.moves j)).trans budget.room
  have hbound := hb.trans (mul_le_mul_of_nonneg_right hr' hδ)
  have hres := newtonAngularCorrection_dist_le (newtonActiveRestrict (hr i) (X i).view)
    (newtonActiveRestrict (hr i) (Y i).view) (α:=α) (β:=β) (D:=q*|α-β|)
  apply hres
  rw [← newtonCenterAngle_restrict,← newtonCenterAngle_restrict]
  exact (newtonActiveRestrict_dist_le _ _ _).trans hbound

/-- The actual limiting physical angular parameter has a compact
positive-measure image if the same mixed step bounds hold for the
realized mesh family on the good rotation set. -/
theorem diophantine_image_of_realized_mesh
    {a b τ : ℝ} (hab : a < b) (hτ : 1 < τ) :
    ∃ γ : ℝ, 0 < γ ∧
      ∀ {A : NewtonDeckAmbient} {s w L q p : ℝ} {hw : 0 < w} {m : ℕ} {K E move : ℕ → ℝ},
        let Good := Icc a b ∩ diophantineAngles γ τ
        ∀ (budget : NewtonAngleMeshBudgets q p m K E move) (hK : ∀ i, 0 ≤ K i)
          (X : ∀ θ ∈ Good, ∀ i, NewtonLiteralStage A s w θ L (E i) hw i)
          (lim : ℝ → NewtonLimitState s) (hr : ∀ i, s ≤ newtonFiveWork s w i 0),
        (∀ θ (hθ : θ ∈ Good), (X θ hθ 0).view = newtonActiveSeed (newtonFiveWork s w 0 0) θ) →
        (∀ θ (hθ : θ ∈ Good), Tendsto (fun i => newtonActiveRestrict (hr i) (X θ hθ i).view)
          atTop (𝓝 (lim θ))) →
        (∀ α (hα : α ∈ Good) β (hβ : β ∈ Good),
          NewtonLiteralPairResidual (X α hα 0) (X β hβ 0) (E 0*|α-β|)) →
        (∀ α (hα : α ∈ Good) β (hβ : β ∈ Good) i,
          NewtonLiteralPairResidual (X α hα i) (X β hβ i) (E i * |α-β|) →
          literalCenteredPairSize (X α hα i) (X β hβ i) ≤ (∑ j ∈ range i, move j * |α-β|) →
          NewtonLiteralPairStep (X α hα i) (X β hβ i) (X α hα (i+1)) (X β hβ (i+1))
            (p*K i^m) (E i) (E i*|α-β|)) →
        IsCompact ((fun θ => (lim θ).2.2.2.2.re) '' Good) ∧
          0 < volume ((fun θ => (lim θ).2.2.2.2.re) '' Good) := by
  obtain ⟨γ,hγ,hImage⟩ := diophantine_parameter_image_positive hab hτ
  refine ⟨γ,hγ,?_⟩
  intro A s w L q p hw m K E move Good budget hK X lim hr hseed hlim hinit hstep
  let correction := fun θ => newtonAngularCorrection θ (lim θ)
  have hL (α) (hα : α ∈ Good) (β) (hβ : β ∈ Good) :
      dist (correction α) (correction β) ≤ q*dist α β :=
    literal_angular_correction_limit_bound budget hK (X α hα) (X β hβ) (hseed α hα) (hseed β hβ)
      (hinit α hα β hβ) (hstep α hα β hβ) hr _ _ (hlim α hα) (hlim β hβ)
  have h := hImage correction q budget.cap budget.cap_small hL
  have he : (fun θ => θ+correction θ) = (fun θ => (lim θ).2.2.2.2.re) := by
    funext θ
    unfold correction newtonAngularCorrection
    ring
  rwa [he] at h

#print axioms literal_angular_correction_limit_bound
#print axioms diophantine_image_of_realized_mesh

end
end CoupledNewtonData
end BasinCrisis
