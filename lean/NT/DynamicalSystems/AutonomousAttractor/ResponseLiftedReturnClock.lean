import NT.DynamicalSystems.AutonomousAttractor.ResponseProductVector

namespace AutonomousStrange.BaseProjective

open Filter Function Set MeasureTheory
open scoped Topology
noncomputable section

open ResponseTriangular

/-- The exact section return on unwrapped real coordinates. -/
def liftedSectionReturn (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) : V ≃ₜ V where
  toFun := isoLiftForward p β i 1
  invFun := isoLiftBackward p β i 1
  left_inv := isoLiftBackward_forward p β i 1
  right_inv := isoLiftForward_backward p β i 1
  continuous_toFun := (isoLiftForward_contDiff p β i).continuous.comp
    (continuous_const.prodMk continuous_id)
  continuous_invFun := (isoLiftBackward_contDiff p β i).continuous.comp
    (continuous_const.prodMk continuous_id)

theorem liftedSectionReturn_projects (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (v : V) :
    reduceSection (liftedSectionReturn p β i v) = sectionReturn p β i (reduceSection v) :=
  (isoLiftForward_projects p β i 1 v).trans
    (sectionIsotopy_right p β i (by norm_num : (2/3:ℝ) ≤ 1) (reduceSection v))

theorem roof_half_le_of_close {B R : ℝ} (hB : 0≤B) (hR : |R-1|≤(2*(B+1))⁻¹) :
    (1/2:ℝ)≤R := by
  have hi : (2*(B+1))⁻¹≤1/2 := by
    rw [← one_div,div_le_iff₀ (by positivity : 0<2*(B+1))]
    nlinarith only [hB]
  have h := (abs_le.mp (hR.trans hi)).1
  linarith only [h]

/-- A roof clock on the unwrapped section. Its signed indices provide
all forward and backward passages without selecting any angle representative. -/
def liftedReturnClock (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    {Q : ℕ→ℕ} (hQ : StrictMono Q) (c : ℝ) {B : ℝ} (hB : 0≤B)
    (hR : ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹) : RoofClock V where
  base := (liftedSectionReturn p β i).toEquiv
  base_measurable := (liftedSectionReturn p β i).continuous.measurable
  base_inv_measurable := (liftedSectionReturn p β i).symm.continuous.measurable
  roof := fun v => cosineRoof Q c v.1.2
  roof_measurable := ((cosineRoof_smooth hQ c).continuous.comp continuous_fst.snd).measurable
  lower := 1/2
  lower_pos := by norm_num
  lower_le := fun v => roof_half_le_of_close hB (hR v.1.2)

theorem isoLiftForward_collar_left (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    {s : ℝ} (hs : s≤1/3) (v : V) :
    isoLiftForward p β i s v=v := by
  have he := sectionCutoff_left hs
  simp [isoLiftForward,isoParam,isoScale,he,mobiusAngle,angleDen,Prod.eta]

theorem isoLiftForward_collar_right (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    {s : ℝ} (hs : (2/3:ℝ) ≤ s) (v : V) :
    isoLiftForward p β i s v=liftedSectionReturn p β i v := by
  have he := sectionCutoff_right hs
  have h1 := sectionCutoff_right (by norm_num : (2/3:ℝ)≤1)
  change isoLiftForward p β i s v=isoLiftForward p β i 1 v
  simp only [isoLiftForward,isoParam,isoScale,he,h1]

theorem passageSolution_at_phase (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    (Q : ℕ→ℕ) (c : ℝ) {B : ℝ} (hB : 0≤B) (hPulse : ∀ s, sectionPulse s≤B)
    (hR : ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹) (v : V) (s : ℝ) :
    passageSolution p β i Q c hB hPulse hR v (passageTime (cosineRoof Q c v.1.2) s) =
      passageLift p β i (s,v) := by
  let g := passageTimeHomeomorph hB hPulse (hR v.1.2)
  change passageLift p β i (g.symm (g s),v)=_
  rw [g.symm_apply_apply]

theorem passageSolution_left_elapsed (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    (Q : ℕ→ℕ) (c : ℝ) {B : ℝ} (hB : 0≤B) (hPulse : ∀ s, sectionPulse s≤B)
    (hR : ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹) (v : V) {t : ℝ} (ht : t≤1/3) :
    passageSolution p β i Q c hB hPulse hR v t=(t,v) := by
  have he := passageSolution_at_phase p β i Q c hB hPulse hR v t
  rw [passageTime_left _ ht,passageLift,isoLiftForward_collar_left p β i ht] at he
  exact he

theorem passageSolution_right_elapsed (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    (Q : ℕ→ℕ) (c : ℝ) {B : ℝ} (hB : 0≤B) (hPulse : ∀ s, sectionPulse s≤B)
    (hR : ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹) (v : V) {u : ℝ} (hu : -1/3≤u) :
    passageSolution p β i Q c hB hPulse hR v (cosineRoof Q c v.1.2+u) =
      (1+u,liftedSectionReturn p β i v) := by
  have h : (2/3:ℝ)≤1+u := by linarith only [hu]
  have ht : passageTime (cosineRoof Q c v.1.2) (1+u)=cosineRoof Q c v.1.2+u := by
    rw [passageTime_right _ h]
    ring
  have he := passageSolution_at_phase p β i Q c hB hPulse hR v (1+u)
  rw [ht,passageLift,isoLiftForward_collar_right p β i h] at he
  exact he

#print axioms liftedSectionReturn_projects
#print axioms liftedReturnClock
#print axioms passageSolution_left_elapsed
#print axioms passageSolution_right_elapsed

end
end AutonomousStrange.BaseProjective
