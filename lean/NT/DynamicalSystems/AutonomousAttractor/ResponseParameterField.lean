import NT.DynamicalSystems.AutonomousAttractor.ResponseParameterIsotopy
import NT.DynamicalSystems.AutonomousAttractor.ResponsePeriodicPassage

namespace AutonomousStrange.BaseProjective

open Function Filter Set
open scoped Topology
noncomputable section

open ResponseTriangular

abbrev LogFlowParameters := LogSectionParameters×ℝ
abbrev LogFlowCoordinates := LogFlowParameters×PassageCoordinates

theorem logParameterVelocity_smooth (β : ℝ) (i : SmoothResponseChoice) :
    ContDiff ℝ chartSmoothOrder (fun z : ParameterPassageCoordinates =>
      passageVelocity (sectionParameterOfLog z.1) β i z.2) := by
  let L (z : ParameterPassageCoordinates) (w : PassageCoordinates) :=
    passageLift (sectionParameterOfLog z.1) β i w
  let U (z : ParameterPassageCoordinates) :=
    passageUnlift (sectionParameterOfLog z.1) β i z.2
  have hU : ContDiff ℝ chartSmoothOrder U := logParameterUnlift_smooth β i
  have hL : ContDiff ℝ (chartSmoothOrder+1) (uncurry L) := by
    simpa only [chartSmoothOrder] using (logParameterLift_smooth β i).comp
      (contDiff_fst.fst.prodMk contDiff_snd :
        ContDiff ℝ chartSmoothOrder (fun z : ParameterPassageCoordinates×PassageCoordinates =>
          (z.1.1,z.2)))
  have hD : ContDiff ℝ chartSmoothOrder (fun z => fderiv ℝ (L z) (U z)) :=
    hL.fderiv hU le_rfl
  exact hD.clm_apply contDiff_const

theorem cosineRoof_joint_smooth {Q : ℕ→ℕ} (hQ : StrictMono Q) :
    ContDiff ℝ chartSmoothOrder (uncurry (cosineRoof Q)) := by
  have he : uncurry (cosineRoof Q)=(fun w : ℝ×ℝ => 1+w.1*(cosineRoof Q 1 w.2-1)) := by
    funext w
    change cosineRoof Q w.1 w.2=_
    unfold cosineRoof
    ring
  rw [he]
  exact contDiff_const.add (contDiff_fst.mul
    (((cosineRoof_smooth hQ 1).comp contDiff_snd).sub contDiff_const))

theorem logParameterSpeed_smooth (β : ℝ) (i : SmoothResponseChoice) {Q : ℕ→ℕ}
    (hQ : StrictMono Q) :
    ContDiff ℝ chartSmoothOrder (fun z : LogFlowCoordinates =>
      passageSpeed (sectionParameterOfLog z.1.1) β i Q z.1.2 z.2) := by
  have hU : ContDiff ℝ chartSmoothOrder (fun z : LogFlowCoordinates =>
      passageUnlift (sectionParameterOfLog z.1.1) β i z.2) :=
    (logParameterUnlift_smooth β i).comp ((contDiff_fst.fst).prodMk contDiff_snd)
  have hR := (cosineRoof_joint_smooth hQ).comp (contDiff_fst.snd.prodMk hU.snd.fst.snd)
  exact contDiff_const.add ((sectionPulse_smooth.comp contDiff_snd.fst).mul (hR.sub contDiff_const))

theorem logParameterPassageVector_smoothAt (β : ℝ) (i : SmoothResponseChoice) {Q : ℕ→ℕ}
    (hQ : StrictMono Q) {B : ℝ} (hB : 0≤B) (hPulse : ∀ s, sectionPulse s≤B)
    (z : LogFlowCoordinates) (hR : ∀ x, |cosineRoof Q z.1.2 x-1|≤(2*(B+1))⁻¹) :
    ContDiffAt ℝ chartSmoothOrder (fun w : LogFlowCoordinates =>
      passageVector (sectionParameterOfLog w.1.1) β i Q w.1.2 w.2) z := by
  have hv : ContDiff ℝ chartSmoothOrder (fun w : LogFlowCoordinates =>
      passageVelocity (sectionParameterOfLog w.1.1) β i w.2) :=
    (logParameterVelocity_smooth β i).comp ((contDiff_fst.fst).prodMk contDiff_snd)
  have hs : ContDiffAt ℝ chartSmoothOrder (fun w : LogFlowCoordinates =>
      passageSpeed (sectionParameterOfLog w.1.1) β i Q w.1.2 w.2) z :=
    (logParameterSpeed_smooth β i hQ).contDiffAt
  exact (hs.inv (passageSpeed_pos (sectionParameterOfLog z.1.1) β i z.1.2 hB hPulse hR z.2).ne').smul
    hv.contDiffAt

/-- Periodic extension is jointly smooth in phase, state, and external
parameters. At an integer phase the whole field is constant on the two
collars for all parameters. -/
theorem logParameterPeriodicVector_smoothAt (β : ℝ) (i : SmoothResponseChoice) {Q : ℕ→ℕ}
    (hQ : StrictMono Q) {B : ℝ} (hB : 0≤B) (hPulse : ∀ s, sectionPulse s≤B)
    (z : LogFlowCoordinates) (hR : ∀ x, |cosineRoof Q z.1.2 x-1|≤(2*(B+1))⁻¹) :
    ContDiffAt ℝ chartSmoothOrder (fun w : LogFlowCoordinates =>
      periodicPassageVector (sectionParameterOfLog w.1.1) β i Q w.1.2 w.2) z := by
  let n := ⌊z.2.1⌋
  by_cases he : z.2.1=(n:ℝ)
  · have hn : z.2.1∈Ioo ((n:ℝ)-1/4) ((n:ℝ)+1/4) := by
      rw [he]
      constructor <;> linarith
    have hNear : ∀ᶠ w : LogFlowCoordinates in 𝓝 z,
        w.2.1∈Ioo ((n:ℝ)-1/4) ((n:ℝ)+1/4) :=
      continuous_snd.fst.continuousAt (isOpen_Ioo.mem_nhds hn)
    have hConst : ContDiffAt ℝ chartSmoothOrder
        (fun _ : LogFlowCoordinates => ((1:ℝ),(0:V))) z := contDiffAt_const
    apply hConst.congr_of_eventuallyEq
    filter_upwards [hNear] with w hw
    exact periodicPassageVector_near_int (sectionParameterOfLog w.1.1) β i Q w.1.2 w.2 n hw.1 hw.2
  · have hn : z.2.1∈Ioo (n:ℝ) ((n:ℝ)+1) :=
      ⟨lt_of_le_of_ne (Int.floor_le _) (Ne.symm he),Int.lt_floor_add_one _⟩
    have hNear : ∀ᶠ w : LogFlowCoordinates in 𝓝 z,
        w.2.1∈Ioo (n:ℝ) ((n:ℝ)+1) :=
      continuous_snd.fst.continuousAt (isOpen_Ioo.mem_nhds hn)
    let shift (w : LogFlowCoordinates) : LogFlowCoordinates := (w.1,(w.2.1-(n:ℝ),w.2.2))
    have hShift : ContDiff ℝ chartSmoothOrder shift :=
      contDiff_fst.prodMk ((contDiff_snd.fst.sub contDiff_const).prodMk contDiff_snd.snd)
    have hLift := (logParameterPassageVector_smoothAt β i hQ hB hPulse (shift z) hR).comp
      z hShift.contDiffAt
    apply hLift.congr_of_eventuallyEq
    filter_upwards [hNear] with w hw
    change periodicPassageVector (sectionParameterOfLog w.1.1) β i Q w.1.2 w.2 =
      passageVector (sectionParameterOfLog w.1.1) β i Q w.1.2 (w.2.1-(n:ℝ),w.2.2)
    rw [periodicPassageVector,Int.fract,Int.floor_eq_iff.mpr ⟨hw.1.le,hw.2⟩]

#print axioms logParameterVelocity_smooth
#print axioms logParameterPeriodicVector_smoothAt

end
end AutonomousStrange.BaseProjective
