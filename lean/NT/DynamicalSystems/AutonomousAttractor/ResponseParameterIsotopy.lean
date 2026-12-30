import NT.DynamicalSystems.AutonomousAttractor.ResponseIsotopyRealInverse

namespace AutonomousStrange.BaseProjective

open Function Filter Set
open scoped Topology
noncomputable section

open ResponseTriangular

abbrev LogSectionParameters := ℝ×ℝ×ℝ
abbrev PassageCoordinates := ℝ×V

/-- Use the logarithm of anisotropy as an unconstrained real parameter.
This is a smooth coordinate for all positive anisotropies. -/
def sectionParameterOfLog (p : LogSectionParameters) : Parameter :=
  (p.1,⟨Real.exp p.2.1,Real.exp_pos _⟩,p.2.2)

abbrev ParameterPassageCoordinates := LogSectionParameters×PassageCoordinates

def logParameterIsotopyAngle (z : ParameterPassageCoordinates) : ℝ :=
  (isoParam (sectionParameterOfLog z.1) z.2.1).1

theorem logParameterIsotopyAngle_smooth :
    ContDiff ℝ chartSmoothOrder logParameterIsotopyAngle := by
  let a (z : ParameterPassageCoordinates) := Real.exp z.1.2.1
  have ha : ContDiff ℝ chartSmoothOrder a := Real.contDiff_exp.comp contDiff_fst.snd.fst
  have ha2 := ha.pow 2
  have hb : ContDiff ℝ chartSmoothOrder (fun z => (1-a z^2)/(1+a z^2)) :=
    (contDiff_const.sub ha2).div (contDiff_const.add ha2) (fun z => by positivity)
  exact (sectionCutoff_smooth.comp contDiff_snd.fst).mul hb

/-- The forward lift is jointly smooth in the original phase and in all
three section parameters, with the selected auxiliary data kept fixed. -/
theorem logParameterLift_smooth (β : ℝ) (i : SmoothResponseChoice) :
    ContDiff ℝ chartSmoothOrder (fun z : ParameterPassageCoordinates =>
      passageLift (sectionParameterOfLog z.1) β i z.2) := by
  have hPhase : ContDiff ℝ chartSmoothOrder (fun z : ParameterPassageCoordinates => z.2.1) :=
    contDiff_snd.fst
  have hr := sectionCutoff_smooth.comp hPhase
  have hθ : ContDiff ℝ chartSmoothOrder (fun z : ParameterPassageCoordinates => z.2.2.1.1) :=
    contDiff_snd.snd.fst.fst
  have hφ : ContDiff ℝ chartSmoothOrder (fun z : ParameterPassageCoordinates => z.2.2.1.2) :=
    contDiff_snd.snd.fst.snd
  have hx : ContDiff ℝ chartSmoothOrder (fun z : ParameterPassageCoordinates => z.2.2.2.1) :=
    contDiff_snd.snd.snd.fst
  have hu : ContDiff ℝ chartSmoothOrder (fun z : ParameterPassageCoordinates => z.2.2.2.2) :=
    contDiff_snd.snd.snd.snd
  have hα : ContDiff ℝ chartSmoothOrder (fun z : ParameterPassageCoordinates => z.1.1) :=
    contDiff_fst.fst
  have hτ : ContDiff ℝ chartSmoothOrder (fun z : ParameterPassageCoordinates => z.1.2.2) :=
    contDiff_fst.snd.snd
  have hAngle := mobiusAngle_contDiff_comp logParameterIsotopyAngle_smooth hx
    (fun z => (isoParam (sectionParameterOfLog z.1) z.2.1).2)
  have hf : ContDiff ℝ chartSmoothOrder (forceLift i) := responseChoiceForce_smooth i
  have hScale := (isoScale_contDiff i).comp hPhase
  exact hPhase.prodMk
    (((hθ.add (hr.mul hα)).prodMk (hφ.add (hr.mul contDiff_const))).prodMk
      ((hAngle.add (hr.mul ((sineReal_contDiff.comp hθ).add hτ))).prodMk
        ((hScale.mul hu).add (hr.mul (hf.comp (hθ.prodMk hx))))))

theorem logParameterUnlift_smooth (β : ℝ) (i : SmoothResponseChoice) :
    ContDiff ℝ chartSmoothOrder (fun z : ParameterPassageCoordinates =>
      passageUnlift (sectionParameterOfLog z.1) β i z.2) := by
  let θ (z : ParameterPassageCoordinates) := z.2.2.1.1-sectionCutoff z.2.1*z.1.1
  let Y (z : ParameterPassageCoordinates) :=
    z.2.2.2.1-sectionCutoff z.2.1*(BaseSine.sine (θ z:UnitAddCircle)+z.1.2.2)
  let x (z : ParameterPassageCoordinates) := mobiusAngle (-logParameterIsotopyAngle z) (Y z)
  have hPhase : ContDiff ℝ chartSmoothOrder (fun z : ParameterPassageCoordinates => z.2.1) :=
    contDiff_snd.fst
  have hr := sectionCutoff_smooth.comp hPhase
  have hα : ContDiff ℝ chartSmoothOrder (fun z : ParameterPassageCoordinates => z.1.1) :=
    contDiff_fst.fst
  have hτ : ContDiff ℝ chartSmoothOrder (fun z : ParameterPassageCoordinates => z.1.2.2) :=
    contDiff_fst.snd.snd
  have hθ : ContDiff ℝ chartSmoothOrder θ := contDiff_snd.snd.fst.fst.sub (hr.mul hα)
  have hy : ContDiff ℝ chartSmoothOrder Y :=
    contDiff_snd.snd.snd.fst.sub (hr.mul ((sineReal_contDiff.comp hθ).add hτ))
  have hx : ContDiff ℝ chartSmoothOrder x :=
    mobiusAngle_contDiff_comp logParameterIsotopyAngle_smooth.neg hy (fun z => by
      rw [abs_neg]
      exact (isoParam (sectionParameterOfLog z.1) z.2.1).2)
  have hf : ContDiff ℝ chartSmoothOrder (forceLift i) := responseChoiceForce_smooth i
  have hu : ContDiff ℝ chartSmoothOrder
      (fun z : ParameterPassageCoordinates =>
        (z.2.2.2.2-sectionCutoff z.2.1*forceLift i (θ z,x z))/isoScale i z.2.1) :=
    (contDiff_snd.snd.snd.snd.sub (hr.mul (hf.comp (hθ.prodMk hx)))).div
      ((isoScale_contDiff i).comp hPhase) (fun z => (isoScale_pos i z.2.1).ne')
  exact hPhase.prodMk ((hθ.prodMk (contDiff_snd.snd.fst.snd.sub (hr.mul contDiff_const))).prodMk
    (hx.prodMk hu))

#print axioms logParameterLift_smooth
#print axioms logParameterUnlift_smooth

end
end AutonomousStrange.BaseProjective
