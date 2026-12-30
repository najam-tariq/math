import NT.DynamicalSystems.BasinCrisis.NewtonLiteralSeedState
import NT.DynamicalSystems.BasinCrisis.NewtonRealizedAngleRecurrence
import Mathlib.Analysis.Complex.RealDeriv

namespace BasinCrisis
namespace CoupledNewtonData

open Set

noncomputable section

/-- Ambient defect of the literal seed before solving its slow scale. -/
def newtonSeedConjugacyDefect (A : NewtonDeckAmbient) (α : ℝ) (z : ℂ) : NewtonFrameVec :=
  A.G (newtonSeedInput α z)-newtonReferenceCircle (z+(α:ℂ))

def newtonAmbientAngleUnit : NewtonParameterizedState := (0,0,1)

/-- Variation of the actual seed conjugacy defect is controlled by
the deviation of its angle column from the reference phase unit.
The unperturbed seed contribution cancels in this derivative. -/
theorem newton_seed_conjugacy_angular_bound (A : NewtonDeckAmbient)
    {a b α β B : ℝ} (hα : α ∈ Icc a b) (hβ : β ∈ Icc a b)
    (z : ℂ)
    (hTube : ∀ t ∈ Icc a b, newtonSeedInput t z ∈ A.tube)
    (hColumn : ∀ t ∈ Icc a b,
      ‖A.first (newtonSeedInput t z) newtonAmbientAngleUnit-newtonTangentUnit‖ ≤ B) :
    ‖newtonSeedConjugacyDefect A α z-newtonSeedConjugacyDefect A β z‖ ≤ B*|α-β| := by
  let Q : NewtonParameterizedState := (newtonReferenceCircle z,0,0)
  let d := newtonAmbientAngleUnit
  let F := fun t : ℂ => A.G (Q+t • d)-(newtonReferenceCircle z+t • newtonTangentUnit)
  have hd (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun t : ℝ => newtonSeedConjugacyDefect A t z)
        (A.first (newtonSeedInput t z) d-newtonTangentUnit) t := by
    have hQ : Q+(t:ℂ) • d = newtonSeedInput t z := by
      simp [Q,d,newtonAmbientAngleUnit,newtonSeedInput,Prod.smul_mk,Prod.mk_add_mk]
    have hp : HasDerivAt (fun t : ℂ => Q+t • d) d (t:ℂ) :=
      by simpa only [id_eq,one_smul] using (((hasDerivAt_id (t:ℂ)).smul_const d).const_add Q)
    have hF : HasFDerivAt A.G (A.first (Q+(t:ℂ) • d)) (Q+(t:ℂ) • d) :=
      (A.analytic _ (hQ.symm ▸ hTube t ht)).differentiableAt.hasFDerivAt
    have hV : HasDerivAt (fun t : ℂ => newtonReferenceCircle z+t • newtonTangentUnit)
        newtonTangentUnit (t:ℂ) :=
      by simpa only [id_eq,one_smul] using
        (((hasDerivAt_id (t:ℂ)).smul_const newtonTangentUnit).const_add (newtonReferenceCircle z))
    have hh : HasDerivAt F (A.first (Q+(t:ℂ) • d) d-newtonTangentUnit) (t:ℂ) :=
      (hF.comp_hasDerivAt (t:ℂ) hp).sub hV
    rw [hQ] at hh
    have he : (fun t : ℝ => F (t:ℂ)) = fun t : ℝ => newtonSeedConjugacyDefect A t z := by
      funext t
      simp [F,Q,d,newtonAmbientAngleUnit,newtonSeedConjugacyDefect,newtonSeedInput,
        newtonReferenceCircle,newtonTangentUnit,Prod.smul_mk,Prod.mk_add_mk]
    rw [← he]
    have hReal := hh.complexToReal_fderiv'.comp t
      (Complex.ofRealCLM.hasFDerivAt (x:=t))
    simpa using hReal.hasDerivAt
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hd t ht).hasDerivWithinAt) hColumn hβ hα
  simpa only [Real.norm_eq_abs] using h

/-- Initialize the mixed residual comparison of the actual literal
seeds. The seed angle-column test supplies the conjugacy component;
the logarithmic scale test remains a separate input. -/
theorem literal_seed_pair_residual_of_columns
    {A : NewtonDeckAmbient} {s w a b α β L E : ℝ} {hw : 0 < w}
    (X : NewtonLiteralStage A s w α L E hw 0) (Y : NewtonLiteralStage A s w β L E hw 0)
    (hα : α ∈ Icc a b) (hβ : β ∈ Icc a b)
    (hXk : X.path.k = 0) (hYk : Y.path.k = 0) (hXμ : X.path.μ = 0) (hYμ : Y.path.μ = 0)
    (hXν : X.path.ν = (α:ℂ)) (hYν : Y.path.ν = (β:ℂ))
    (hTube : ∀ z : fourierStrip (newtonMeasuredOuter s w 0), ∀ t ∈ Icc a b, newtonSeedInput t z ∈ A.tube)
    (hColumn : ∀ z : fourierStrip (newtonMeasuredOuter s w 0), ∀ t ∈ Icc a b,
      ‖A.first (newtonSeedInput t z) newtonAmbientAngleUnit-newtonTangentUnit‖ ≤ E)
    (hScale : ‖(newtonSampleScaleDefect X.old.slowFrame X.old.scaleLog-
      newtonSampleScaleDefect Y.old.slowFrame Y.old.scaleLog).val‖ ≤ E*|α-β|) :
    NewtonLiteralPairResidual X Y (E*|α-β|) := by
  refine ⟨?_,hScale⟩
  intro z
  have h := newton_seed_conjugacy_angular_bound A hα hβ z (hTube z) (hColumn z)
  rw [X.map_eq,Y.map_eq,hXk,hYk,hXμ,hYμ,hXν,hYν]
  unfold newtonLiteralConjugacyDefect newtonLiftPath
  simp only [newtonLiftEmbedding_zero]
  exact h

#print axioms newton_seed_conjugacy_angular_bound
#print axioms literal_seed_pair_residual_of_columns

end
end CoupledNewtonData
end BasinCrisis
