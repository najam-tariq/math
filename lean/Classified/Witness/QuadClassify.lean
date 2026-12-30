module

public import Witness.QuadInnerAdjust
public import Witness.QuadParameters
public import Witness.QuadRecognition

@[expose] public section

open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

variable [Finite K] [Finite E]

theorem paired_induced (ha : Q.Anisotropic) (d : ℕ)
    (he : ¬(d+3=4 ∧ Module.finrank K E=0)) :
    ∀ F : MulAut (AxisGroup (form Q (d+2))),
      Induced (plane (form Q (d+2))) F := by
  intro F
  let Qbig := form Q (d+2)
  have h : TwoPairs Qbig := twoPairs_form Q d
  have hr : Regular Qbig := form_regular Q (fun x hx _ => ha x hx) (d+2)
  have ht : TransNull (plane Qbig) := plane_trans Qbig hr (form_nonempty Q (d+1))
  have hp := paired_parameters Q ha d
  have hc := paired_recognition Q ha d he F
  exact class_induced Qbig h hr ht hp F hc

#print axioms paired_induced

end
end HS.AlmostSimple.Quadratic
