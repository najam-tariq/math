module

public import Witness.QuadSimilitude

@[expose] public section

open Matrix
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

def PreservesParameters (h : TwoPairs Q) : Prop :=
  ∀ F : MulAut (project (orth (plane Q))),
    (pointGroup Q h).map F.toMonoidHom=pointGroup Q h →
      ∃ (f : E ≃+ E) (σ : K ≃+* K) (c : K), Similitude Q f σ c ∧
        ∀ x, F (tr Q h x)=tr Q h (f x)

theorem parameter_action {D : Type} [AddCommGroup D] [Module K D] (A : Frame Q D)
    (h : TwoPairs Q) (hr : Regular Q) (ht : TransNull Q) : PreservesParameters Q h := by
  intro F hf
  obtain ⟨f,hf',he⟩ := cone_parameter Q h hr ht F hf
  exact ⟨f,_,_,cone_similitude Q A f hr hf',he⟩

theorem paired_parameters (ha : Q.Anisotropic) (d : ℕ) :
    PreservesParameters (form Q (d+2)) (twoPairs_form Q d) :=
  parameter_action _ (standardFrame Q d) _ (form_regular Q (fun x hx _ => ha x hx) _)
    (residual_trans Q ha d)

#print axioms paired_parameters

end
end HS.AlmostSimple.Quadratic
