module

public import Witness.QuadResidualTravel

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

def ImageRanks (h : TwoPairs Q) (d s : ℕ) : Prop :=
  ∀ F : MulAut (project (orth (plane Q))),
    ∃ P : Subgroup (Omega (plane Q)), P.map (bar (plane Q))=(pointGroup Q h).map F.toMonoidHom ∧
      IsPGroup (ringChar K) P ∧ ∃ W : Submodule K (PlaneSpace K E),
        (∀ v, v∈W ↔ v∈fixedSpace (plane Q) P ∧ plane Q v=0) ∧
          (Module.finrank K W=1 ∨ (d=4 ∧ s=0 ∧ Module.finrank K W=4))

theorem image_ranks {s : ℕ} (hd : 3≤d)
    (h : TwoPairs Q) (hr : Regular Q) (ht : TransNull Q) (hs : Nonempty (Singular Q))
    (hb : SingularBound (plane Q) d)
    (hn : Nat.card (Singular Q)=(Nat.card K^(d-1)-1)*(Nat.card K^(d-2+s)+1)) :
    ImageRanks Q h d s := by
  intro F
  obtain ⟨P,hm,hp,W,hne,hw⟩ := image_flat Q h hr F
  haveI : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
  have he (x) (hx : x∈W) := ((hw x).mp hx).2
  refine ⟨P,hm,hp,W,hw,incidence_rank Q hd hb hn W hne he ?_⟩
  exact plane_incidence Q h hr ht hs F W he (compatible_flat Q h _ F P hm hp W hw)

theorem paired_ranks (ha : Q.Anisotropic) (d : ℕ) :
    ImageRanks (form Q (d+2)) (twoPairs_form Q d) (d+3) (Module.finrank K E) := by
  have hr := form_regular Q (fun x hx _ => ha x hx) (d+2)
  exact image_ranks _ (by omega) _ hr (residual_trans Q ha d) (form_nonempty Q (d+1))
    (bound_plane _ hr (bound_form Q ha _)) (residual_number Q ha d)

#print axioms paired_ranks

end
end HS.AlmostSimple.Quadratic
