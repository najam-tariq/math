module

public import Witness.QuadLineBase
public import Witness.QuadFixedFlat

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

def AtLeft (P : Subgroup (Omega (plane Q))) :=
  ∀ v, v∈fixedSpace (plane Q) P ∧ plane Q v=0 ↔ ∃ c : K, v=c • left K E

variable [Finite E] {p : ℕ} [Fact p.Prime]

theorem first_label (h : TwoPairs Q) (hd : p ∣ Nat.card (Null Q))
    (P : Subgroup (Omega (plane Q))) (hp : IsPGroup p P)
    (hl : AtLeft Q P) (hc : SelfCentral (plane Q) P) :
    ∃ x : Singular Q, tr Q h x.val∈P.map (bar (plane Q)) := by
  let f : Null Q → project (orth (plane Q)) := fun x => tr Q h x.val
  have hi : Function.Injective f := fun _ _ e =>
    Subtype.ext (Multiplicative.ofAdd.injective (point_injective Q h e))
  let z : Null Q := ⟨0,Q.map_zero⟩
  have hz : f z=1 := map_one (pointMap Q h)
  have hs : ∀ g∈P.map (bar (plane Q)), ∀ x, ∃ y, g*f x*g⁻¹=f y := by
    rintro _ ⟨g,hg,rfl⟩ x
    have he := ((hl (left K E)).mpr ⟨1,(one_smul _ _).symm⟩).1 g hg
    obtain ⟨ha,hb⟩ := tr_conj Q h g he x.val
    exact ⟨⟨_,hb.trans x.property⟩,ha⟩
  obtain ⟨x,hx,he⟩ := fixed_label _ (hp.map (bar _)) hd f hi z hz hs
  refine ⟨⟨x.val,x.property,fun e => hx (Subtype.ext e)⟩,?_⟩
  unfold SelfCentral at hc
  rw [←hc]
  apply Subgroup.mem_centralizer_iff.mpr
  intro g hg
  exact mul_inv_eq_iff_eq_mul.mp (he g hg)

#print axioms first_label

end
end HS.AlmostSimple.Quadratic
