module

public import Witness.SymplecticIncidence
public import Witness.QuadPartners

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap


abbrev FixLeft := {g : orth (plane Q) // g.val (left K E)=left K E}

theorem inverse_at {g : orth Q} {x y : E} (he : g.val x=y) : (g⁻¹).val y=x :=
  g.val.symm_apply_eq.mpr he.symm

theorem fix_size [Finite E] [Finite K] :
    Nat.card (FixLeft Q)=Nat.card E*Nat.card (orth Q) := by
  let f : FixLeft Q → E := fun g => (g.val.val (right K E)).2.2
  apply BinarySp.card_fibers f
  intro x
  rw [←Nat.card_congr (pairEquiv Q)]
  let j : FixPair Q → {g // f g=x} := fun g =>
    ⟨⟨push Q x*g.val,by rw [act_mul,g.property.1,push_left]⟩,by
      change ((push Q x*g.val).val (right K E)).2.2=x
      rw [act_mul,g.property.2,push_right]; rfl⟩
  have hi : Function.Injective j := by
    intro a b he
    exact Subtype.ext (mul_left_cancel (congrArg (fun z : {g // f g=x} => z.val.val) he :
      push Q x*a.val=push Q x*b.val))
  have hs : Function.Surjective j := by
    rintro ⟨g,hg⟩
    have hp := preserve _ g.val (left K E) (right K E)
    rw [g.property,left_pair _ (right K E)] at hp
    have h2 := unique_partner Q (g.val.val (right K E))
      ((g.val.property _).trans (right_zero Q)) hp
    change _=partnerVec Q (f g) at h2
    rw [hg,←push_right] at h2
    have h1 : ((push Q x)⁻¹*g.val).val (left K E)=left K E := by
      rw [act_mul,g.property]; exact inverse_at _ (push_left Q x)
    have h3 : ((push Q x)⁻¹*g.val).val (right K E)=right K E := by
      rw [act_mul,h2]; exact (push Q x).val.symm_apply_apply _
    exact ⟨⟨_,h1,h3⟩,Subtype.ext (Subtype.ext (mul_inv_cancel_left (push Q x) g.val))⟩
  exact (Nat.card_congr (Equiv.ofBijective j ⟨hi,hs⟩)).symm

theorem plane_size [Finite E] [Finite K] (h : Regular Q) :
    Nat.card (orth (plane Q)) =
      Nat.card (Singular (plane Q)) * (Nat.card E*Nat.card (orth Q)) := by
  have hn : left K E≠0 := fun e => one_ne_zero (α:=K) (congrArg Prod.fst e)
  let f : orth (plane Q) → Singular (plane Q) := fun g =>
    ⟨g.val (left K E),(g.property _).trans (left_zero Q),g.val.map_ne_zero_iff.mpr hn⟩
  rw [←fix_size]
  apply BinarySp.card_fibers f
  intro y
  obtain ⟨g,hg⟩ := transitive _ (plane_regular Q h) (left_zero Q) hn y.property.1 y.property.2
  let j : FixLeft Q → {k // f k=y} := fun k =>
    ⟨g*k.val,Subtype.ext (by
      change (g*k.val).val (left K E)=y.val
      rw [act_mul,k.property,hg])⟩
  have hi : Function.Injective j := by
    intro a b he
    exact Subtype.ext (mul_left_cancel (congrArg (fun z : {k // f k=y} => z.val) he :
      g*a.val=g*b.val))
  have hs : Function.Surjective j := by
    rintro ⟨k,hk⟩
    have he : k.val (left K E)=y.val := congrArg Subtype.val hk
    have ht : (g⁻¹*k).val (left K E)=left K E := by rw [act_mul,he]; exact inverse_at _ hg
    exact ⟨⟨_,ht⟩,Subtype.ext (mul_inv_cancel_left g k)⟩
  exact (Nat.card_congr (Equiv.ofBijective j ⟨hi,hs⟩)).symm

#print axioms fix_size
#print axioms plane_size

end
end HS.AlmostSimple.Quadratic
