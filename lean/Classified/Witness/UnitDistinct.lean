module

public import Witness.UnitLayerMass

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]


def dil (r : RealPart K) (a : traceZero K) : traceZero K :=
  (times r (Multiplicative.ofAdd a)).toAdd

theorem dil_val (r : RealPart K) (a : traceZero K) : (dil r a).val=r.val*a.val := rfl

theorem dil_inj (r : RealPart K) (hr : r.val≠0) :
    Function.Injective (dil r) := fun _ _ he =>
  Subtype.ext (mul_left_cancel₀ hr (congrArg (fun z : traceZero K => z.val) he))

theorem distinct_stabilizers [Finite K] (M : AddSubgroup (traceZero K))
    (t : traceZero K) (ht : t∉M)
    (R : M → RealPart K) (he : ∀ i : M, dil (R i) t=t+i.val)
    (N : M → AddSubgroup (traceZero K))
    (hm : ∀ i, ∀ b, b∈N i ↔ dil (R i) b∈M)
    (hc : ∀ i, Nat.card (N i)=Nat.card M) : Function.Injective N := by
  intro i j hij
  by_contra hne
  have hd : (R i).val-(R j).val≠0 := sub_ne_zero.mpr (by
    intro e
    have hh : R i=R j := Subtype.ext e
    exact hne (Subtype.ext (add_left_cancel ((he i).symm.trans (by rw [hh,he])))))
  let f : N i → M := fun b => ⟨dil (R i) b.val-dil (R j) b.val,
    M.sub_mem ((hm i _).mp b.property) ((hm j _).mp (hij ▸ b.property))⟩
  have step (x y : traceZero K)
      (h : dil (R i) x-dil (R j) x=dil (R i) y-dil (R j) y) : x=y := by
    have hh := congrArg Subtype.val h
    change (R i).val*x.val-(R j).val*x.val=(R i).val*y.val-(R j).val*y.val at hh
    rw [←sub_mul,←sub_mul] at hh
    exact Subtype.ext (mul_left_cancel₀ hd hh)
  have hi : Function.Injective f := fun x y e =>
    Subtype.ext (step _ _ (congrArg (fun b : M => b.val) e))
  obtain ⟨b,hb⟩ := ((Nat.bijective_iff_injective_and_card f).mpr ⟨hi,hc i⟩).2 (i-j)
  have hh : b.val=t := step _ _ (by
    rw [he,he,add_sub_add_left_eq_sub]
    exact congrArg (fun a : M => a.val) hb)
  have hx := (hm i _).mp b.property
  rw [hh,he] at hx
  exact ht ((M.add_mem_cancel_right i.property).mp hx)

#print axioms distinct_stabilizers

end
end HS.AlmostSimple.Hermitian
