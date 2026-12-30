import Mathlib

open Finset
open scoped BigOperators Classical Nat

namespace Newman
noncomputable section
namespace Buckets

variable {X I : Type*} [Fintype X] [Fintype I] [DecidableEq I]
  (T : I→Type*) [∀ i, Fintype (T i)]

abbrev Bucket (b : X→I) (i : I) := {x : X // b x=i}

def Assignment := {b : X→I // ∀ i, Fintype.card (Bucket b i)=Fintype.card (T i)}

instance : Fintype (Assignment (X := X) T) := Fintype.ofFinite (Subtype _)

def indexFiberEquiv (i : I) : {z : Σ j, T j // z.1=i} ≃ T i where
  toFun z := z.2 ▸ z.1.2
  invFun u := ⟨⟨i,u⟩,rfl⟩
  left_inv z := by
    obtain ⟨⟨j,u⟩,h⟩ := z
    change j=i at h
    subst j
    rfl
  right_inv _ := rfl

def labelingBucket (e : X≃Σ j,T j) (i : I) :
    Bucket (fun x => (e x).1) i ≃ T i :=
  (Equiv.subtypeEquiv e (fun _ => Iff.rfl)).trans (indexFiberEquiv T i)

def assignmentOfLabeling (e : X≃Σ j,T j) : Assignment (X := X) T :=
  ⟨fun x => (e x).1,fun i => Fintype.card_congr (labelingBucket T e i)⟩

def LabelData := Σ b : Assignment (X := X) T, ∀ i, Bucket b.1 i ≃ T i

instance : Fintype (LabelData (X := X) T) :=
  inferInstanceAs (Fintype (Σ b : Assignment (X := X) T, ∀ i, Bucket b.1 i ≃ T i))

def labelingFrom (d : LabelData (X := X) T) : X≃Σ j,T j :=
  (Equiv.sigmaFiberEquiv d.1.1).symm.trans (Equiv.sigmaCongrRight d.2)

/-- A labeling of all slots simultaneously is an assignment to bins
and then a separate labeling inside each bin. -/
def equivLabelData : (X≃Σ j,T j) ≃ LabelData (X := X) T where
  toFun e := ⟨assignmentOfLabeling T e,labelingBucket T e⟩
  invFun := labelingFrom T
  left_inv e := by
    apply Equiv.ext
    intro x
    change ⟨(e x).1,(indexFiberEquiv T (e x).1) ⟨e x,rfl⟩⟩=e x
    rfl
  right_inv d := by
    rcases d with ⟨b,r⟩
    apply Sigma.ext
    · rfl
    · change HEq (labelingBucket T (labelingFrom T ⟨b,r⟩)) r
      apply heq_of_eq
      funext i
      ext x
      obtain ⟨x,hx⟩ := x
      change (indexFiberEquiv T i) ⟨⟨b.1 x,r (b.1 x) ⟨x,rfl⟩⟩,hx⟩ = r i ⟨x,hx⟩
      cases hx
      rfl

theorem labelData_card_mul :
    Fintype.card (LabelData (X := X) T) =
      Fintype.card (Assignment (X := X) T)*(∏ i,(Fintype.card (T i))!) := by
  let e : LabelData (X := X) T ≃ Σ b : Assignment (X := X) T, ∀ i, Bucket b.1 i ≃ T i := Equiv.refl _
  rw [Fintype.card_congr e,Fintype.card_sigma]
  have hh (b : Assignment (X := X) T) :
      Fintype.card (∀ i, Bucket b.1 i ≃ T i)=∏ i,(Fintype.card (T i))! := by
    rw [Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro i _
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (b.2 i)),b.2 i]
  simp only [hh,Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul]

/-- The multinomial count, stated without division. Multiplying the
number of assignments by the factorials of the bin sizes gives the
factorial of the source population. -/
theorem assignment_count_mul (h : Fintype.card X=∑ i,Fintype.card (T i)) :
    Fintype.card (Assignment (X := X) T)*(∏ i,(Fintype.card (T i))!)=(Fintype.card X)! := by
  have he : Fintype.card X=Fintype.card (Σ i,T i) := h.trans Fintype.card_sigma.symm
  rw [← labelData_card_mul,← Fintype.card_congr (equivLabelData T),
    Fintype.card_equiv (Fintype.equivOfCardEq he)]

#print axioms assignment_count_mul

end Buckets
end
end Newman
