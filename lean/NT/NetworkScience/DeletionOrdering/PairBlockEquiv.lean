import Mathlib

open scoped Classical

namespace Newman
noncomputable section

namespace PairBlocks

def flip {X : Type*} (x : Bool×X) : Bool×X := (!x.1,x.2)

/-- An isomorphism of two populations of oriented pairs, respecting
the swap of the two stubs of a pair. -/
def Morphism (X Y : Type*) :=
  {e : Bool×X ≃ Bool×Y // ∀ z, e (flip z) = flip (e z)}

variable {X Y : Type*}

def symm (e : Morphism X Y) : Morphism Y X :=
  ⟨e.1.symm,fun z => e.1.injective (by
    rw [e.1.apply_symm_apply,e.2,e.1.apply_symm_apply])⟩

def base (e : Morphism X Y) (x : X) : Y := (e.1 (false,x)).2

lemma base_any (e : Morphism X Y) (b : Bool) (x : X) :
    (e.1 (b,x)).2=base e x := by
  cases b
  · rfl
  · have h := congrArg (fun z : Bool×Y => z.2) (e.2 (false,x))
    exact h

lemma base_symm_left (e : Morphism X Y) (x : X) : base (symm e) (base e x)=x := by
  have h := base_any (symm e) (e.1 (false,x)).1 (base e x)
  change (e.1.symm ((e.1 (false,x)).1,(e.1 (false,x)).2)).2 = _ at h
  rw [Prod.eta,e.1.symm_apply_apply] at h
  exact h.symm

lemma base_symm_right (e : Morphism X Y) (y : Y) : base e (base (symm e) y)=y := by
  have h := base_any e (e.1.symm (false,y)).1 (base (symm e) y)
  change (e.1 ((e.1.symm (false,y)).1,(e.1.symm (false,y)).2)).2 = _ at h
  rw [Prod.eta,e.1.apply_symm_apply] at h
  exact h.symm

def baseEquiv (e : Morphism X Y) : X ≃ Y :=
  ⟨base e,base (symm e),base_symm_left e,base_symm_right e⟩

def orientation (e : Morphism X Y) (x : X) : Bool := (e.1 (false,x)).1

def pack (f : X ≃ Y) (off : X→Bool) : Morphism X Y := by
  let e : Bool×X ≃ Bool×Y :=
    { toFun := fun z => (Bool.xor z.1 (off z.2),f z.2)
      invFun := fun z => (Bool.xor z.1 (off (f.symm z.2)),f.symm z.2)
      left_inv := by
        rintro ⟨b,x⟩
        simp only [Equiv.symm_apply_apply,Prod.mk.injEq,true_and,and_true]
        cases b <;> cases h : off x <;> rfl
      right_inv := by
        rintro ⟨b,y⟩
        simp only [Equiv.apply_symm_apply,Prod.mk.injEq,true_and,and_true]
        cases b <;> cases h : off (f.symm y) <;> rfl }
  refine ⟨e,?_⟩
  rintro ⟨b,x⟩
  cases b <;> cases h : off x <;> simp [e,flip,h]

/-- Choosing an isomorphism of pairs is choosing a bijection of their
labels and a single orientation bit for each pair. -/
def equivLabels : Morphism X Y ≃ (X ≃ Y) × (X→Bool) where
  toFun e := ⟨baseEquiv e,orientation e⟩
  invFun f := pack f.1 f.2
  left_inv e := by
    apply Subtype.ext
    apply Equiv.ext
    rintro ⟨b,x⟩
    cases b
    · change (Bool.xor false (orientation e x),base e x)=e.1 (false,x)
      cases h : e.1 (false,x) <;> simp [orientation,base,h]
    · have he := e.2 (false,x)
      change e.1 (true,x)=(!(e.1 (false,x)).1,(e.1 (false,x)).2) at he
      rw [he]
      change (Bool.xor true (orientation e x),base e x)=_
      cases h : e.1 (false,x) <;> simp [orientation,base,h]
  right_inv f := by
    apply Prod.ext
    · ext x
      rfl
    · funext x
      change Bool.xor false (f.2 x)=f.2 x
      cases f.2 x <;> rfl

#print axioms equivLabels

end PairBlocks
end
end Newman
