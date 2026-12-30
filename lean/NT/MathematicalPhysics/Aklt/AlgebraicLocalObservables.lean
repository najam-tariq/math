import NT.MathematicalPhysics.Aklt.LocalStateDensity

open Finset Matrix
open scoped BigOperators Matrix ComplexOrder

namespace AKLT.LocalAlgebra

variable {X K : Type*} [DecidableEq X] [DecidableEq K] [Fintype K]

/-- A representative of a finitely supported observable. -/
structure SupportedMatrix (X K : Type*) where
  support : Finset X
  value : LocalMatrix K support

def SupportedMatrix.Same (A B : SupportedMatrix X K) : Prop :=
  ∃ U, ∃ h : A.support⊆U, ∃ k : B.support⊆U, lift h A.value=lift k B.value

omit [Fintype K] in
theorem SupportedMatrix.same_refl (A : SupportedMatrix X K) : A.Same A :=
  ⟨A.support,Subset.rfl,Subset.rfl,rfl⟩

omit [Fintype K] in
theorem SupportedMatrix.same_symm {A B : SupportedMatrix X K} (h : A.Same B) : B.Same A := by
  obtain ⟨U,hA,hB,he⟩ := h
  exact ⟨U,hB,hA,he.symm⟩

theorem SupportedMatrix.same_trans {A B C : SupportedMatrix X K} (h : A.Same B) (g : B.Same C) :
    A.Same C := by
  obtain ⟨U,hA,hB,he⟩ := h
  obtain ⟨V,gB,gC,ge⟩ := g
  have hU : U⊆U∪V := subset_union_left
  have hV : V⊆U∪V := subset_union_right
  refine ⟨U∪V,hA.trans hU,gC.trans hV,?_⟩
  calc
    _ = lift hU (lift hA A.value) := (lift_trans hA hU A.value).symm
    _ = lift hU (lift hB B.value) := congrArg (lift hU) he
    _ = lift hV (lift gB B.value) := by rw [lift_trans,lift_trans]
    _ = lift hV (lift gC C.value) := congrArg (lift hV) ge
    _ = _ := lift_trans gC hV C.value

def supportedSetoid : Setoid (SupportedMatrix X K) where
  r := SupportedMatrix.Same
  iseqv := ⟨SupportedMatrix.same_refl,fun h => SupportedMatrix.same_symm h,fun h g => SupportedMatrix.same_trans h g⟩

/-- The algebraic local observables are matrices identified when they
agree after tensoring both with identities in a common finite region. -/
def AlgebraicObservable (X K : Type*) [DecidableEq X] [DecidableEq K] [Fintype K] :=
  Quotient (supportedSetoid (X:=X) (K:=K))

def ofLocal {S : Finset X} (A : LocalMatrix K S) : AlgebraicObservable X K :=
  Quotient.mk (supportedSetoid (X:=X) (K:=K)) ⟨S,A⟩

theorem ofLocal_lift {S T : Finset X} (h : S⊆T) (A : LocalMatrix K S) :
    ofLocal (lift h A)=ofLocal A := by
  apply Quotient.sound
  exact ⟨T,Subset.rfl,h,lift_id (lift h A)⟩

private def combine
    (f : ∀ S : Finset X, LocalMatrix K S → LocalMatrix K S → LocalMatrix K S)
    (A B : SupportedMatrix X K) : SupportedMatrix X K :=
  ⟨A.support∪B.support,f _ (lift subset_union_left A.value) (lift subset_union_right B.value)⟩

private theorem combine_same
    (f : ∀ S : Finset X, LocalMatrix K S → LocalMatrix K S → LocalMatrix K S)
    (hf : ∀ {S T : Finset X} (h : S⊆T) (A B : LocalMatrix K S),
      lift h (f S A B)=f T (lift h A) (lift h B))
    {A A' B B' : SupportedMatrix X K} (h : A.Same A') (k : B.Same B') :
    (combine f A B).Same (combine f A' B') := by
  obtain ⟨U,hA,hA',he⟩ := h
  obtain ⟨V,hB,hB',ke⟩ := k
  have hU : U⊆U∪V := subset_union_left
  have hV : V⊆U∪V := subset_union_right
  have ha : A.support∪B.support⊆U∪V := union_subset (hA.trans hU) (hB.trans hV)
  have hb : A'.support∪B'.support⊆U∪V := union_subset (hA'.trans hU) (hB'.trans hV)
  refine ⟨U∪V,ha,hb,?_⟩
  have h1 := congrArg (lift hU) he
  have h2 := congrArg (lift hV) ke
  rw [lift_trans,lift_trans] at h1 h2
  change lift ha (f _ (lift subset_union_left A.value) (lift subset_union_right B.value)) =
    lift hb (f _ (lift subset_union_left A'.value) (lift subset_union_right B'.value))
  rw [hf,hf,lift_trans,lift_trans,lift_trans,lift_trans]
  congr 1

noncomputable def observableMul (A B : AlgebraicObservable X K) : AlgebraicObservable X K :=
  Quotient.map₂ (combine (fun _ => (· * ·))) (fun _ _ h _ _ k => combine_same _ lift_mul h k) A B

noncomputable def observableAdd (A B : AlgebraicObservable X K) : AlgebraicObservable X K :=
  Quotient.map₂ (combine (fun _ => (· + ·))) (fun _ _ h _ _ k => combine_same _ lift_add h k) A B

noncomputable def observableAdjoint (A : AlgebraicObservable X K) : AlgebraicObservable X K :=
  Quotient.map (fun a : SupportedMatrix X K => ⟨a.support,a.valueᴴ⟩) (fun _ _ h => by
    obtain ⟨S,ha,hb,he⟩ := h
    exact ⟨S,ha,hb,by rw [lift_conjTranspose,lift_conjTranspose,he]⟩) A

noncomputable def observableSmul (c : ℂ) (A : AlgebraicObservable X K) : AlgebraicObservable X K :=
  Quotient.map (fun a : SupportedMatrix X K => ⟨a.support,c • a.value⟩) (fun _ _ h => by
    obtain ⟨S,ha,hb,he⟩ := h
    exact ⟨S,ha,hb,by rw [lift_smul,lift_smul,he]⟩) A

noncomputable def AlgebraicState.expect (ω : AlgebraicState X K)
    (A : AlgebraicObservable X K) : ℂ :=
  Quotient.liftOn A (fun a => (ω.localState a.support).eval a.value) fun a b h => by
    obtain ⟨U,ha,hb,he⟩ := h
    exact ω.eval_agrees_on_common_region ha hb a.value b.value he

@[simp] theorem AlgebraicState.expect_ofLocal (ω : AlgebraicState X K) {S : Finset X}
    (A : LocalMatrix K S) : ω.expect (ofLocal A)=(ω.localState S).eval A := rfl

theorem AlgebraicState.expect_one (ω : AlgebraicState X K) :
    ω.expect (ofLocal (1 : LocalMatrix K (∅ : Finset X)))=1 := (ω.localState ∅).eval_one

theorem AlgebraicState.expect_square_nonneg (ω : AlgebraicState X K) (A : AlgebraicObservable X K) :
    0 ≤ ω.expect (observableMul (observableAdjoint A) A) := by
  refine Quotient.inductionOn A ?_
  intro a
  let U := a.support∪a.support
  let B := lift (show a.support⊆U from subset_union_left) a.value
  change 0 ≤ (ω.localState U).eval ((lift subset_union_left a.valueᴴ)*B)
  rw [lift_conjTranspose]
  exact (ω.localState U).positive B

theorem ofLocal_injective [Nonempty K] {S : Finset X} :
    Function.Injective (ofLocal (K:=K) (S:=S)) := by
  intro A B he
  obtain ⟨U,h,k,hh⟩ := (Quotient.exact he : (⟨S,A⟩ : SupportedMatrix X K).Same ⟨S,B⟩)
  exact lift_injective h hh

theorem AlgebraicState.expect_add (ω : AlgebraicState X K) (A B : AlgebraicObservable X K) :
    ω.expect (observableAdd A B)=ω.expect A+ω.expect B := by
  refine Quotient.inductionOn₂ A B ?_
  intro a b
  change (ω.localState (a.support∪b.support)).eval
      (lift subset_union_left a.value + lift subset_union_right b.value) =
    (ω.localState a.support).eval a.value+(ω.localState b.support).eval b.value
  rw [map_add,ω.compatible,ω.compatible]

theorem AlgebraicState.expect_smul (ω : AlgebraicState X K) (c : ℂ) (A : AlgebraicObservable X K) :
    ω.expect (observableSmul c A)=c*ω.expect A := by
  refine Quotient.inductionOn A ?_
  intro a
  change (ω.localState a.support).eval (c • a.value) = c*(ω.localState a.support).eval a.value
  rw [map_smul,smul_eq_mul]

theorem observableMul_ofLocal {S : Finset X} (A B : LocalMatrix K S) :
    observableMul (ofLocal A) (ofLocal B)=ofLocal (A*B) := by
  apply Quotient.sound
  refine ⟨S∪S,Subset.rfl,subset_union_left,?_⟩
  change lift (show S∪S⊆S∪S from Subset.rfl)
    (lift subset_union_left A*lift subset_union_right B) = lift subset_union_left (A*B)
  rw [lift_id,lift_mul]

theorem observableAdd_ofLocal {S : Finset X} (A B : LocalMatrix K S) :
    observableAdd (ofLocal A) (ofLocal B)=ofLocal (A+B) := by
  apply Quotient.sound
  refine ⟨S∪S,Subset.rfl,subset_union_left,?_⟩
  change lift (show S∪S⊆S∪S from Subset.rfl)
    (lift subset_union_left A+lift subset_union_right B) = lift subset_union_left (A+B)
  rw [lift_id,lift_add]

@[simp] theorem observableAdjoint_ofLocal {S : Finset X} (A : LocalMatrix K S) :
    observableAdjoint (ofLocal A)=ofLocal Aᴴ := rfl

@[simp] theorem observableSmul_ofLocal {S : Finset X} (c : ℂ) (A : LocalMatrix K S) :
    observableSmul c (ofLocal A)=ofLocal (c • A) := rfl

/-- A normalized positive linear functional on the observable quotient
gives exactly the compatible family of local state functionals. -/
noncomputable def AlgebraicState.ofFunctional
    (f : AlgebraicObservable X K → ℂ)
    (hadd : ∀ A B, f (observableAdd A B)=f A+f B)
    (hsmul : ∀ c A, f (observableSmul c A)=c*f A)
    (hone : f (ofLocal (1 : LocalMatrix K (∅ : Finset X)))=1)
    (hpos : ∀ A, 0≤f (observableMul (observableAdjoint A) A)) : AlgebraicState X K where
  localState S :=
    { eval :=
        { toFun := fun A => f (ofLocal A)
          map_add' := fun A B => (congrArg f (observableAdd_ofLocal A B)).symm.trans (hadd _ _)
          map_smul' := fun c A => hsmul c (ofLocal A) }
      eval_one := by
        change f (ofLocal (1 : LocalMatrix K S))=1
        rw [←lift_one (K:=K) (empty_subset S),ofLocal_lift,hone]
      positive A := by
        change 0≤f (ofLocal (Aᴴ*A))
        rw [←observableMul_ofLocal,←observableAdjoint_ofLocal]
        exact hpos _ }
  compatible h A := congrArg f (ofLocal_lift h A)

theorem AlgebraicState.expect_ofFunctional (f : AlgebraicObservable X K → ℂ)
    (hadd : ∀ A B, f (observableAdd A B)=f A+f B)
    (hsmul : ∀ c A, f (observableSmul c A)=c*f A)
    (hone : f (ofLocal (1 : LocalMatrix K (∅ : Finset X)))=1)
    (hpos : ∀ A, 0≤f (observableMul (observableAdjoint A) A))
    (A : AlgebraicObservable X K) :
    (AlgebraicState.ofFunctional f hadd hsmul hone hpos).expect A=f A := by
  refine Quotient.inductionOn A ?_
  intro a
  rfl

#print axioms AlgebraicState.expect_ofFunctional

#print axioms ofLocal_injective
#print axioms AlgebraicState.expect_add
#print axioms SupportedMatrix.same_trans
#print axioms observableMul
#print axioms AlgebraicState.expect
#print axioms AlgebraicState.expect_square_nonneg

end AKLT.LocalAlgebra
