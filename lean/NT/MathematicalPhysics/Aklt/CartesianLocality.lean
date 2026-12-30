import NT.MathematicalPhysics.Aklt.OccupationDensityBridge
import NT.MathematicalPhysics.Aklt.AlgebraicLocalObservables

open Complex Finset Matrix
open scoped BigOperators Matrix

namespace AKLT.LocalAlgebra

open FiniteTensor

variable {X : Type*} [DecidableEq X] {S T : Finset X}

def extendCartesian (op : (↥S) → Option (Fin 3)) (v : T) : Option (Fin 3) :=
  if h : v.val∈S then op ⟨v.val,h⟩ else none

private def insideSites (h : S⊆T) : (↥S) ≃ {v : T // v.val∈S} where
  toFun x := ⟨⟨x.val,h x.property⟩,x.property⟩
  invFun x := ⟨x.val.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Assigning the identity off a support gives exactly its local
Cartesian observable tensored with the identity. -/
theorem occupationCartesianOperator_lift (h : S⊆T) (z : ℕ) (op : (↥S) → Option (Fin 3)) :
    lift h (occupationCartesianOperator (z:=z) op) =
      occupationCartesianOperator (z:=z) (extendCartesian (T:=T) op) := by
  classical
  ext x y
  rw [lift_apply]
  let F (v : T) : ℂ := cartesianInsertion z (extendCartesian op v) (x v) (y v)
  change (if ∀ v : T, v.val∉S → x v=y v then
    ∏ v : ↥S, cartesianInsertion z (op v) (restrict h x v) (restrict h y v) else 0) =
    ∏ v : T, F v
  rw [←Fintype.prod_subtype_mul_prod_subtype (fun v : T => v.val∈S) F]
  have hIn :
      (∏ v : ↥S, cartesianInsertion z (op v) (restrict h x v) (restrict h y v)) =
        ∏ v : {v : T // v.val∈S}, F v.val :=
    Fintype.prod_equiv (insideSites h) _ _ (fun v => by simp [F,insideSites,extendCartesian,restrict,v.property])
  rw [hIn]
  let P := ∏ v : {v : T // v.val∈S}, F v.val
  change (if ∀ v : T, v.val∉S → x v=y v then P else 0) =
      P * ∏ v : Outside S T, F v.val
  by_cases hEq : ∀ v : T, v.val∉S → x v=y v
  · rw [if_pos hEq]
    have hOne : (∏ v : Outside S T, F v.val)=1 := by
      apply prod_eq_one
      intro v _
      simp [F,extendCartesian,v.property,cartesianInsertion,occupationSpin,hEq v.val v.property]
    rw [hOne,mul_one]
  · rw [if_neg hEq]
    push Not at hEq
    obtain ⟨v,hMem,hne⟩ := hEq
    have hZero : (∏ v : Outside S T, F v.val)=0 := by
      apply prod_eq_zero (mem_univ (⟨v,hMem⟩ : Outside S T))
      simp [F,extendCartesian,hMem,hne,cartesianInsertion,occupationSpin]
    rw [hZero,mul_zero]

noncomputable def cartesianObservable (z : ℕ) (x : X) (a : Fin 3) :
    AlgebraicObservable X (Fin (z+1)) :=
  ofLocal (occupationCartesianOperator (V:=({x} : Finset X)) (z:=z) (fun _ => some a))

theorem cartesianObservable_eq_ofLocal (T : Finset X) (z : ℕ) (x : T) (a : Fin 3) :
    cartesianObservable z x.val a =
      ofLocal (occupationCartesianOperator (z:=z) (cartesianAt x a)) := by
  let P : Finset X := {x.val}
  have h : P⊆T := singleton_subset_iff.mpr x.property
  unfold cartesianObservable
  rw [←ofLocal_lift h,occupationCartesianOperator_lift]
  apply congrArg (fun op : (↥T) → Option (Fin 3) => ofLocal (occupationCartesianOperator (z:=z) op))
  funext v
  by_cases he : v=x
  · subst v
    simp [P,cartesianAt,extendCartesian]
  · have hn : v.val∉P := by simpa [P] using fun eq => he (Subtype.ext eq)
    simp only [cartesianAt,he,if_false,extendCartesian,hn,dite_false]

/-- A two-point spin observable represented on its two sites. For
distinct sites this is the product of the two Cartesian spin factors. -/
noncomputable def cartesianPairObservable (z : ℕ) (x y : X) (a b : Fin 3) :
    AlgebraicObservable X (Fin (z+1)) :=
  ofLocal (occupationCartesianOperator (V:=({x,y} : Finset X)) (z:=z)
    (fun u => if u.val=x then some a else some b))

theorem cartesianPairObservable_eq_ofLocal (T : Finset X) (z : ℕ) (x y : T) (a b : Fin 3) :
    cartesianPairObservable z x.val y.val a b =
      ofLocal (occupationCartesianOperator (z:=z) (cartesianPair x y a b)) := by
  let P : Finset X := {x.val,y.val}
  have h : P⊆T := by
    intro u hu
    simp only [P,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact x.property
    · exact y.property
  unfold cartesianPairObservable
  rw [←ofLocal_lift h,occupationCartesianOperator_lift]
  apply congrArg (fun op : (↥T) → Option (Fin 3) => ofLocal (occupationCartesianOperator (z:=z) op))
  funext v
  by_cases hx : v=x
  · subst v
    simp [P,cartesianPair,extendCartesian]
  · have hx' : v.val≠x.val := fun he => hx (Subtype.ext he)
    by_cases hy : v=y
    · subst v
      simp [P,cartesianPair,cartesianAt,extendCartesian,hx,hx']
    · have hy' : v.val≠y.val := fun he => hy (Subtype.ext he)
      simp [P,cartesianPair,cartesianAt,extendCartesian,hx,hx',hy,hy']

#print axioms cartesianPairObservable_eq_ofLocal

#print axioms occupationCartesianOperator_lift
#print axioms cartesianObservable_eq_ofLocal

end AKLT.LocalAlgebra
