import NT.MathematicalPhysics.Aklt.CubeResetEnergy

open Finset Matrix
open scoped Matrix Kronecker

namespace AKLT.LocalAlgebra

variable {X K : Type*} [DecidableEq X] [DecidableEq K] [Fintype K]

private def disjointOutsideEquiv {S R : Finset X} (h : Disjoint S R) :
    (↥R) ≃ Outside S (S∪R) where
  toFun x := ⟨⟨x.val,mem_union_right _ x.property⟩,fun hx => (disjoint_left.mp h hx) x.property⟩
  invFun x := ⟨x.val.val,(mem_union.mp x.val.property).resolve_left x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype K] in
private theorem lift_right_in_split {S R : Finset X} (h : Disjoint S R) (B : LocalMatrix K R) :
    let Q := S∪R
    let e := (configSplit (K:=K) (subset_union_left : S⊆Q)).symm
    let f := (disjointOutsideEquiv h).arrowCongr (Equiv.refl K)
    (lift (subset_union_right : R⊆Q) B).submatrix e e =
      (1 : LocalMatrix K S) ⊗ₖ B.submatrix f.symm f.symm := by
  classical
  dsimp only
  ext p q
  rcases p with ⟨pS,pR⟩
  rcases q with ⟨qS,qR⟩
  change lift (subset_union_right : R⊆S∪R) B (paste pS pR) (paste qS qR) =
    (1 : LocalMatrix K S) pS qS * B (((disjointOutsideEquiv h).arrowCongr
      (Equiv.refl K)).symm pR) (((disjointOutsideEquiv h).arrowCongr (Equiv.refl K)).symm qR)
  have hrestrict (a : Config K S) (b : Outside S (S∪R) → K) :
      restrict (subset_union_right : R⊆S∪R) (paste a b) =
        ((disjointOutsideEquiv h).arrowCongr (Equiv.refl K)).symm b := by
    funext x
    have hx : x.val∉S := fun he => (disjoint_left.mp h he) x.property
    simp [restrict,paste,hx,disjointOutsideEquiv]
  have he : (∀ t : ↥(S∪R), t.val∉R → paste pS pR t=paste qS qR t) ↔ pS=qS := by
    constructor
    · intro hOuter
      funext v
      let t : ↥(S∪R) := ⟨v.val,mem_union_left _ v.property⟩
      have hv : t.val∉R := disjoint_left.mp h v.property
      simpa [t,paste,v.property] using hOuter t hv
    · intro hEq t ht
      have hs : t.val∈S := (mem_union.mp t.property).resolve_right ht
      simp [paste,hs,hEq]
  rw [lift_apply,hrestrict,hrestrict,Matrix.one_apply]
  by_cases hEq : pS=qS
  · rw [if_pos hEq,if_pos (he.mpr hEq),one_mul]
  · rw [if_neg hEq,if_neg (fun h' => hEq (he.mp h')),zero_mul]

/-- Observables with disjoint support commute on any larger tensor
algebra. Thus a bond outside the support contributes zero to the
local Hamiltonian commutator. -/
theorem lift_disjoint_commute {S R T : Finset X} (h : Disjoint S R) (hs : S⊆T) (hr : R⊆T)
    (A : LocalMatrix K S) (B : LocalMatrix K R) :
    lift hs A * lift hr B = lift hr B * lift hs A := by
  let Q := S∪R
  let hs' : S⊆Q := subset_union_left
  let hr' : R⊆Q := subset_union_right
  let hQ : Q⊆T := union_subset hs hr
  let e := (configSplit (K:=K) hs').symm
  let f := (disjointOutsideEquiv h).arrowCongr (Equiv.refl K)
  have h₁ : (lift hs' A).submatrix e e =
      A ⊗ₖ (1 : Matrix (Outside S Q → K) (Outside S Q → K) ℂ) := by
    ext i j
    change (A ⊗ₖ (1 : Matrix (Outside S Q → K) (Outside S Q → K) ℂ))
        ((configSplit hs') (e i)) ((configSplit hs') (e j)) = _
    simp [e]
  have h₂ : (lift hr' B).submatrix e e = (1 : LocalMatrix K S) ⊗ₖ B.submatrix f.symm f.symm :=
    lift_right_in_split h B
  have he : (lift hs' A * lift hr' B).submatrix e e = (lift hr' B * lift hs' A).submatrix e e := by
    rw [←submatrix_mul_equiv _ _ e e e,←submatrix_mul_equiv _ _ e e e,h₁,h₂,
      ←mul_kronecker_mul,←mul_kronecker_mul,Matrix.one_mul,Matrix.one_mul,
      Matrix.mul_one,Matrix.mul_one]
  have hQR : lift hs' A * lift hr' B = lift hr' B * lift hs' A := by
    ext i j
    obtain ⟨a,rfl⟩ := e.surjective i
    obtain ⟨b,rfl⟩ := e.surjective j
    exact congrFun (congrFun he a) b
  rw [←lift_trans hs' hQ,←lift_trans hr' hQ,←lift_mul,←lift_mul,hQR]

/-- A bond with both endpoints outside the support of A contributes
zero to the local Hamiltonian commutator in every enclosing region. -/
theorem exterior_bond_commutator_zero {S T : Finset X} (hS : S⊆T) (z : ℕ)
    (x y : T) (hx : x.val∉S) (hy : y.val∉S) (A : LocalMatrix (Fin (z+1)) S) :
    lift (pairSupport_subset T x y) (physicalPairOn x.val y.val z) * lift hS A -
      lift hS A * lift (pairSupport_subset T x y) (physicalPairOn x.val y.val z) = 0 := by
  have hDisjoint : Disjoint (pairSupport x.val y.val) S := by
    apply Finset.disjoint_left.mpr
    intro u hu hS'
    simp only [pairSupport,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact hx hS'
    · exact hy hS'
  rw [lift_disjoint_commute hDisjoint (pairSupport_subset T x y) hS,sub_self]

#print axioms exterior_bond_commutator_zero
#print axioms lift_disjoint_commute

end AKLT.LocalAlgebra
