module

public import Witness.FieldSeparation

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise commutatorElement
namespace HS.AlmostSimple.FieldGeometry

open FieldRankOne
variable {K : Type} [Field K] {n : ℕ}

open ProjectiveFull

variable [Finite K]

theorem aut_card (hn : 3≤n) :
    Nat.card (MulAut (PSL(n,K)))=Nat.card (PGL(n,K))*Nat.card (K ≃+* K)*2 := by
  let S := semis K n
  let t := graph K n
  let F : S × Bool → MulAut (PSL(n,K)) := fun x => if x.2 then x.1.val*t⁻¹ else x.1.val
  have dis (x y : S) : x.val*t⁻¹≠y.val := by
    intro he
    have hm := (S.mul_mem_cancel_left x.property).mp (he.symm ▸ y.property : x.val*t⁻¹∈S)
    exact graph_not_semi hn (S.inv_mem_iff.mp hm)
  have hi : Function.Injective F := by
    rintro ⟨x,b⟩ ⟨y,c⟩ h
    cases b <;> cases c <;> simp only [F,Bool.false_eq_true,if_false,if_true] at h
    · exact Prod.ext (Subtype.ext h) rfl
    · exact (dis y x h.symm).elim
    · exact (dis x y h).elim
    · exact Prod.ext (Subtype.ext (mul_right_cancel h)) rfl
  have hs : Function.Surjective F := by
    intro f
    rcases automorphism_cases hn f with h|h
    · exact ⟨(⟨f,h⟩,false),rfl⟩
    · exact ⟨(⟨f*t,h⟩,true),mul_inv_cancel_right f t⟩
  rw [←Nat.card_congr (Equiv.ofBijective F ⟨hi,hs⟩),Nat.card_prod,semi_card hn,
    show Nat.card Bool=2 by rw [Nat.card_eq_fintype_card]; decide]

omit [Finite K] in
theorem inner_card (hn : 3≤n) :
    Nat.card (innerAut (PSL(n,K)))=Nat.card (PSL(n,K)) := by
  letI : NeZero n := ⟨by omega⟩
  have hi : Function.Injective (MulAut.conj : PSL(n,K) →* MulAut (PSL(n,K))) := by
    apply (injective_iff_map_eq_one _).mpr
    intro x hx
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (SL(n,K))) x
    change MulAut.conj (project n g)=1 at hx
    rw [←basis_inner] at hx
    have he : fromSL K n g=1 := by
      apply fixes_trivial hn
      intro i j h
      change basisAut K n (SpecialLinearGroup.toGL g) _=_
      rw [hx]
      rfl
    apply (QuotientGroup.eq_one_iff g).mpr
    rw [←sl_kernel]
    exact he
  exact (Nat.card_congr (Equiv.ofInjective _ hi)).symm

theorem outer_exact (hn : 3≤n) {p d : ℕ} [Fact p.Prime] [CharP K p]
    (hq : Nat.card K=p^d) :
    Nat.card (OuterAut (PSL(n,K))) = 2*Nat.gcd n (Nat.card K-1)*d := by
  letI : NeZero n := ⟨by omega⟩
  have hh := Subgroup.card_eq_card_quotient_mul_card_subgroup (detClass K n).ker
  rw [det_index,Nat.card_congr specialEquiv.toEquiv] at hh
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (innerAut (PSL(n,K)))
  rw [aut_card hn,RankTwo.fieldAut_card_of_card_pow hq,hh,inner_card hn] at h
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α:=PSL(n,K)))
  exact h.symm.trans (by ring)

#print axioms aut_card
#print axioms inner_card
#print axioms outer_exact

end HS.AlmostSimple.FieldGeometry
