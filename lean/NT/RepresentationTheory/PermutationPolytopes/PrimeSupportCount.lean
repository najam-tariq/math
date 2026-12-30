import NT.RepresentationTheory.PermutationPolytopes.PrimeBlockSupport

namespace PermutationPolytope

open scoped BigOperators
open Finset

noncomputable section

variable {q : ℕ} [NeZero q]

instance (u : ZMod q × ZMod q) : Decidable (axisAllowed u) := by unfold axisAllowed; infer_instance

/-- The two axes meet only at zero, assigned here to the first summand. -/
def axisAllowedEquiv : {u : ZMod q × ZMod q // axisAllowed u} ≃
    ZMod q ⊕ {x : ZMod q // x≠0} where
  toFun u := if h : u.val.2=0 then Sum.inl u.val.1 else Sum.inr ⟨u.val.2,h⟩
  invFun z := match z with
    | Sum.inl x => ⟨(x,0),Or.inr rfl⟩
    | Sum.inr x => ⟨(0,x.val),Or.inl rfl⟩
  left_inv := by
    intro ⟨u,hu⟩
    apply Subtype.ext
    by_cases h : u.2=0
    · simp only [dif_pos h]; exact Prod.ext rfl h.symm
    · have hh := hu.resolve_right h
      simp only [dif_neg h]; exact Prod.ext hh.symm rfl
  right_inv := by
    intro z
    cases z with
    | inl u => simp
    | inr u => simp [u.property]

theorem axisAllowed_card : Fintype.card {u : ZMod q × ZMod q // axisAllowed u} =2*q-1 := by
  classical
  rw [Fintype.card_congr axisAllowedEquiv,Fintype.card_sum,Fintype.card_subtype_compl,ZMod.card,
    Fintype.card_unique]
  have h := NeZero.pos q
  omega

variable {I : Type*} [Fintype I] [DecidableEq I]
variable (p : I → ℕ) [∀ i, NeZero (p i)]

noncomputable def primeAllowedEquiv :
    {x : PrimeDual p // primeAllowed p x} ≃
      (∀ i, {u : ZMod (p i) × ZMod (p i) // axisAllowed u}) where
  toFun x i := ⟨x.val i,x.property i⟩
  invFun x := ⟨fun i => (x i).val,fun i => (x i).property⟩
  left_inv x := rfl
  right_inv x := rfl

theorem primeAllowed_card [Fintype {x : PrimeDual p // primeAllowed p x}] :
    Fintype.card {x : PrimeDual p // primeAllowed p x} = ∏ i, (2*p i-1) := by
  classical
  rw [Fintype.card_congr (primeAllowedEquiv p),Fintype.card_pi]
  simp only [axisAllowed_card]

#print axioms primeAllowed_card

end
end PermutationPolytope
