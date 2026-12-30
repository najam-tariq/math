import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Defs

namespace PermutationPolytope

open scoped BigOperators

noncomputable section

abbrev Dual (G : Type*) [AddCommGroup G] := AddChar G ℂ

variable {G : Type*} [AddCommGroup G]

/-- Characters trivial on the displayed subgroup. -/
def annihilator (K : AddSubgroup G) : AddSubgroup (Dual G) where
  carrier := {χ | ∀ k ∈ K, χ k=1}
  zero_mem' := by simp
  add_mem' := by
    intro χ ψ hχ hψ k hk
    change χ k * ψ k = 1
    rw [hχ k hk,hψ k hk,mul_one]
  neg_mem' := by
    intro χ hχ k hk
    change χ (-k)=1
    exact hχ _ (K.neg_mem hk)

@[simp] theorem mem_annihilator (K : AddSubgroup G) (χ : Dual G) :
    χ∈annihilator K ↔ ∀ k∈K, χ k=1 := Iff.rfl

/-- Annihilator characters are exactly the characters of the quotient. -/
def quotientCharacters (K : AddSubgroup G) : Dual (G ⧸ K) ≃ annihilator K where
  toFun χ := ⟨χ.compAddMonoidHom (QuotientAddGroup.mk' K), by
    intro k hk
    change χ (k : G ⧸ K)=1
    rw [(QuotientAddGroup.eq_zero_iff k).mpr hk,AddChar.map_zero_eq_one]⟩
  invFun χ :=
    AddChar.toAddMonoidHomEquiv.symm
      (QuotientAddGroup.lift K χ.val.toAddMonoidHom (by
        intro k hk
        exact χ.property k hk))
  left_inv χ := by
    apply DFunLike.ext
    intro q
    obtain ⟨g,rfl⟩ := QuotientAddGroup.mk_surjective q
    rfl
  right_inv χ := by
    apply Subtype.ext
    apply DFunLike.ext
    intro g
    rfl

theorem annihilator_card (K : AddSubgroup G) [Finite G] :
    Nat.card (annihilator K)=Nat.card (G ⧸ K) := by
  rw [← Nat.card_congr (quotientCharacters K)]
  classical
  letI := Fintype.ofFinite (G ⧸ K)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,AddChar.card_eq]

/-- The primal subgroup cut out by a family of characters. -/
def dualKernel (H : AddSubgroup (Dual G)) : AddSubgroup G :=
  (annihilator H).comap (AddChar.doubleDualEmb : G →+ Dual (Dual G))

@[simp] theorem mem_dualKernel (H : AddSubgroup (Dual G)) (g : G) :
    g ∈ dualKernel H ↔ ∀ χ ∈ H, χ g=1 := Iff.rfl

def dualKernelEquiv (H : AddSubgroup (Dual G)) [Finite G] : dualKernel H ≃ annihilator H where
  toFun g := ⟨AddChar.doubleDualEquiv g.val,g.property⟩
  invFun χ := ⟨AddChar.doubleDualEquiv.symm χ.val, by
    change AddChar.doubleDualEmb (AddChar.doubleDualEquiv.symm χ.val) ∈ annihilator H
    simpa only [AddChar.doubleDualEmb_doubleDualEquiv_symm_apply] using χ.property⟩
  left_inv g := Subtype.ext (AddChar.doubleDualEquiv.symm_apply_apply g.val)
  right_inv χ := Subtype.ext (AddChar.doubleDualEquiv.apply_symm_apply χ.val)

theorem annihilator_dualKernel (H : AddSubgroup (Dual G)) [Finite G] :
    annihilator (dualKernel H)=H := by
  have h₁ : H≤annihilator (dualKernel H) := by
    intro χ hχ g hg
    exact hg χ hχ
  have hd : Nat.card (Dual G)=Nat.card G := by
    classical
    letI := Fintype.ofFinite G
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,AddChar.card_eq]
  have hA := AddSubgroup.index_mul_card (dualKernel H)
  have hH := AddSubgroup.index_mul_card H
  change Nat.card (G ⧸ dualKernel H)*Nat.card (dualKernel H)=Nat.card G at hA
  change Nat.card (Dual G ⧸ H)*Nat.card H=Nat.card (Dual G) at hH
  rw [← annihilator_card (dualKernel H),Nat.card_congr (dualKernelEquiv H)] at hA
  rw [← annihilator_card H,hd] at hH
  have he : Nat.card (annihilator (dualKernel H))=Nat.card H := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α:=annihilator H))
    rw [hA, mul_comm, hH]
  exact (AddSubgroup.eq_of_le_of_card_ge h₁ he.le).symm

#print axioms annihilator_card
#print axioms annihilator_dualKernel

end
end PermutationPolytope
