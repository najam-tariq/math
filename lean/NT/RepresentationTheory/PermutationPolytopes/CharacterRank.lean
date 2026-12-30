import NT.RepresentationTheory.PermutationPolytopes.AffineDimension
import NT.RepresentationTheory.PermutationPolytopes.OrbitCharacters

namespace PermutationPolytope

open scoped BigOperators
open Finset Module

noncomputable section

variable {G Y : Type*} [AddCommGroup G] [Fintype G] [AddAction G Y]

def charCoordinate (a : G → ℂ) (χ : Dual G) : ℂ :=
  (AddChar.complexBasis G).repr a χ

theorem charExpansion (a : G → ℂ) (g : G) :
    a g=∑ χ : Dual G, charCoordinate a χ*χ g := by
  have h := congrFun ((AddChar.complexBasis G).sum_repr a) g
  simpa only [charCoordinate,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,AddChar.complexBasis_apply] using h.symm

private theorem entryExpansion (a : G → ℂ) (x y : Y) :
    combinedEntry ℂ a x y=∑ χ : Dual G, charCoordinate a χ*combinedEntry ℂ χ x y := by
  unfold combinedEntry
  simp_rw [charExpansion a,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]

private theorem sum_charCoordinate (a : G → ℂ) :
    (∑ g, a g)=charCoordinate a 0*(Fintype.card G:ℂ) := by
  classical
  simp_rw [charExpansion a]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,AddChar.sum_eq_ite,mul_ite,mul_zero]
  simp

theorem kernel_character_coordinate {a : G → ℂ} (h : a∈(augmentedMap (Y:=Y) ℂ).ker)
    (χ : Dual G) (hχ : χ=0 ∨ actionSupports χ Y) : charCoordinate a χ=0 := by
  classical
  obtain ⟨ha,hb⟩ := (mem_augmentedKernel (Y:=Y) ℂ a).mp h
  rcases hχ with rfl | ⟨y,hy⟩
  · rw [sum_charCoordinate] at ha
    exact (mul_eq_zero.mp ha).resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  · let K := AddAction.stabilizer G y
    let c (ψ : Dual G) : ℂ :=
      if ψ∈annihilator K then charCoordinate a ψ*(Nat.card K:ℂ) else 0
    have he : (∑ ψ : Dual G, c ψ • (ψ : G → ℂ))=0 := by
      funext g
      have hh := hb (g+ᵥy) y
      rw [entryExpansion] at hh
      simp_rw [combinedCharacterEntry,mul_ite,mul_zero,← mul_assoc] at hh
      simpa only [c,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,ite_mul,zero_mul] using hh
    have hc : c χ=0 := (Fintype.linearIndependent_iff.mp (AddChar.linearIndependent G ℂ)) c he χ
    simp only [c,show χ ∈ annihilator K from hy,if_pos] at hc
    exact (mul_eq_zero.mp hc).resolve_right (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

def Invisible (G Y : Type*) [AddCommGroup G] [AddAction G Y] :=
  {χ : Dual G // χ≠0 ∧ ¬actionSupports χ Y}

theorem augmentedKernel_eq_invisible_span :
    (augmentedMap (G:=G) (Y:=Y) ℂ).ker =
      Submodule.span ℂ (Set.range (fun ψ : Invisible G Y => (ψ.val : G → ℂ))) := by
  classical
  apply le_antisymm
  · intro a ha
    rw [← (AddChar.complexBasis G).sum_repr a]
    apply Submodule.sum_mem
    intro χ _
    by_cases hv : χ=0 ∨ actionSupports χ Y
    · rw [show (AddChar.complexBasis G).repr a χ=0 from kernel_character_coordinate ha χ hv,zero_smul]
      exact Submodule.zero_mem _
    · apply Submodule.smul_mem
      apply Submodule.subset_span
      exact ⟨⟨χ,not_or.mp hv⟩,by simp⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨χ,rfl⟩
    apply (mem_augmentedKernel (Y:=Y) ℂ _).mpr
    exact ⟨by rw [AddChar.sum_eq_ite,if_neg χ.property.1],
      (combinedCharacterEntry_zero_iff χ.val).mpr χ.property.2⟩

theorem complexKernel_finrank [Fintype (Invisible G Y)] :
    Module.finrank ℂ (augmentedMap (G:=G) (Y:=Y) ℂ).ker=Fintype.card (Invisible G Y) := by
  rw [augmentedKernel_eq_invisible_span]
  exact finrank_span_eq_card ((AddChar.linearIndependent G ℂ).comp _ Subtype.val_injective)

theorem representationPolytopeDim_add_one_eq_support_card
    [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype {χ : Dual G // actionSupports χ Y}] :
    representationPolytopeDim (G:=G) (Y:=Y)+1=Fintype.card {χ : Dual G // actionSupports χ Y} := by
  classical
  have hz : actionSupports (0 : Dual G) Y := ⟨Classical.choice ‹Nonempty Y›,AddSubgroup.zero_mem _⟩
  have he : Invisible G Y = {χ : Dual G // ¬actionSupports χ Y} := by
    unfold Invisible
    congr 1
    funext χ
    apply propext
    constructor
    · exact And.right
    · intro h
      exact ⟨fun hh => h (hh ▸ hz),h⟩
  letI : Fintype (Invisible G Y) := by unfold Invisible; exact Fintype.ofFinite _
  have hi : Fintype.card (Invisible G Y) = Fintype.card (Dual G)-
      Fintype.card {χ : Dual G // actionSupports χ Y} := by
    let e := Equiv.cast he
    rw [Fintype.card_congr e,Fintype.card_subtype_compl]
  have hh := real_dimension_add_ker (G:=G) (Y:=Y)
  rw [real_complex_ker_finrank,complexKernel_finrank,hi,AddChar.card_eq] at hh
  have hle : Fintype.card {χ : Dual G // actionSupports χ Y} ≤ Fintype.card G := by
    calc
      _ ≤ Fintype.card (Dual G) := Fintype.card_le_of_injective
        (fun x : {χ : Dual G // actionSupports χ Y} => x.val) Subtype.val_injective
      _ = _ := AddChar.card_eq
  omega

#print axioms representationPolytopeDim_add_one_eq_support_card

end
end PermutationPolytope
