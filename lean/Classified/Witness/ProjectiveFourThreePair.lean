module

public import Witness.ProjectiveFourThreePairRows
public import Witness.ProjectiveFourThreeSylow

@[expose] public section

open Matrix
open scoped MatrixGroups Pointwise

namespace HS.AlmostSimple.TernaryRankOne.PSL43Pair

theorem pair_generates (N : Subgroup Four) (hA : A∈N) (hB : B∈N) :
    N=⊤ := by
  have hAi : Ainv = A⁻¹ := opposite_inv 0
  have hBi : Binv = B⁻¹ := opposite_inv 2
  have hc (i : Fin 4) : letter i∈N := by
    fin_cases i
    · exact hA
    · change Ainv∈N
      rw [hAi]
      exact N.inv_mem hA
    · exact hB
    · change Binv∈N
      rw [hBi]
      exact N.inv_mem hB
  have hrow (n : ℕ) :
      ∀ r : Row, r.val=n → ∃ g : Four, g∈N ∧ g.val=state r := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro r hr
      by_cases h0 : r=0
      · subst r
        exact ⟨B,hB,state_zero.symm⟩
      obtain ⟨hp,hs⟩ := state_step r h0
      obtain ⟨g,hg,he⟩ := ih _ (hr ▸ hp) (parent r) rfl
      have hx := hc (tag r)
      have hy := hc (opposite (tag r))
      refine ⟨letter (tag r)*g*letter (opposite (tag r)),N.mul_mem (N.mul_mem hx hg) hy,?_⟩
      change (letter (tag r)).val*g.val*(letter (opposite (tag r))).val=state r
      rwa [he]
  apply eq_top_of_elementary
  intro i j h a
  have hraw (b : K) : (elementary i j h b).val=Matrix.transvection i j b :=
    element_basis i j h b
  obtain ⟨g,hg,he⟩ := hrow (target i j).val (target i j) rfl
  rw [state_target i j h] at he
  have h1 : elementary i j h 1∈N := (Subtype.ext he : g=elementary i j h 1) ▸ hg
  rcases (by decide +kernel : ∀ x : K, x=0 ∨ x=1 ∨ x=1+1) a with rfl | rfl | rfl
  · have h0 : elementary i j h 0 = 1 := by
      apply Subtype.ext
      rw [hraw,Matrix.transvection_zero]
      rfl
    rw [h0]
    exact N.one_mem
  · exact h1
  · have hh : elementary i j h 1 * elementary i j h 1=elementary i j h (1+1) := by
      apply Subtype.ext
      change (elementary i j h 1).val*(elementary i j h 1).val=(elementary i j h (1+1)).val
      simp only [hraw]
      exact Matrix.transvection_mul_transvection_same i j h 1 1
    exact hh ▸ N.mul_mem h1 h1

abbrev AP : PSL(4,K) := project 4 A
abbrev BP : PSL(4,K) := project 4 B

theorem psl_pair_hom_ext {G : Type*} [Group G] (f g : PSL(4,K) →* G)
    (hA : f AP=g AP) (hB : f BP=g BP) : f=g := by
  let F := f.comp (project 4)
  let G' := g.comp (project 4)
  have h := pair_generates (F.eqLocus G') hA hB
  apply MonoidHom.ext
  intro x
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center Four) x
  change y ∈ F.eqLocus G'
  rw [h]
  exact Subgroup.mem_top y

private def conjugator : Four := ⟨!![0,2,0,0;0,0,1,0;1,0,0,1;1,0,0,0],by decide +kernel⟩
private def conjugatorInv : Four := ⟨!![0,0,0,1;2,0,0,0;0,1,0,0;0,0,1,2],by decide +kernel⟩

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem conjugator_rel : B = MulAut.conj conjugator (topRight 1).val := by
  have hinv : conjugatorInv=conjugator⁻¹ := by
    have h : conjugator*conjugatorInv=1 := by
      apply Subtype.ext
      decide +kernel
    calc
      conjugatorInv=conjugator⁻¹*(conjugator*conjugatorInv) := by
        rw [←mul_assoc,inv_mul_cancel,one_mul]
      _ = _ := by rw [h,mul_one]
  rw [MulAut.conj_apply,←hinv]
  apply Subtype.ext
  change bRaw=conjugator.val*(topRight 1).val.val*conjugatorInv.val
  rw [show (topRight 1).val.val=Matrix.transvection 0 3 1 from element_basis 0 3 (by decide) 1]
  decide +kernel

theorem automorphism_B_rankOne (f : MulAut (PSL(4,K))) :
    ∃ (u v : V 4) (h : v ⬝ᵥ u=0), f BP = project 4 (element u v h) := by
  let g : MulAut (PSL(4,K)) := f * MulAut.conj (project 4 conjugator)
  obtain ⟨u,v,h,he⟩ := pslFourThree_automorphism_topRight_rankOne g
  refine ⟨u,v,h,?_⟩
  change f (project 4 B) = _
  rw [conjugator_rel]
  simpa only [g,MulAut.mul_apply,MulAut.conj_apply,map_mul,map_inv] using he

#print axioms pair_generates
#print axioms psl_pair_hom_ext
#print axioms automorphism_B_rankOne
end HS.AlmostSimple.TernaryRankOne.PSL43Pair
