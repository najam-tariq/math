module

public import Witness.ProjectiveBinaryFiveGeneratorRows

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace HS.AlmostSimple

open BinaryFiveGeneratorRows

/-- The checked conjugation rows recover all elementary transvections
from the two actual generators. -/
theorem binaryFive_pair_generates (N : Subgroup (BinarySL 5)) (hA : A ∈ N) (hB : B ∈ N) :
    N = ⊤ := by
  have hc (i : Fin 3) : letter i ∈ N := by
    fin_cases i
    · exact hA
    · change Ainv ∈ N
      rw [Ainv_eq]
      exact N.inv_mem hA
    · exact hB
  have hrow (n : ℕ) :
      ∀ r : Row, r.val=n → ∃ g : BinarySL 5, g ∈ N ∧ g.val=state r := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro r hr
      by_cases h0 : r=0
      · subst r
        exact ⟨B,hB,state_zero.symm⟩
      · obtain ⟨hpar,hstep⟩ := state_steps r h0
        obtain ⟨g,hg,hG⟩ := ih _ (hr ▸ hpar) (parent r) rfl
        let x := letter (tag r)
        have hx : x ∈ N := hc _
        have hI : x.val * (x⁻¹).val = (1:Mat) := by
          change (x*x⁻¹).val = (1:BinarySL 5).val
          rw [mul_inv_cancel]
        refine ⟨x*g*x⁻¹,N.mul_mem (N.mul_mem hx hg) (N.inv_mem hx),?_⟩
        change x.val*g.val*(x⁻¹).val = state r
        rw [hG,hstep,Matrix.mul_assoc,hI,Matrix.mul_one]
  apply binarySl_eq_top_of_transvections N
  rintro ⟨i,j,hij,c⟩
  rcases (by decide : ∀ z : ZMod 2, z=0 ∨ z=1) c with rfl | rfl
  · have hzero : binaryTransvection ⟨i,j,hij,0⟩ = 1 :=
      Subtype.ext (Matrix.transvection_zero i j)
    rw [hzero]
    exact N.one_mem
  · obtain ⟨g,hg,hmat⟩ := hrow (target i j).val (target i j) rfl
    rw [state_target i j hij] at hmat
    exact (Subtype.ext hmat : g = binaryTransvection ⟨i,j,hij,1⟩) ▸ hg

theorem binaryFive_hom_ext_of_pair {G : Type*} [Group G] (f g : BinarySL 5 →* G)
    (hA : f A = g A) (hB : f B = g B) : f=g := by
  have h := binaryFive_pair_generates (f.eqLocus g) hA hB
  apply MonoidHom.ext
  intro x
  change x ∈ f.eqLocus g
  rw [h]
  exact Subgroup.mem_top x

#print axioms binaryFive_pair_generates
#print axioms binaryFive_hom_ext_of_pair
end HS.AlmostSimple
