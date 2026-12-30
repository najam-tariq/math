module

public import Witness.ProjectiveThreeFourNormalizerData
public import Witness.ProjectiveFieldThreeGeneration

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace HS.AlmostSimple.PSL34

def inverseA : SL3 := ⟨!![1,1,0; 0,0,1; 1,0,0],by decide +kernel⟩
def B : SL3 := ⟨!![0,0,1; ζ,1,ζ; 1,0,0],by decide +kernel⟩

def letter : Fin 3 → SL3 := ![A₇,inverseA,B]
def opposite : Fin 3 → Fin 3 := ![1,0,2]

private theorem opposite_mul (j : Fin 3) : (letter j).val*(letter (opposite j)).val=1 := by
  fin_cases j <;> decide +kernel

theorem opposite_inv (j : Fin 3) : letter (opposite j)=(letter j)⁻¹ := by
  have h : letter j * letter (opposite j)=1 := Subtype.ext (opposite_mul j)
  calc
    letter (opposite j)=(letter j)⁻¹*(letter j*letter (opposite j)) := by
      rw [←mul_assoc,inv_mul_cancel,one_mul]
    _ = _ := by rw [h,mul_one]

abbrev WordRow := Fin 49

def wordState : WordRow → M := ![
    !![0,0,1; ζ,1,ζ; 1,0,0],
    !![1,(1+ζ),(1+ζ); 0,0,1; 0,1,0],
    !![ζ,1,ζ; 1,(1+ζ),(1+ζ); ζ,(1+ζ),0],
    !![ζ,1,1; (1+ζ),0,1; 1,ζ,(1+ζ)],
    !![0,ζ,ζ; 0,1,0; (1+ζ),1,0],
    !![(1+ζ),(1+ζ),1; 1,(1+ζ),(1+ζ); 0,0,1],
    !![1,0,0; (1+ζ),(1+ζ),(1+ζ); ζ,1,(1+ζ)],
    !![1,1,0; 0,1,0; 0,0,1],
    !![1,1,0; 0,1,0; 0,ζ,1],
    !![1,0,ζ; 0,1,(1+ζ); 0,0,1],
    !![1,0,0; 0,1,0; ζ,0,1],
    !![1,0,0; 0,1,ζ; 0,0,1],
    !![1,ζ,0; 0,1,0; 0,0,1],
    !![(1+ζ),ζ,ζ; 1,0,1; (1+ζ),(1+ζ),ζ],
    !![ζ,(1+ζ),0; (1+ζ),ζ,0; ζ,ζ,1],
    !![ζ,ζ,1; ζ,0,(1+ζ); 1,(1+ζ),(1+ζ)],
    !![ζ,1,(1+ζ); 1,(1+ζ),1; 1,ζ,0],
    !![(1+ζ),ζ,ζ; (1+ζ),ζ,(1+ζ); 1,1,0],
    !![0,1,0; 1,0,0; ζ,ζ,1],
    !![1,0,0; ζ,1,0; 1,0,1],
    !![1,0,1; 0,1,0; 0,0,1],
    !![1,0,0; ζ,1,0; 0,0,1],
    !![1,0,ζ; 0,1,0; 0,0,1],
    !![(1+ζ),(1+ζ),ζ; ζ,ζ,ζ; 1,ζ,0],
    !![1,1,ζ; 0,ζ,1; 0,ζ,ζ],
    !![1,ζ,(1+ζ); 0,(1+ζ),(1+ζ); 0,1,(1+ζ)],
    !![1,0,0; 1,(1+ζ),1; ζ,(1+ζ),(1+ζ)],
    !![(1+ζ),1,(1+ζ); (1+ζ),(1+ζ),1; 0,0,1],
    !![1,0,0; 0,1,0; 1,1,1],
    !![1,0,0; 1,1,0; 0,0,1],
    !![1,0,0; 0,1,1; 0,0,1],
    !![1,0,0; 0,1,0; 1,0,1],
    !![ζ,ζ,ζ; (1+ζ),(1+ζ),ζ; ζ,1,0],
    !![ζ,1,0; ζ,ζ,0; 1,ζ,1],
    !![(1+ζ),0,(1+ζ); ζ,1,(1+ζ); 1,0,(1+ζ)],
    !![1,0,0; 0,(1+ζ),1; 0,(1+ζ),(1+ζ)],
    !![(1+ζ),1,ζ; (1+ζ),(1+ζ),(1+ζ); 0,0,1],
    !![1,0,0; 0,1,0; 0,1,1],
    !![ζ,ζ,(1+ζ); ζ,0,ζ; ζ,1,(1+ζ)],
    !![1,ζ,1; 0,0,(1+ζ); 0,ζ,0],
    !![0,0,ζ; 0,1,0; (1+ζ),0,0],
    !![(1+ζ),(1+ζ),0; 1,(1+ζ),0; 0,0,1],
    !![1,0,0; 1,ζ,(1+ζ); 1,(1+ζ),ζ],
    !![(1+ζ),1,(1+ζ); ζ,0,(1+ζ); ζ,1,ζ],
    !![0,ζ,1; 0,1,0; 1,ζ,0],
    !![(1+ζ),ζ,ζ; 0,1,0; ζ,ζ,(1+ζ)],
    !![1,ζ,ζ; 0,1,0; 0,0,1],
    !![1,0,0; ζ,1,ζ; 0,0,1],
    !![1,0,0; 0,1,0; 0,ζ,1]]
def wordParent : WordRow → WordRow := ![
    0,
    0,
    1,
    2,
    3,
    4,
    5,
    6,
    0,
    8,
    9,
    10,
    11,
    1,
    13,
    14,
    15,
    16,
    17,
    18,
    19,
    11,
    21,
    13,
    23,
    24,
    25,
    26,
    27,
    28,
    7,
    30,
    15,
    32,
    33,
    34,
    35,
    36,
    8,
    38,
    39,
    40,
    41,
    42,
    43,
    44,
    45,
    46,
    47]
def wordTag : WordRow → Fin 3 := ![
    0,
    1,
    2,
    1,
    2,
    0,
    0,
    2,
    0,
    0,
    2,
    1,
    1,
    1,
    1,
    2,
    0,
    2,
    1,
    1,
    2,
    2,
    1,
    2,
    0,
    2,
    1,
    1,
    2,
    1,
    0,
    0,
    1,
    2,
    1,
    1,
    1,
    2,
    2,
    0,
    0,
    0,
    2,
    0,
    0,
    2,
    0,
    0,
    0]

private def targets : Fin 3 → Fin 3 → Fin 2 → WordRow :=
  ![
    ![
    ![
    0,
    0],
    ![
    7,
    12],
    ![
    20,
    22]],
    ![
    ![
    29,
    21],
    ![
    0,
    0],
    ![
    30,
    11]],
    ![
    ![
    31,
    10],
    ![
    37,
    48],
    ![
    0,
    0]]]

def targetScalar : Fin 2 → K := ![1,ζ]

theorem word_state_zero : wordState 0=B.val := rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem word_state_step (r : WordRow) (hr : r≠0) :
    (wordParent r).val<r.val ∧
    (letter (wordTag r)).val * wordState (wordParent r) *
      (letter (opposite (wordTag r))).val=wordState r := by
  revert hr r
  decide +kernel

theorem word_state_target (i j : Fin 3) (h : i≠j) (k : Fin 2) :
    wordState (targets i j k)=Matrix.transvection i j (targetScalar k) := by
  revert h k j i
  decide +kernel

theorem pair_generates (N : Subgroup SL3) (hA : A₇∈N) (hB : B∈N) : N=⊤ := by
  have hInv : inverseA=A₇⁻¹ := opposite_inv 0
  have hc (i : Fin 3) : letter i∈N := by
    fin_cases i
    · exact hA
    · change inverseA∈N
      rw [hInv]
      exact N.inv_mem hA
    · exact hB
  have hrow (n : ℕ) :
      ∀ r : WordRow, r.val=n → ∃ g : SL3, g∈N ∧ g.val=wordState r := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro r hr
      by_cases h0 : r=0
      · subst r
        exact ⟨B,hB,word_state_zero.symm⟩
      obtain ⟨hp,hs⟩ := word_state_step r h0
      obtain ⟨g,hg,he⟩ := ih _ (hr ▸ hp) (wordParent r) rfl
      have hx := hc (wordTag r)
      have hy := hc (opposite (wordTag r))
      refine ⟨letter (wordTag r)*g*letter (opposite (wordTag r)),N.mul_mem (N.mul_mem hx hg) hy,?_⟩
      change (letter (wordTag r)).val*g.val*(letter (opposite (wordTag r))).val=wordState r
      rwa [he]
  apply FieldRankOne.eq_top_of_elementary_three N
  intro i j h a
  have hraw (x : K) : (FieldRankOne.elementary i j h x).val=Matrix.transvection i j x :=
    FieldRankOne.element_basis i j h x
  have htarget (k : Fin 2) : FieldRankOne.elementary i j h (targetScalar k)∈N := by
    obtain ⟨g,hg,he⟩ := hrow (targets i j k).val (targets i j k) rfl
    rw [word_state_target i j h k,←hraw] at he
    exact (Subtype.ext he : g=FieldRankOne.elementary i j h (targetScalar k)) ▸ hg
  have h1 : FieldRankOne.elementary i j h (1:K)∈N := htarget 0
  have hζ : FieldRankOne.elementary i j h ζ∈N := htarget 1
  rcases field_elements a with rfl | rfl | rfl | rfl
  · have h0 : FieldRankOne.elementary i j h (0:K) = 1 := by
      apply Subtype.ext
      rw [hraw,Matrix.transvection_zero]
      rfl
    rw [h0]
    exact N.one_mem
  · exact h1
  · exact hζ
  · have hh : FieldRankOne.elementary i j h (1:K) * FieldRankOne.elementary i j h ζ
        = FieldRankOne.elementary i j h (1+ζ) := by
      apply Subtype.ext
      change (FieldRankOne.elementary i j h (1:K)).val*(FieldRankOne.elementary i j h ζ).val=_
      simp only [hraw]
      exact Matrix.transvection_mul_transvection_same i j h 1 ζ
    exact hh ▸ N.mul_mem h1 hζ

abbrev AP := proj A₇
abbrev BP := proj B

theorem projective_pair_hom_ext {G : Type*} [Group G] (f g : Projective3 →* G)
    (hA : f AP=g AP) (hB : f BP=g BP) : f=g := by
  let F := f.comp proj
  let G' := g.comp proj
  have h := pair_generates (F.eqLocus G') hA hB
  apply MonoidHom.ext
  intro x
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL3) x
  change y ∈ F.eqLocus G'
  rw [h]
  exact Subgroup.mem_top y

theorem BP_square_one : BP^2=1 := by
  have hB : B^2=1 := Subtype.ext (by decide +kernel)
  exact (map_pow proj B 2).symm.trans (hB ▸ map_one proj)

#print axioms word_state_step
#print axioms pair_generates
#print axioms projective_pair_hom_ext
#print axioms BP_square_one
end HS.AlmostSimple.PSL34
