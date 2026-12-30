module

public import Witness.TernaryProjectiveAction
public import Mathlib.GroupTheory.Commutator.Basic

@[expose] public section

open Matrix
open scoped MatrixGroups commutatorElement

namespace HS.AlmostSimple.TernaryRankOne

abbrev Four := SL(4,K)

def elementary (i j : Fin 4) (h : i≠j) (a : K) : Four :=
  element (Pi.single i 1) (Pi.single j a) (by rw [dotProduct_single_one]; simp [h])

private def turn (i j : Fin 4) (h : i≠j) : Four :=
  elementary i j h 1 * elementary j i h.symm (-1) * elementary i j h 1

private def flip (i j : Fin 4) (h : i≠j) : Four := turn i j h ^ 2

private def diagonalWord (i : Fin 8) : Four :=
  ![1, flip 0 1 (by decide), flip 0 2 (by decide), flip 0 3 (by decide),
    flip 1 2 (by decide), flip 1 3 (by decide), flip 2 3 (by decide),
    flip 0 1 (by decide)*flip 2 3 (by decide)] i

set_option maxRecDepth 15000 in
private theorem diagonal_checks :
    ∀ d : V 4, (diagonal d).det=1 → ∃ i : Fin 8, (diagonalWord i).val=diagonal d := by
  decide +kernel

theorem eq_top_of_elementary (N : Subgroup Four)
    (h : ∀ (i j : Fin 4) (hij : i≠j) (a : K), elementary i j hij a ∈ N) : N=⊤ := by
  have ht (i j : Fin 4) (hij : i≠j) : turn i j hij ∈ N :=
    N.mul_mem (N.mul_mem (h i j hij 1) (h j i hij.symm (-1))) (h i j hij 1)
  have hf (i j : Fin 4) (hij : i≠j) : flip i j hij ∈ N := N.pow_mem (ht i j hij) 2
  have hd (i : Fin 8) : diagonalWord i ∈ N := by
    fin_cases i
    · exact N.one_mem
    · exact hf 0 1 _
    · exact hf 0 2 _
    · exact hf 0 3 _
    · exact hf 1 2 _
    · exact hf 1 3 _
    · exact hf 2 3 _
    · exact N.mul_mem (hf 0 1 _) (hf 2 3 _)
  apply top_unique
  intro g _
  let P (m : Mat 4) := ∃ u : Four, u∈N ∧ u.val=m
  have he : P g.val := by
    apply Matrix.diagonal_transvection_induction P g.val
    · intro d he
      obtain ⟨i,hi⟩ := diagonal_checks d (he.trans g.prop)
      exact ⟨diagonalWord i,hd i,hi⟩
    · intro t
      exact ⟨elementary t.i t.j t.hij t.c,h _ _ _ _,element_basis t.i t.j t.hij t.c⟩
    · rintro A B ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
      exact ⟨a*b,N.mul_mem ha hb,rfl⟩
  obtain ⟨u,hu,huG⟩ := he
  exact (Subtype.ext huG : u=g) ▸ hu

private theorem third_coordinate : ∀ i j : Fin 4, ∃ k : Fin 4, i≠k ∧ k≠j := by decide

private theorem commutator_transvection (i j k : Fin 4)
    (hij : i≠j) (hik : i≠k) (hkj : k≠j) (r : K) :
    ⁅elementary i k hik 1,elementary k j hkj r⁆=elementary i j hij r := by
  let a := elementary i k hik 1
  let b := elementary k j hkj r
  let c := elementary i j hij r
  let X : Mat 4 := single i k 1
  let Y : Mat 4 := single k j r
  let Z : Mat 4 := single i j r
  have hXY : X*Y=Z := by simp [X,Y,Z,Matrix.single_mul_single_same]
  have hYX : Y*X=0 := by dsimp [Y,X]; rw [Matrix.single_mul_single_of_ne (h := hij.symm)]
  have hZY : Z*Y=0 := by dsimp [Z,Y]; rw [Matrix.single_mul_single_of_ne (h := hkj.symm)]
  have hZX : Z*X=0 := by dsimp [Z,X]; rw [Matrix.single_mul_single_of_ne (h := hij.symm)]
  have hP : a*b=c*(b*a) := by
    apply Subtype.ext
    change a.val*b.val=c.val*(b.val*a.val)
    change (elementary i k hik 1).val*(elementary k j hkj r).val =
      (elementary i j hij r).val*((elementary k j hkj r).val*(elementary i k hik 1).val)
    rw [show (elementary i k hik 1).val=1+X from element_basis i k hik 1,
      show (elementary k j hkj r).val=1+Y from element_basis k j hkj r,
      show (elementary i j hij r).val=1+Z from element_basis i j hij r]
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul,hXY,hYX,hZY,hZX,add_zero]
    abel
  change ⁅a,b⁆=c
  calc
    _ = a*b*(b*a)⁻¹ := by rw [commutatorElement_def,_root_.mul_inv_rev,mul_assoc]
    _ = c := by rw [hP,mul_inv_cancel_right]

theorem projective_four_perfect : commutator (PSL(4,K))=⊤ := by
  let N := (commutator (PSL(4,K))).comap (project 4)
  have hN : N=⊤ := by
    apply eq_top_of_elementary
    intro i j hij a
    obtain ⟨k,hik,hkj⟩ := third_coordinate i j
    change project 4 (elementary i j hij a) ∈ commutator (PSL(4,K))
    rw [← commutator_transvection i j k hij hik hkj a,map_commutatorElement]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  apply top_unique
  intro x _
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center Four) x
  change g∈N
  rw [hN]
  exact Subgroup.mem_top g

theorem projective_four_nontrivial : Nontrivial (PSL(4,K)) := by
  let t := elementary 0 1 (by decide) 1
  refine ⟨project 4 t,1,?_⟩
  intro h
  have hZ := (QuotientGroup.eq_one_iff t).mp h
  obtain ⟨a,_,he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hZ
  have h' := congrArg (fun M : Mat 4 => M 0 1) he
  change (Matrix.scalar (Fin 4) a) 0 1=t.val 0 1 at h'
  have ht : t.val 0 1=1 := by decide +kernel
  simpa [Matrix.scalar_apply,ht] using h'

#print axioms eq_top_of_elementary
#print axioms projective_four_perfect
#print axioms projective_four_nontrivial
end HS.AlmostSimple.TernaryRankOne
