module

public import Witness.BinaryProjectiveAction
public import Mathlib.GroupTheory.Commutator.Basic

@[expose] public section

open Matrix
open scoped MatrixGroups commutatorElement

namespace HS.AlmostSimple.BinaryRankOne

private theorem third_coordinate (n : ℕ) (i j : Fin (n+3)) :
    ∃ k : Fin (n+3), i≠k ∧ k≠j := by
  let x : Fin (n+3) := ⟨0,by omega⟩
  let y : Fin (n+3) := ⟨1,by omega⟩
  let z : Fin (n+3) := ⟨2,by omega⟩
  by_cases hx : i≠x ∧ x≠j
  · exact ⟨x,hx⟩
  by_cases hy : i≠y ∧ y≠j
  · exact ⟨y,hy⟩
  have hx' : i=x ∨ j=x := by tauto
  have hy' : i=y ∨ j=y := by tauto
  have hxy : x≠y := by
    intro h
    have q := congrArg Fin.val h
    change (0:ℕ)=1 at q
    omega
  have hzx : z≠x := by
    intro h
    have q := congrArg Fin.val h
    change (2:ℕ)=0 at q
    omega
  have hzy : z≠y := by
    intro h
    have q := congrArg Fin.val h
    change (2:ℕ)=1 at q
    omega
  refine ⟨z,?_,?_⟩
  · intro h
    have ha := hx'.resolve_left (fun hi => hzx (h.symm.trans hi))
    have hb := hy'.resolve_left (fun hi => hzy (h.symm.trans hi))
    exact hxy (ha.symm.trans hb)
  · intro h
    have ha := hx'.resolve_right (fun hj => hzx (h.trans hj))
    have hb := hy'.resolve_right (fun hj => hzy (h.trans hj))
    exact hxy (ha.symm.trans hb)

private theorem commutator_transvection {n : ℕ} (i j k : Fin n)
    (hij : i≠j) (hik : i≠k) (hkj : k≠j) :
    ⁅binaryTransvection ⟨i,k,hik,1⟩,binaryTransvection ⟨k,j,hkj,1⟩⁆ =
      binaryTransvection ⟨i,j,hij,1⟩ := by
  let a := binaryTransvection ⟨i,k,hik,1⟩
  let b := binaryTransvection ⟨k,j,hkj,1⟩
  let c := binaryTransvection ⟨i,j,hij,1⟩
  let X : Mat n := single i k 1
  let Y : Mat n := single k j 1
  let Z : Mat n := single i j 1
  have hXY : X*Y=Z := by
    simp [X,Y,Z,Matrix.single_mul_single_same]
  have hYX : Y*X=0 := by dsimp [Y,X]; rw [Matrix.single_mul_single_of_ne (h := hij.symm)]
  have hZY : Z*Y=0 := by dsimp [Z,Y]; rw [Matrix.single_mul_single_of_ne (h := hkj.symm)]
  have hZX : Z*X=0 := by dsimp [Z,X]; rw [Matrix.single_mul_single_of_ne (h := hij.symm)]
  have hP : a*b=c*(b*a) := by
    apply Subtype.ext
    change (1+X)*(1+Y) = (1+Z)*((1+Y)*(1+X))
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul,hXY,hYX,hZY,hZX,add_zero]
    abel
  change ⁅a,b⁆=c
  calc
    _ = a*b*(b*a)⁻¹ := by rw [commutatorElement_def,_root_.mul_inv_rev,mul_assoc]
    _ = c := by rw [hP,mul_inv_cancel_right]

theorem binary_perfect (n : ℕ) : commutator (BinarySL (n+3)) = ⊤ := by
  apply binarySl_eq_top_of_transvections
  rintro ⟨i,j,hij,c⟩
  rcases (by decide : ∀ t : K, t=0 ∨ t=1) c with hc | hc
  · subst c
    have hzero : binaryTransvection ⟨i,j,hij,0⟩=1 :=
      Subtype.ext (Matrix.transvection_zero i j)
    rw [hzero]
    exact Subgroup.one_mem _
  · subst c
    obtain ⟨k,hik,hkj⟩ := third_coordinate n i j
    rw [← commutator_transvection i j k hij hik hkj]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

theorem binary_sl_isSimple (n : ℕ) : IsSimpleGroup (BinarySL (n+3)) := by
  have h01 : (0 : Fin (n+3))≠1 := by
    intro h
    simpa using congrArg Fin.val h
  let t : BinarySL (n+3) := binaryTransvection ⟨0,1,h01,1⟩
  have ht : t≠1 := by
    intro h
    have he := congrArg (fun g : BinarySL (n+3) => g.val 0 1) h
    change (1 + single 0 1 1 : Mat (n+3)) 0 1 = (1 : Mat (n+3)) 0 1 at he
    simp [h01] at he
  letI : Nontrivial (BinarySL (n+3)) := ⟨t,1,ht⟩
  letI : MulAction.IsPreprimitive (BinarySL (n+3)) (Points (n+3)) :=
    MulAction.isPreprimitive_of_is_two_pretransitive (binary_two_pretransitive (n+3))
  exact (binary_iwasawa (n+3)).isSimpleGroup (binary_perfect n) (binary_faithful (n+3))

theorem binary_psl_isSimple (n : ℕ) : IsSimpleGroup (PSL(n+3,ZMod 2)) := by
  letI := binary_sl_isSimple n
  exact (binaryPslEquivSL (by omega : n+3≠0)).isSimpleGroup

#print axioms binary_perfect
#print axioms binary_psl_isSimple
end HS.AlmostSimple.BinaryRankOne
