module

public import Witness.ProjectiveThreeThreeRowCertificate

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.whnf.reducibleClassField false
set_option backward.defeqAttrib.useBackward true
set_option backward.dsimp.useDefEqAttr false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Matrix
open scoped MatrixGroups

namespace HS.AlmostSimple.ThreeThreePairRows

open ThreeThreePairTrace

private local instance : DecidableEq SLThreeThree :=
  inferInstanceAs (DecidableEq {m : Mat // m.det = 1})

private theorem traceSquare_zero_of_cube (B : Mat) (h : B^3=1) : traceSquare B = 0 := by
  rw [traceSquare_eq]
  apply trace_zero_of_cube_one
  rw [← pow_mul,show (2:ℕ)*3=3*2 by decide,pow_mul,h,one_pow]

private theorem product_pow_matrix (A B : SLThreeThree) (m n : ℕ) :
    (A^m*B)^n = 1 ↔ (A.val^m*B.val)^n = 1 := by
  have mp (x : SLThreeThree) (d : ℕ) : (x^d).val = x.val^d :=
    Matrix.SpecialLinearGroup.coe_pow x d
  have mm (x y : SLThreeThree) : (x*y).val = x.val*y.val := rfl
  have mo : (1:SLThreeThree).val = 1 := rfl
  rw [Subtype.ext_iff]
  change ((A^m*B)^n).val = (1:SLThreeThree).val ↔ _
  rw [mp,mm,mp,mo]

set_option maxHeartbeats 3000000 in
theorem normalizedPair (a b : K) (B : SLThreeThree) (hA : (slThreeThreeCompanion a b)^13=1)
    (hB : B^3=1) (h7 : ((slThreeThreeCompanion a b)^7*B)^3=1)
    (h8 : ((slThreeThreeCompanion a b)^8*B)^4=1)
    (h8' : ((slThreeThreeCompanion a b)^8*B)^2≠1) :
    ∃ (j : Fin 2) (n : Fin 13), slThreeThreeCompanion a b = first j ∧ B = firstPower j n := by
  obtain ⟨i,hi⟩ := companionRows a b hA
  have hb : B.val^3 = 1 := congrArg Subtype.val hB
  have hg7 : (seventh i * B.val)^3 = 1 := by
    simpa only [hi,seventh_eq] using (product_pow_matrix (slThreeThreeCompanion a b) B 7 3).mp h7
  have hg8 : (eighth i * B.val)^4 = 1 := by
    simpa only [hi,eighth_eq] using (product_pow_matrix (slThreeThreeCompanion a b) B 8 4).mp h8
  have hg8' : (eighth i * B.val)^2 ≠ 1 := by
    simpa only [hi,eighth_eq] using mt (product_pow_matrix (slThreeThreeCompanion a b) B 8 2).mpr h8'
  obtain ⟨x,hx⟩ := exists_freeEntries_of_trace (seventh i) B.val (pivot_ne i)
    (trace_zero_of_cube_one _ hb) (trace_zero_of_cube_one _ hg7)
  have hOK : candidateOK i B.val := ⟨B.prop,traceSquare_zero_of_cube _ hb,
    traceSquare_zero_of_cube _ hg7,hg8',by rw [← pow_mul]; exact hg8⟩
  have hRows := checkedRows i (x 0) (Fin.tail x)
  dsimp only at hRows
  rw [Fin.cons_self_tail,← hx] at hRows
  obtain ⟨j,n,hfirst,hsecond⟩ := hRows hOK
  exact ⟨j,n,hi.trans hfirst,Subtype.ext hsecond⟩

theorem first_pow_thirteen : ∀ j : Fin 2, (first j)^13 = 1 := by decide +kernel

theorem firstPower_inner (j : Fin 2) (n : Fin 13) :
    firstPower j n = MulAut.conj ((first j)^n.val) second := by
  have hh : (first j)^n.val * (first j)^(13-n.val) = 1 := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt n.isLt),first_pow_thirteen]
  have he : (first j)^(13-n.val) = ((first j)^n.val)⁻¹ := by
    calc
      _ = ((first j)^n.val)⁻¹ * ((first j)^n.val * (first j)^(13-n.val)) := by simp
      _ = _ := by rw [hh,mul_one]
  simp only [firstPower,he,MulAut.conj_apply]

#print axioms normalizedPair
#print axioms firstPower_inner

end HS.AlmostSimple.ThreeThreePairRows
