module

public import Witness.UnitMove

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.whnf.reducibleClassField false
set_option backward.defeqAttrib.useBackward true
set_option backward.dsimp.useDefEqAttr false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n : ℕ}

def pad (M : Matrix (Fin n) (Fin n) K) : Matrix (Fin (n+1)) (Fin (n+1)) K :=
  Matrix.of (Fin.cons (first K n) (fun i => Fin.cons 0 (M i)))

omit [StarRing K] in
@[simp] theorem pad_zero (M : Matrix (Fin n) (Fin n) K) (j) :
    pad M 0 j=first K n j := by simp [pad]

omit [StarRing K] in
@[simp] theorem pad_left (M : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    pad M i.succ 0=0 := by simp [pad]

omit [StarRing K] in
@[simp] theorem pad_rest (M : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    pad M i.succ j.succ=M i j := by simp [pad]

theorem subblock (M : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (star (pad M) * pad M) i.succ j.succ=(star M * M) i j := by
  simp [star_eq_conjTranspose,Matrix.mul_apply,Fin.sum_univ_succ,first]

theorem pad_iff (M : Matrix (Fin n) (Fin n) K) :
    pad M ∈ U K (n+1) ↔ M ∈ U K n := by
  rw [mem_unitaryGroup_iff',mem_unitaryGroup_iff']
  constructor
  · intro h
    ext i j
    rw [←subblock,h]
    simp [Matrix.one_apply]
  intro h
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp [star_eq_conjTranspose,Matrix.mul_apply,Fin.sum_univ_succ,first]
  · simp [star_eq_conjTranspose,Matrix.mul_apply,Fin.sum_univ_succ,first,Ne.symm (Fin.succ_ne_zero _)]
  · simp [star_eq_conjTranspose,Matrix.mul_apply,Fin.sum_univ_succ,first]
  rw [subblock,h]
  simp [Matrix.one_apply]

theorem reconstruct (g : Fix K n) :
    pad (g.val.val.submatrix Fin.succ Fin.succ)=g.val.val := by
  have col (i) : g.val.val i 0=first K n i :=
    (col_entry g.val i).symm.trans (congrFun g.property i)
  have hinv : (g.val⁻¹).val *ᵥ first K n=first K n := by
    conv_lhs => rhs; rw [←g.property]
    rw [mulVec_mulVec,←UnitaryGroup.mul_val,inv_mul_cancel,UnitaryGroup.one_val,one_mulVec]
  have row (j) : g.val.val 0 j=first K n j := by
    have hh := (col_entry (g.val⁻¹) j).symm.trans (congrFun hinv j)
    change star (g.val.val 0 j)=first K n j at hh
    simpa [first,Pi.single_apply,apply_ite star] using congrArg star hh
  ext i j
  cases i using Fin.cases
  · rw [pad_zero,row]
  cases j using Fin.cases
  · rw [pad_left,col]; simp [first]
  rw [pad_rest]; rfl

def blockEquiv (K : Type) [Field K] [StarRing K] (n : ℕ) : U K n ≃ Fix K n where
  toFun g := ⟨⟨pad g.val,(pad_iff _).mpr g.property⟩,by
    funext i
    rw [col_entry]
    cases i using Fin.cases <;> simp [first]⟩
  invFun g := ⟨g.val.val.submatrix Fin.succ Fin.succ,
    (pad_iff _).mp (by rw [reconstruct]; exact g.val.property)⟩
  left_inv g := Subtype.ext (Matrix.ext (fun i j => pad_rest g.val i j))
  right_inv g := Subtype.ext (Subtype.ext (reconstruct g))

#print axioms blockEquiv

end
end HS.AlmostSimple.Hermitian
