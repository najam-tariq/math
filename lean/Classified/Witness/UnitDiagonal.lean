module

public import Witness.UnitFour

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix Finset
variable [Finite K] [CharP K 2]

theorem realize_rot (h : FieldSize K 2) (i : Fin 4) {b : K} (hb : b≠0) (z : Vec K 4) :
    let W := standardWindow K 4
    ∃ g : SU K 6, g.val *ᵥ W.v=W.v ∧ g.val *ᵥ W.L z=W.L (rot i b z) := by
  let f : Vec K 4 := fun j => if j=i then 1 else b
  let r : Vec K 6 := Fin.cons 1 (Fin.cons 1 f)
  have hu (j) : norm (r j)=1 := by
    cases j using Fin.cases
    · simp [r,norm]
    rename_i j
    cases j using Fin.cases
    · simp [r,norm]
    simp only [r,Fin.cons_succ,f]
    split
    · simp [norm]
    exact one_norm h hb

  have hd : (diagonal r).det=1 := by
    have ht := one_norm h hb
    rw [norm_pow h] at ht
    rw [det_diagonal,Fin.prod_univ_succ,Fin.prod_univ_succ]
    simp only [r,Fin.cons_zero,Fin.cons_succ,one_mul]
    rw [←mul_prod_erase _ _ (mem_univ i),show f i=1 by simp [f],one_mul,
      prod_congr rfl (show ∀ j∈univ.erase i, f j=b from fun j hj => if_neg (mem_erase.mp hj).1),
      prod_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    exact ht
  refine ⟨⟨diagonal r,diag_mem _ hu,hd⟩,?_,?_⟩
  · funext j
    rw [mulVec_diagonal]
    cases j using Fin.cases
    · simp [r,standardWindow]
    rename_i j
    cases j using Fin.cases <;> simp [r,standardWindow]
  funext j
  rw [mulVec_diagonal]
  cases j using Fin.cases
  · simp [r,standardWindow,skip]
  rename_i j
  cases j using Fin.cases
  · simp [r,standardWindow,skip]
  simp [r,standardWindow,skip,rot,f,ite_mul]

#print axioms realize_rot

end
end HS.AlmostSimple.Hermitian
