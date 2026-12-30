import NT.AlgebraicComplexity.MultiplicationLength.VandermondeFamily
import NT.AlgebraicComplexity.MultiplicationLength.RestrictionGeometry

namespace KruskalLength

open Matrix Finset
open scoped Matrix BigOperators

section

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ρ] [Nonempty ι]

omit [Fintype ι] in
/-- The second-mode flattening is injective, because equality can already
be tested on one invertible first-mode slice. -/
theorem factorArray_second_flattening_injective (A : Matrix ρ ι ℝ) (B C : Matrix ρ ρ ℝ)
    (hA : ∀ i j, 0 < A i j) (hB : IsUnit B.det) (hC : IsUnit C.det) :
    Function.Injective (firstFlatten (fun j i k => factorArray A B C i j k)) := by
  intro v w h
  let i : ι := Classical.choice inferInstance
  have hs : (factorSlice A B C i).mulVec v=(factorSlice A B C i).mulVec w := by
    funext k
    have he := congrFun (congrFun h i) k
    simp only [firstFlatten_apply] at he
    simp only [factorSlice,Matrix.mulVec,dotProduct,Matrix.of_apply]
    simpa only [mul_comm] using he
  exact (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
    (factorSlice_unit_det A B C hA hB hC i))) hs

omit [Fintype ι] in
/-- The output-mode coefficient vectors are linearly independent: a single
invertible slice is onto the whole output space. -/
theorem factorArray_output_flattening_injective (A : Matrix ρ ι ℝ) (B C : Matrix ρ ρ ℝ)
    (hA : ∀ i j, 0 < A i j) (hB : IsUnit B.det) (hC : IsUnit C.det) :
    Function.Injective (firstFlatten (fun k i j => factorArray A B C i j k)) := by
  classical
  change Function.Injective (fromCoords (fun k i j => factorArray A B C i j k))
  apply (fromCoords_injective_iff _).mpr
  rw [Fintype.linearIndependent_iff]
  intro f h k
  let i : ι := Classical.choice inferInstance
  have hs (j : ρ) : ∑ l, f l*factorArray A B C i j l=0 := by
    have h' := congrFun (congrFun h i) j
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using h'
  have his := (Matrix.isUnit_iff_isUnit_det _).mpr (factorSlice_unit_det A B C hA hB hC i)
  obtain ⟨v,hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr his (Pi.single k 1)
  have he : ∑ l, f l*((factorSlice A B C i).mulVec v) l=0 := by
    simp only [factorSlice,Matrix.mulVec,dotProduct,Matrix.of_apply,Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ j, (∑ l, f l*factorArray A B C i j l)*v j := by
        simp only [Finset.sum_mul,mul_assoc]
      _ = 0 := by simp [hs]
  simpa only [hv,Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',mem_univ,if_true]
    using he

end

#print axioms factorArray_second_flattening_injective
#print axioms factorArray_output_flattening_injective

end KruskalLength
