import NT.AlgebraicComplexity.MultiplicationLength.Factorization

namespace KruskalLength

open MvPolynomial Matrix Finset
open scoped BigOperators Matrix

section Kernel

variable {ι κ Ω ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]

/-- The linear table of the first-mode slices, contracted with the first input. -/
noncomputable def firstFlatten (X : ι → κ → Ω → ℝ) :
    (ι → ℝ) →ₗ[ℝ] (κ → Ω → ℝ) :=
  ∑ i, (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ).smulRight (X i)

omit [Fintype κ] in
@[simp] theorem firstFlatten_apply (X : ι → κ → Ω → ℝ) (u : ι → ℝ) (j : κ) (k : Ω) :
    firstFlatten X u j k=∑ i, u i*X i j k := by
  simp [firstFlatten,LinearMap.sum_apply,LinearMap.smulRight_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul]

theorem arrayEval_firstFlatten (X : ι → κ → Ω → ℝ) (u : ι → ℝ) (v : κ → ℝ) (k : Ω) :
    arrayEval X u v k = ∑ j, (firstFlatten X u j k)*v j := by
  unfold arrayEval
  rw [Finset.sum_comm]
  simp only [firstFlatten_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem firstFlatten_ker_iff (X : ι → κ → Ω → ℝ) (u : ι → ℝ) :
    u ∈ LinearMap.ker (firstFlatten X) ↔ ∀ v : κ → ℝ, arrayEval X u v=0 := by
  classical
  constructor
  · intro hu v
    have h := LinearMap.mem_ker.mp hu
    funext k
    rw [arrayEval_firstFlatten,h]
    simp
  · intro h
    apply LinearMap.mem_ker.mpr
    funext j k
    have he := congrFun (h (Pi.single j 1)) k
    simpa [arrayEval_firstFlatten,Pi.single_apply,mul_ite] using he

private noncomputable def firstMatrix (X : ι → ρ → ρ → ℝ) (u : ι → ℝ) : Matrix ρ ρ ℝ :=
  Matrix.of fun k j => firstFlatten X u j k

variable [DecidableEq ρ]

theorem factorArray_firstMatrix (A : Matrix ρ ι ℝ) (B C : Matrix ρ ρ ℝ) (u : ι → ℝ) :
    firstMatrix (factorArray A B C) u = C * diagonal (A.mulVec u) * B := by
  classical
  ext k j
  simp only [firstMatrix,Matrix.of_apply,firstFlatten_apply]
  change _ = ∑ l, (C*diagonal (A.mulVec u)) k l*B l j
  simp only [factorArray,Matrix.mul_diagonal,Matrix.mulVec,dotProduct,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem factorArray_common_kernel (A : Matrix ρ ι ℝ) (B C : Matrix ρ ρ ℝ)
    (hB : IsUnit B.det) (hC : IsUnit C.det) :
    LinearMap.ker (firstFlatten (factorArray A B C))=LinearMap.ker A.mulVecLin := by
  classical
  ext u
  simp only [LinearMap.mem_ker,Matrix.mulVecLin_apply]
  constructor
  · intro h
    have hmat : firstMatrix (factorArray A B C) u=0 := by
      ext i j
      change firstFlatten (factorArray A B C) u j i=(0:ℝ)
      rw [h]
      rfl
    rw [factorArray_firstMatrix] at hmat
    have hd : diagonal (A.mulVec u)=0 := by
      have he := congrArg (fun D : Matrix ρ ρ ℝ => C⁻¹*D*B⁻¹) hmat
      change C⁻¹*(C*diagonal (A.mulVec u)*B)*B⁻¹=C⁻¹*0*B⁻¹ at he
      have ha : C⁻¹*(C*diagonal (A.mulVec u)*B)*B⁻¹=
          (C⁻¹*C)*diagonal (A.mulVec u)*(B*B⁻¹) := by simp only [Matrix.mul_assoc]
      rw [ha,Matrix.nonsing_inv_mul _ hC,Matrix.mul_nonsing_inv _ hB,Matrix.one_mul,Matrix.mul_one,
        Matrix.mul_zero,Matrix.zero_mul] at he
      exact he
    funext l
    have he := congrArg (fun D : Matrix ρ ρ ℝ => D l l) hd
    simpa using he
  · intro h
    have hm := factorArray_firstMatrix A B C u
    have hz : diagonal (0 : ρ → ℝ)=(0 : Matrix ρ ρ ℝ) := by ext i j; simp [Matrix.diagonal_apply]
    rw [h,hz,Matrix.mul_zero,Matrix.zero_mul] at hm
    funext j k
    have he := congrArg (fun D : Matrix ρ ρ ℝ => D k j) hm
    exact he

theorem factorArray_compression_zero {μ : Type*} (A : Matrix ρ ι ℝ) (B C : Matrix ρ ρ ℝ)
    (hB : IsUnit B.det) (hC : IsUnit C.det) (T : μ → ι → ℝ)
    (hT : ∀ i, T i ∈ LinearMap.ker A.mulVecLin) : compress (factorArray A B C) T=0 := by
  funext i j k
  have hm := factorArray_common_kernel A B C hB hC
  have ht := LinearMap.mem_ker.mp (hm.symm ▸ hT i)
  have he := congrFun (congrFun ht j) k
  simpa [compress] using he

end Kernel

section Vandermonde

def integerNode {n : ℕ} (i : Fin n) : ℝ := (i.val:ℝ)+1

theorem integerNode_pos {n : ℕ} (i : Fin n) : 0 < integerNode i := by
  unfold integerNode
  positivity

theorem integerNode_injective {n : ℕ} : Function.Injective (integerNode (n := n)) := by
  intro i j h
  apply Fin.ext
  unfold integerNode at h
  exact_mod_cast (add_right_cancel h : (i.val:ℝ)=j.val)

noncomputable def leftVandermonde (r : ℕ) : Matrix (Fin r) (Fin (3*r)) ℝ :=
  .of fun j i => integerNode i^j.val

noncomputable def squareVandermonde (r : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  (Matrix.vandermonde integerNode)ᵀ

theorem leftVandermonde_pos (r : ℕ) (l : Fin r) (i : Fin (3*r)) :
    0 < leftVandermonde r l i := pow_pos (integerNode_pos i) _

theorem squareVandermonde_pos (r : ℕ) (i j : Fin r) :
    0 < squareVandermonde r i j := pow_pos (integerNode_pos j) _

theorem squareVandermonde_unit_det (r : ℕ) : IsUnit (squareVandermonde r).det := by
  rw [squareVandermonde,Matrix.det_transpose,isUnit_iff_ne_zero,Matrix.det_vandermonde_ne_zero_iff]
  exact integerNode_injective

/-- Pad by zero outside a square invertible set of columns. -/
theorem mulVec_surj_of_unit_col_submatrix {ρ ι : Type*} [Fintype ρ] [Fintype ι] [DecidableEq ρ]
    (A : Matrix ρ ι ℝ) (e : ρ ↪ ι) (he : IsUnit (A.submatrix id e).det) :
    Function.Surjective A.mulVec := by
  classical
  intro y
  obtain ⟨v,hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr he) y
  let u : ι → ℝ := fun i => if h : i ∈ Set.range e then v (Classical.choose h) else 0
  have heval (j : ρ) : u (e j)=v j := by
    have h : e j ∈ Set.range e := ⟨j,rfl⟩
    have h' : Classical.choose h=j := e.injective (Classical.choose_spec h)
    simp only [u,dif_pos h,h']
  refine ⟨u,?_⟩
  rw [← hv]
  funext i
  change ∑ j, A i j*u j = ∑ j, A i (e j)*v j
  calc
    _ = ∑ j ∈ univ.map e, A i j*u j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have hn : j ∉ Set.range e := by
        rintro ⟨k,rfl⟩
        exact hj (Finset.mem_map.mpr ⟨k,mem_univ _,rfl⟩)
      simp only [u,dif_neg hn,mul_zero]
    _ = _ := by simp only [Finset.sum_map,heval]

theorem leftVandermonde_surj (r : ℕ) : Function.Surjective (leftVandermonde r).mulVec := by
  let e : Fin r ↪ Fin (3*r) := ⟨Fin.castLE (by omega),Fin.castLE_injective _⟩
  have he : (leftVandermonde r).submatrix id e=squareVandermonde r := by
    ext i j
    rfl
  exact mulVec_surj_of_unit_col_submatrix _ e (he ▸ squareVandermonde_unit_det r)

theorem surjective_factor_kernel_dim {r : ℕ} (A : Matrix (Fin r) (Fin (3*r)) ℝ)
    (hA : Function.Surjective A.mulVec) :
    Module.finrank ℝ (LinearMap.ker A.mulVecLin)=2*r := by
  have hr := A.mulVecLin.finrank_range_add_finrank_ker
  have he : LinearMap.range A.mulVecLin=⊤ := LinearMap.range_eq_top.mpr hA
  rw [he,finrank_top] at hr
  simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hr
  omega

theorem leftVandermonde_kernel_dim (r : ℕ) :
    Module.finrank ℝ (LinearMap.ker (leftVandermonde r).mulVecLin)=2*r :=
  surjective_factor_kernel_dim _ (leftVandermonde_surj r)

noncomputable def growingArray (r : ℕ) (B C : Matrix (Fin r) (Fin r) ℝ) :
    Fin (3*r) → Fin r → Fin r → ℝ := factorArray (leftVandermonde r) B C

theorem factorArray_restriction_zero {r : ℕ} (A : Matrix (Fin r) (Fin (3*r)) ℝ)
    (hA : Function.Surjective A.mulVec) (B C : Matrix (Fin r) (Fin r) ℝ)
    (hB : IsUnit B.det) (hC : IsUnit C.det) :
    ∃ T : Fin r → Fin (3*r) → ℝ, LinearIndependent ℝ T ∧ compress (factorArray A B C) T=0 := by
  have h : r ≤ Module.finrank ℝ (LinearMap.ker A.mulVecLin) := by
    rw [surjective_factor_kernel_dim A hA]
    omega
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank h
  let T : Fin r → Fin (3*r) → ℝ := fun i => (v i).val
  have hT : LinearIndependent ℝ T :=
    hv.map_injOn (LinearMap.ker A.mulVecLin).subtype (Submodule.injective_subtype _).injOn
  exact ⟨T,hT,factorArray_compression_zero A _ _ hB hC T (fun i => (v i).property)⟩

theorem growingArray_restriction_zero (r : ℕ) (B C : Matrix (Fin r) (Fin r) ℝ)
    (hB : IsUnit B.det) (hC : IsUnit C.det) :
    ∃ T : Fin r → Fin (3*r) → ℝ, LinearIndependent ℝ T ∧ compress (growingArray r B C) T=0 :=
  factorArray_restriction_zero _ (leftVandermonde_surj r) B C hB hC

/-- The comparison holds on the whole positive full-row-rank parameter
class, with any positive invertible B and C. -/
theorem positive_factorArray_exact_comparison {r : ℕ} (hr : 2 ≤ r)
    (A : Matrix (Fin r) (Fin (3*r)) ℝ) (B C : Matrix (Fin r) (Fin r) ℝ)
    (hA : ∀ i j, 0 < A i j) (hAr : Function.Surjective A.mulVec)
    (hB : ∀ i j, 0 < B i j) (hC : ∀ i j, 0 < C i j)
    (hBd : IsUnit B.det) (hCd : IsUnit C.det) :
    (∀ i j k, 0 < factorArray A B C i j k) ∧ (∀ i, IsUnit (factorSlice A B C i).det) ∧
    lengthScore (arrayOutput (factorArray A B C)) = r ∧
    restrictionLength (μ := Fin r) (factorArray A B C) = 0 ∧
    restrictionLength (μ := Fin r) (factorArray A B C)+(3*r-r) = 2*r := by
  letI : Nonempty (Fin r) := ⟨⟨0,by omega⟩⟩
  letI : Nonempty (Fin (3*r)) := ⟨⟨0,by omega⟩⟩
  obtain ⟨T,hT,hz⟩ := factorArray_restriction_zero A hAr B C hBd hCd
  have hmin := restrictionLength_eq_zero_of_compress_zero hT hz
  refine ⟨factorArray_pos hA hB hC,fun i => factorSlice_unit_det A B C hA hBd hCd i,?_,hmin,?_⟩
  · simpa using factorArray_length A B C hA hB hBd hCd
  · rw [hmin]
    omega

theorem growingArray_exact_comparison (r : ℕ) (hr : 2 ≤ r) (B C : Matrix (Fin r) (Fin r) ℝ)
    (hB : ∀ i j, 0 < B i j) (hC : ∀ i j, 0 < C i j)
    (hBd : IsUnit B.det) (hCd : IsUnit C.det) :
    (∀ i j k, 0 < growingArray r B C i j k) ∧
    (∀ i, IsUnit (factorSlice (leftVandermonde r) B C i).det) ∧
    lengthScore (arrayOutput (growingArray r B C)) = r ∧
    restrictionLength (μ := Fin r) (growingArray r B C) = 0 ∧
    restrictionLength (μ := Fin r) (growingArray r B C)+(3*r-r) = 2*r :=
  positive_factorArray_exact_comparison hr _ B C (leftVandermonde_pos r)
    (leftVandermonde_surj r) hB hC hBd hCd

theorem growingVandermonde_exact_comparison (r : ℕ) (hr : 2 ≤ r) :
    lengthScore (arrayOutput (growingArray r (squareVandermonde r) (squareVandermonde r)))=r ∧
    restrictionLength (μ := Fin r) (growingArray r (squareVandermonde r) (squareVandermonde r))+
      (3*r-r)=2*r := by
  obtain ⟨_,_,hl,_,hc⟩ := growingArray_exact_comparison r hr (squareVandermonde r)
    (squareVandermonde r) (squareVandermonde_pos r) (squareVandermonde_pos r)
    (squareVandermonde_unit_det r) (squareVandermonde_unit_det r)
  exact ⟨hl,hc⟩

end Vandermonde

#print axioms factorArray_common_kernel
#print axioms leftVandermonde_kernel_dim
#print axioms positive_factorArray_exact_comparison
#print axioms growingArray_exact_comparison
#print axioms growingVandermonde_exact_comparison

end KruskalLength
