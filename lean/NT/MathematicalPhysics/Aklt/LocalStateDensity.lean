import NT.MathematicalPhysics.Aklt.LocalMatrixAlgebra

open Complex Finset Matrix
open scoped BigOperators Matrix Kronecker ComplexOrder ComplexConjugate InnerProductSpace

namespace AKLT.LocalAlgebra

section TraceRepresentation

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A positive normalized complex linear functional on one finite
matrix algebra. Positivity is tested on all squares. -/
structure MatrixState (I : Type*) [Fintype I] [DecidableEq I] where
  eval : Matrix I I ℂ →ₗ[ℂ] ℂ
  eval_one : eval 1=1
  positive : ∀ A, 0 ≤ eval (Aᴴ * A)

noncomputable def MatrixState.density (ω : MatrixState I) : Matrix I I ℂ :=
  fun i j => ω.eval (Matrix.single j i 1)

theorem MatrixState.trace_density (ω : MatrixState I) (A : Matrix I I ℂ) :
    ω.eval A=(A*ω.density).trace := by
  calc
    _ = ω.eval (∑ i : I, ∑ j : I, A i j • Matrix.single i j (1:ℂ)) := by
      apply congrArg ω.eval
      simp only [smul_single,smul_eq_mul,mul_one,←matrix_eq_sum_single]
    _ = _ := by
      simp only [Matrix.trace,Matrix.diag,mul_apply,MatrixState.density,map_sum,map_smul,smul_eq_mul]

theorem MatrixState.density_trace_one (ω : MatrixState I) : ω.density.trace=1 := by
  rw [←one_mul ω.density,←ω.trace_density,ω.eval_one]

theorem MatrixState.density_unique (ω : MatrixState I) (D : Matrix I I ℂ)
    (hD : ∀ A, ω.eval A=(A*D).trace) : D=ω.density :=
  ext_iff_trace_mul_left.mpr (fun A => (hD A).symm.trans (ω.trace_density A))

private noncomputable def rankOne (x : I → ℂ) : Matrix I I ℂ := fun i j => x i * star (x j)

private theorem rankOne_is_square (x : I → ℂ) (i₀ : I) :
    ∃ A : Matrix I I ℂ, Aᴴ*A=rankOne x := by
  let A : Matrix I I ℂ := fun i j => if i=i₀ then star (x j) else 0
  refine ⟨A,?_⟩
  ext i j
  rw [mul_apply,sum_eq_single i₀]
  · simp [A,rankOne,conjTranspose_apply]
  · intro k _ hk
    simp [A,hk,conjTranspose_apply]
  · simp

omit [DecidableEq I] in
private theorem trace_rankOne_mul (x : I → ℂ) (D : Matrix I I ℂ) :
    (rankOne x*D).trace = star x ⬝ᵥ (D *ᵥ x) := by
  rw [trace_mul_comm]
  simp only [Matrix.trace,Matrix.diag,mul_apply,rankOne,dotProduct,mulVec,Pi.star_apply,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

/-- Positivity of the local state supplies positivity of the density;
Hermiticity follows from the reality of every quadratic form. -/
theorem MatrixState.density_positive [Nonempty I] (ω : MatrixState I) :
    ω.density.PosSemidef := by
  have hQ (x : I → ℂ) : 0 ≤ star x ⬝ᵥ (ω.density *ᵥ x) := by
    obtain ⟨A,hA⟩ := rankOne_is_square x (Classical.choice ‹Nonempty I›)
    rw [←trace_rankOne_mul,←ω.trace_density,←hA]
    exact ω.positive A
  apply PosSemidef.of_dotProduct_mulVec_nonneg _ hQ
  apply isHermitian_iff_isSymmetric.mpr
  apply (LinearMap.isSymmetric_iff_inner_map_self_real _).mpr
  intro v
  have hval : ⟪v,ω.density.toEuclideanLin v⟫_ℂ =
      star v.ofLp ⬝ᵥ (ω.density *ᵥ v.ofLp) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,Matrix.ofLp_toLpLin,Matrix.toLin'_apply,dotProduct_comm]
  have hr : conj ⟪v,ω.density.toEuclideanLin v⟫_ℂ =
      ⟪v,ω.density.toEuclideanLin v⟫_ℂ := by
    rw [hval]
    exact conj_eq_iff_im.mpr (Complex.nonneg_iff.mp (hQ v.ofLp)).2.symm
  exact (inner_conj_symm v _).trans (hr.symm.trans (inner_conj_symm _ v))

/-- Conversely a positive trace-one matrix defines a positive
normalized state of the full local matrix algebra. -/
noncomputable def MatrixState.ofDensity (D : Matrix I I ℂ) (hD : D.PosSemidef) (ht : D.trace=1) :
    MatrixState I where
  eval :=
    { toFun := fun A => (A*D).trace
      map_add' := by simp [add_mul]
      map_smul' := by simp }
  eval_one := by simp [ht]
  positive A := by
    change 0 ≤ ((Aᴴ*A)*D).trace
    rw [Matrix.mul_assoc,trace_mul_comm]
    exact (hD.mul_mul_conjTranspose_same A).trace_nonneg

end TraceRepresentation

section LocalRestrictions

variable {X K : Type*} [DecidableEq X] [DecidableEq K] [Fintype K]

/-- The actual partial trace over the sites of T outside S, in the
same split basis used by the local observable inclusion. -/
noncomputable def partialTrace {S T : Finset X} (D : LocalMatrix K T) : LocalMatrix K S :=
  fun i j => ∑ b : Outside S T → K, D (paste i b) (paste j b)

theorem trace_lift_partialTrace {S T : Finset X} (h : S⊆T)
    (A : LocalMatrix K S) (D : LocalMatrix K T) :
    (lift h A*D).trace=(A*partialTrace D).trace := by
  classical
  let e : Config K T ≃ Config K S × (Outside S T → K) := configSplit h
  let L (x y : Config K T) := lift h A x y * D y x
  have he (u v : Config K S × (Outside S T → K)) :
      L (e.symm u) (e.symm v) =
        if u.2=v.2 then A u.1 v.1 * D (paste v.1 v.2) (paste u.1 u.2) else 0 := by
    change ((A ⊗ₖ (1 : Matrix (Outside S T → K) (Outside S T → K) ℂ))
      (e (e.symm u)) (e (e.symm v))) * D (paste v.1 v.2) (paste u.1 u.2) = _
    rw [e.apply_symm_apply,e.apply_symm_apply]
    rcases u with ⟨i,u⟩
    rcases v with ⟨j,v⟩
    simp only [kronecker_apply,Matrix.one_apply]
    split <;> simp_all
  change (∑ x : Config K T, ∑ y : Config K T, L x y) =
    ∑ i : Config K S, ∑ j : Config K S, A i j * ∑ b : Outside S T → K, D (paste j b) (paste i b)
  calc
    _ = ∑ u, ∑ v, L (e.symm u) (e.symm v) := by
      rw [← Equiv.sum_comp e.symm]
      exact sum_congr rfl (fun u _ => (Equiv.sum_comp e.symm (L (e.symm u))).symm)
    _ = ∑ i : Config K S, ∑ b : Outside S T → K, ∑ j : Config K S,
          A i j * D (paste j b) (paste i b) := by
      simp_rw [he,Fintype.sum_prod_type,Finset.sum_ite_eq,mem_univ,if_true]
    _ = _ := by
      simp_rw [mul_sum]
      exact sum_congr rfl (fun i _ => sum_comm)

/-- A state of the algebraic local spin system, presented by its
restrictions to every finite site set. Compatibility is stated for
the actual tensor-identity inclusions of observables, before any
density matrix is chosen. -/
structure AlgebraicState (X K : Type*) [DecidableEq X] [DecidableEq K] [Fintype K] where
  localState : (S : Finset X) → MatrixState (Config K S)
  compatible : ∀ {S T : Finset X} (h : S⊆T) (A : LocalMatrix K S),
    (localState T).eval (lift h A)=(localState S).eval A

noncomputable def AlgebraicState.localDensity (ω : AlgebraicState X K) (S : Finset X) :
    LocalMatrix K S := (ω.localState S).density

theorem AlgebraicState.localDensity_positive [Nonempty K] (ω : AlgebraicState X K)
    (S : Finset X) : (ω.localDensity S).PosSemidef := by
  letI : Nonempty (Config K S) := ⟨fun _ => Classical.choice ‹Nonempty K›⟩
  exact (ω.localState S).density_positive

theorem AlgebraicState.localDensity_trace_one (ω : AlgebraicState X K)
    (S : Finset X) : (ω.localDensity S).trace=1 := (ω.localState S).density_trace_one

theorem AlgebraicState.localDensity_compatible (ω : AlgebraicState X K)
    {S T : Finset X} (h : S⊆T) :
    partialTrace (S:=S) (ω.localDensity T)=ω.localDensity S := by
  apply (ω.localState S).density_unique
  intro A
  rw [←trace_lift_partialTrace h]
  exact (ω.compatible h A).symm.trans ((ω.localState T).trace_density (lift h A))

theorem AlgebraicState.eval_agrees_on_common_region (ω : AlgebraicState X K)
    {S T U : Finset X} (h : S⊆U) (g : T⊆U) (A : LocalMatrix K S) (B : LocalMatrix K T)
    (he : lift h A=lift g B) : (ω.localState S).eval A = (ω.localState T).eval B := by
  rw [←ω.compatible h A,←ω.compatible g B,he]

end LocalRestrictions

#print axioms MatrixState.trace_density
#print axioms MatrixState.density_positive
#print axioms trace_lift_partialTrace
#print axioms AlgebraicState.localDensity_compatible

end AKLT.LocalAlgebra
