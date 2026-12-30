import NT.QuantumInformation.LocalRanks.SpecialUnitaryHaar
import NT.QuantumInformation.LocalRanks.SpecialUnitaryKilling
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Calculus.Deriv.Star

open Finset Matrix NormedSpace
open scoped BigOperators Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace SeparableVolume
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J]
local notation "M" => Matrix J J ℂ

private theorem one_mul_perm_entry (σ : Equiv.Perm J) (i : J) (hσ : σ ≠ 1) :
    ∃ j, j ≠ i ∧ (1 : M) (σ j) j = 0 := by
  by_contra! h
  apply hσ
  have hfix : ∀ j, j ≠ i → σ j = j := by
    intro j hj
    by_contra hj'
    exact h j hj (Matrix.one_apply_ne hj')
  ext j : 1
  change σ j = j
  by_cases hj : j = i
  · subst j
    by_contra hi
    exact hi (σ.injective (hfix (σ i) hi))
  · exact hfix j hj

/-- Jacobi's first variation at identity, proved from the actual determinant
by differentiating its permutation expansion over real time. -/
theorem determinant_hasDerivAt_one {A : ℝ → M} {X : M} (hA : A 0 = 1)
    (hX : ∀ i j, HasDerivAt (fun t => A t i j) (X i j) 0) :
    HasDerivAt (fun t => (A t).det) X.trace 0 := by
  simp_rw [Matrix.det_apply']
  let c (σ : Equiv.Perm J) : ℂ := ((Equiv.Perm.sign σ : ℤˣ) : ℤ)
  let D (σ : Equiv.Perm J) : ℂ := ∑ i : J, (∏ j ∈ univ.erase i, A 0 (σ j) j) * X (σ i) i
  have hD (σ : Equiv.Perm J) :
      HasDerivAt (fun t : ℝ => c σ * ∏ i : J, A t (σ i) i) (c σ * D σ) 0 := by
    apply HasDerivAt.const_mul
    exact HasDerivAt.fun_finset_prod (fun i _ => hX (σ i) i)
  have h := HasDerivAt.fun_sum (fun σ (_ : σ ∈ (univ : Finset (Equiv.Perm J))) => hD σ)
  have hsum : (∑ σ : Equiv.Perm J, c σ * D σ) = X.trace := by
    rw [sum_eq_single (1 : Equiv.Perm J)]
    · have hone (j : J) : (1 : M) ((1 : Equiv.Perm J) j) j = 1 := Matrix.one_apply_eq j
      simp [c, D, hA, Matrix.trace, Matrix.diag, hone]
    · intro σ _ hσ
      suffices D σ = 0 by rw [this, mul_zero]
      apply sum_eq_zero
      intro i _
      obtain ⟨j,hji,hj⟩ := one_mul_perm_entry σ i hσ
      have hz : (∏ j' ∈ (univ : Finset J).erase i, (1 : M) (σ j') j') = 0 :=
        prod_eq_zero (f := fun k => (1 : M) (σ k) k) (mem_erase.mpr ⟨hji, mem_univ j⟩) hj
      rw [hA, hz, zero_mul]
    · simp
  rw [hsum] at h
  exact h

/-- Velocity at the identity of a curve in the exact compact determinant-one
group. Entrywise differentiation is the finite-dimensional matrix derivative. -/
def IsSpecialUnitaryVelocity (X : M) : Prop :=
  ∃ U : ℝ → MatSU J, U 0 = 1 ∧
    ∀ i j, HasDerivAt (fun t => ((U t : MatU J) : M) i j) (X i j) 0

theorem specialUnitary_velocity_mem {X : M} (hX : IsSpecialUnitaryVelocity X) :
    X ∈ specialUnitaryAlgebra J := by
  obtain ⟨U, hU₀, hU⟩ := hX
  let A (t : ℝ) : M := (U t : MatU J)
  have hA₀ : A 0 = 1 := by
    change ((U 0 : MatU J) : M) = 1
    rw [hU₀]
    rfl
  have hdet : ∀ t, (A t).det = 1 := fun t => (U t).2
  have htr₀ : HasDerivAt (fun t => (A t).det) X.trace 0 := determinant_hasDerivAt_one hA₀ hU
  have htr₁ : HasDerivAt (fun t => (A t).det) 0 0 := by
    simp_rw [hdet]; exact hasDerivAt_const _ _
  refine mem_specialUnitaryAlgebra X |>.mpr ⟨?_, htr₀.unique htr₁⟩
  ext i j
  have hp (k : J) : HasDerivAt (fun t => star (A t k i) * A t k j)
      (star (X k i) * A 0 k j + star (A 0 k i) * X k j) 0 :=
    ((hU k i).star).mul (hU k j)
  have hprod : HasDerivAt (fun t => ((A t)ᴴ * A t) i j)
      ((Xᴴ * A 0 + (A 0)ᴴ * X) i j) 0 := by
    simpa only [Matrix.mul_apply, Matrix.add_apply, Matrix.conjTranspose_apply, ← sum_add_distrib]
      using HasDerivAt.fun_sum (fun k (_ : k ∈ (univ : Finset J)) => hp k)
  have hg : ∀ t, (A t)ᴴ * A t = 1 := fun t => matU_gram (U t : MatU J)
  have hzero : HasDerivAt (fun t => ((A t)ᴴ * A t) i j) 0 0 := by
    simp_rw [hg]; exact hasDerivAt_const _ _
  have he := hprod.unique hzero
  rw [hA₀, Matrix.conjTranspose_one, mul_one, one_mul, Matrix.add_apply] at he
  simpa only [Matrix.neg_apply] using eq_neg_of_add_eq_zero_left he

/-- Determinant of the matrix exponential on the skew-Hermitian real form.
The diagonalization is of the Hermitian matrix `-I • A`; taking the scalar
exponential of each eigenvalue gives the exact determinant, without a branch. -/
theorem det_exp_of_skew (A : M) (hskew : Aᴴ = -A) :
    (NormedSpace.exp A).det = Complex.exp A.trace := by
  let H : M := -Complex.I • A
  have hH : H.IsHermitian := by
    change (-Complex.I • A)ᴴ = -Complex.I • A
    simp [Matrix.conjTranspose_smul, hskew, smul_neg, neg_smul]
    exact neg_neg _
  let U := hH.eigenvectorUnitary
  let u := Unitary.toUnits U
  let D : M := Matrix.diagonal (fun j => Complex.I * (hH.eigenvalues j : ℂ))
  have hA : A = (u : M) * D * ((u⁻¹ : Mˣ) : M) := by
    calc
      A = Complex.I • H := by
        dsimp [H]
        rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
      _ = Complex.I • ((U : M) * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star (U : M)) :=
        congrArg (fun K : M => Complex.I • K) hH.spectral_theorem
      _ = _ := by
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
        change (U : M) * Matrix.diagonal (Complex.I • (RCLike.ofReal ∘ hH.eigenvalues)) * star (U : M) =
          (U : M) * D * star (U : M)
        congr 2
  rw [hA, Matrix.exp_units_conj]
  have hunit : (u : M) * (((u⁻¹ : Mˣ) : M) : M) = 1 := Units.mul_inv u
  have htrace (B : M) : ((u : M) * B * ((u⁻¹ : Mˣ) : M)).trace = B.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, show (((u⁻¹ : Mˣ) : M) : M) * (u : M) = 1 from
      Units.inv_mul u, one_mul]
  have hdet (B : M) : ((u : M) * B * ((u⁻¹ : Mˣ) : M)).det = B.det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hunit,
      Matrix.det_one, one_mul]
  rw [htrace, hdet]
  dsimp only [D]
  rw [Matrix.exp_diagonal, Matrix.det_diagonal, Matrix.trace_diagonal, Complex.exp_sum]
  simp only [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

def specialUnitaryExp (X : specialUnitaryAlgebra J) (t : ℝ) : MatSU J := by
  let A : M := (t • X : specialUnitaryAlgebra J)
  have hA := (mem_specialUnitaryAlgebra A).mp (t • X).2
  refine ⟨⟨NormedSpace.exp A, ?_⟩, ?_⟩
  · apply Matrix.mem_unitaryGroup_iff'.mpr
    change (NormedSpace.exp A)ᴴ * NormedSpace.exp A = 1
    rw [← Matrix.exp_conjTranspose, hA.1, ← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_left,
      neg_add_cancel, NormedSpace.exp_zero]
  · change (NormedSpace.exp A).det = 1
    rw [det_exp_of_skew A hA.1, hA.2, Complex.exp_zero]

/-- Every skew-Hermitian trace-zero direction is attained by a real-time
exponential curve in the very group used for Haar integration. -/
theorem specialUnitary_mem_velocity {X : M} (hX : X ∈ specialUnitaryAlgebra J) :
    IsSpecialUnitaryVelocity X := by
  let x : specialUnitaryAlgebra J := ⟨X,hX⟩
  refine ⟨specialUnitaryExp x, ?_, ?_⟩
  · apply Subtype.ext
    apply Subtype.ext
    change NormedSpace.exp ((0 : ℝ) • X) = 1
    exact (congrArg NormedSpace.exp (zero_smul ℝ X)).trans NormedSpace.exp_zero
  · intro i j
    let E : M →ₗ[ℝ] ℂ :=
      { toFun := fun A => A i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have h := hasDerivAt_exp_smul_const X (0 : ℝ)
    have h' : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
      simpa using h
    exact E.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h'

theorem specialUnitary_velocity_iff (X : M) :
    IsSpecialUnitaryVelocity X ↔ X ∈ specialUnitaryAlgebra J :=
  ⟨specialUnitary_velocity_mem, specialUnitary_mem_velocity⟩

/-- Left translation is an exact Hilbert–Schmidt isometry on ambient
matrices, and hence on the velocities of the determinant-one subgroup. -/
theorem hs_unitary_mul_left (U : MatU J) (A : M) : hs ((U : M) * A) = hs A := by
  apply (sq_eq_sq₀ (hs_nonneg _) (hs_nonneg _)).mp
  rw [← trace_adjoint_mul_re, ← trace_adjoint_mul_re, Matrix.conjTranspose_mul,
    Matrix.mul_assoc Aᴴ (U : M)ᴴ _, ← Matrix.mul_assoc (U : M)ᴴ (U : M) _,
    matU_gram U, one_mul]

theorem hs_unitary_mul_right (U : MatU J) (A : M) : hs (A * (U : M)) = hs A := by
  calc
    _ = hs ((A * (U : M))ᴴ) := (hs_adjoint _).symm
    _ = hs ((↑(U⁻¹) : M) * Aᴴ) := by rw [Matrix.conjTranspose_mul]; rfl
    _ = hs (Aᴴ) := hs_unitary_mul_left U⁻¹ _
    _ = hs A := hs_adjoint A


/-- Both translations preserve the exact chordal distance used in the
entropy statement; there is no dimension-dependent normalization. -/
theorem specialUnitary_chordal_biinvariant (U V W : MatSU J) :
    hs (((U * V : MatSU J) : MatU J) - ((U * W : MatSU J) : MatU J) : M) =
      hs (((V : MatU J) : M) - ((W : MatU J) : M)) ∧
    hs (((V * U : MatSU J) : MatU J) - ((W * U : MatSU J) : MatU J) : M) =
      hs (((V : MatU J) : M) - ((W : MatU J) : M)) := by
  constructor
  · change hs (((U : MatU J) : M) * ((V : MatU J) : M) -
        ((U : MatU J) : M) * ((W : MatU J) : M)) = _
    rw [← Matrix.mul_sub, hs_unitary_mul_left]
  · change hs (((V : MatU J) : M) * ((U : MatU J) : M) -
        ((W : MatU J) : M) * ((U : MatU J) : M)) = _
    rw [← Matrix.sub_mul, hs_unitary_mul_right]

omit [DecidableEq J] in
private theorem curve_mul_left_derivative (W : M) {A : ℝ → M} {X : M}
    (h : ∀ i j, HasDerivAt (fun t => A t i j) (X i j) 0) (i j : J) :
    HasDerivAt (fun t => (W * A t) i j) ((W * X) i j) 0 := by
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum (fun k (_ : k ∈ (univ : Finset J)) => (h k j).const_mul (W i k))

/-- The curve velocities at any point are the left-translated velocities
at identity. This statement uses the actual group multiplication. -/
theorem specialUnitary_velocity_at_iff (U : MatSU J) (Y : M) :
    (∃ C : ℝ → MatSU J, C 0 = U ∧
      ∀ i j, HasDerivAt (fun t => ((C t : MatU J) : M) i j) (Y i j) 0) ↔
    (((U : MatU J) : M)ᴴ * Y) ∈ specialUnitaryAlgebra J := by
  constructor
  · rintro ⟨C, hC, hY⟩
    apply specialUnitary_velocity_mem
    refine ⟨fun t => U⁻¹ * C t, by simp [hC], ?_⟩
    exact fun i j => curve_mul_left_derivative ((U : MatU J) : M)ᴴ hY i j
  · intro hY
    obtain ⟨C, hC, h⟩ := specialUnitary_mem_velocity hY
    refine ⟨fun t => U * C t, by simp [hC], ?_⟩
    intro i j
    have he := curve_mul_left_derivative (((U : MatU J) : M)) h i j
    rw [← Matrix.mul_assoc, matU_cogram (U : MatU J), one_mul] at he
    exact he

#print axioms determinant_hasDerivAt_one
#print axioms det_exp_of_skew
#print axioms specialUnitary_velocity_iff
#print axioms specialUnitary_chordal_biinvariant
#print axioms specialUnitary_velocity_at_iff

end
end SeparableVolume
