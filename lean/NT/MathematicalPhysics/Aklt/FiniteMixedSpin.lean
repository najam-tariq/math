import NT.MathematicalPhysics.Aklt.FiniteSpinBounds
import Mathlib.Analysis.Matrix.PosDef

open Complex Finset Matrix
open scoped BigOperators Matrix ComplexConjugate ComplexOrder

namespace AKLT.FiniteTensor

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A spectral mode of a positive finite density matrix in raw
computational coordinates. -/
noncomputable def densityMode {D : Matrix I I ℂ} (hD : D.PosSemidef) (k : I) : I → ℂ :=
  hD.isHermitian.eigenvectorBasis k

noncomputable def densityWeight {D : Matrix I I ℂ} (hD : D.PosSemidef) (k : I) : ℝ :=
  hD.isHermitian.eigenvalues k

theorem densityWeight_nonneg {D : Matrix I I ℂ} (hD : D.PosSemidef) (k : I) :
    0 ≤ densityWeight hD k := hD.eigenvalues_nonneg k

theorem densityWeight_sum {D : Matrix I I ℂ} (hD : D.PosSemidef) (htr : D.trace=1) :
    ∑ k : I, densityWeight hD k = 1 := by
  have he := congrArg Complex.re (hD.isHermitian.trace_eq_sum_eigenvalues.symm.trans htr)
  simpa [densityWeight,Complex.re_sum] using he

theorem densityMode_norm {D : Matrix I I ℂ} (hD : D.PosSemidef) (k : I) :
    ∑ a : I, Complex.normSq (densityMode hD k a)=1 := by
  have h := (EuclideanSpace.norm_sq_eq (hD.isHermitian.eigenvectorBasis k)).symm
  rw [hD.isHermitian.eigenvectorBasis.orthonormal.norm_eq_one k,one_pow] at h
  simpa only [densityMode,Complex.normSq_eq_norm_sq] using h

theorem densityMode_ne_zero {D : Matrix I I ℂ} (hD : D.PosSemidef) (k : I) :
    densityMode hD k≠0 := by
  intro he
  simpa [he] using densityMode_norm hD k

theorem density_eigen_entry {D : Matrix I I ℂ} (hD : D.PosSemidef) (i j : I) :
    D i j = ∑ k : I, (densityWeight hD k:ℂ) * densityMode hD k i * conj (densityMode hD k j) := by
  have hh := congrArg (fun M : Matrix I I ℂ => M i j) hD.isHermitian.spectral_theorem
  change D i j = _ at hh
  rw [Unitary.conjStarAlgAut_apply] at hh
  dsimp only at hh
  rw [mul_apply] at hh
  rw [hh]
  apply sum_congr rfl
  intro k _
  simp only [mul_diagonal,star_eq_conjTranspose,conjTranspose_apply,
    IsHermitian.eigenvectorUnitary_apply,densityWeight,densityMode,Function.comp_apply,Complex.star_def]
  change densityMode hD k i * (densityWeight hD k:ℂ) * conj (densityMode hD k j) =
    (densityWeight hD k:ℂ) * densityMode hD k i * conj (densityMode hD k j)
  exact congrArg (fun t : ℂ => t * conj (densityMode hD k j)) (mul_comm _ _)

theorem densityMode_eigenvector {D : Matrix I I ℂ} (hD : D.PosSemidef) (k : I) :
    D *ᵥ densityMode hD k = densityWeight hD k • densityMode hD k :=
  hD.isHermitian.mulVec_eigenvectorBasis k

theorem densityMode_in_kernel {D H : Matrix I I ℂ} (hD : D.PosSemidef) (hker : H*D=0)
    (k : I) (hk : densityWeight hD k≠0) :
    H *ᵥ densityMode hD k = 0 := by
  have h : H *ᵥ (D *ᵥ densityMode hD k)=0 := by
    rw [mulVec_mulVec,hker,zero_mulVec]
  rw [densityMode_eigenvector hD k] at h
  have he : H *ᵥ (densityWeight hD k • densityMode hD k) =
      densityWeight hD k • (H *ᵥ densityMode hD k) := Matrix.mulVec_smul H _ _
  rw [he] at h
  exact (smul_eq_zero.mp h).resolve_left hk

variable {V : Type*} [Fintype V] [LinearOrder V]

omit [Fintype I] [DecidableEq I] in
theorem densityMode_localSymmetry {z : ℕ} (D : Matrix (RawWord V z) (RawWord V z) ℂ)
    (hD : D.PosSemidef) (hSym : ∀ j, LocalSymmetry (fun i => D i j))
    (k : RawWord V z) (hk : densityWeight hD k≠0) :
    LocalSymmetry (densityMode hD k) := by
  intro w v i j
  let w' := Function.update w v (SpinCasimir.exchange i j (w v))
  have he : (D *ᵥ densityMode hD k) w' = (D *ᵥ densityMode hD k) w := by
    unfold Matrix.mulVec dotProduct
    exact sum_congr rfl (fun t _ => congrArg (fun u => u*densityMode hD k t) (hSym t w v i j))
  rw [densityMode_eigenvector hD k] at he
  change densityWeight hD k • densityMode hD k w' = densityWeight hD k • densityMode hD k w at he
  exact (smul_right_injective ℂ hk) he

/-- Compress a locally symmetric raw density to its normalized
occupation matrix entries and take the real trace pairing with the
specified Cartesian matrix product. -/
noncomputable def mixedCartesianExpectation {z : ℕ}
    (D : Matrix (RawWord V z) (RawWord V z) ℂ) (op : V → Option (Fin 3)) : ℝ :=
  (∑ i : Occupancy V z, ∑ j : Occupancy V z, (occupationScale i:ℂ)*(occupationScale j:ℂ)*
    D (representative j) (representative i)*∏ v, cartesianInsertion z (op v) (i v) (j v)).re

theorem mixedCartesianExpectation_spectral {z : ℕ}
    (D : Matrix (RawWord V z) (RawWord V z) ℂ) (hD : D.PosSemidef)
    (op : V → Option (Fin 3)) :
    mixedCartesianExpectation D op = ∑ k : RawWord V z,
      densityWeight hD k * cartesianExpectation (occupationCoeff (densityMode hD k)) op := by
  let T (i j : Occupancy V z) := ∏ v, cartesianInsertion z (op v) (i v) (j v)
  let E (k : RawWord V z) (i j : Occupancy V z) :=
    (densityWeight hD k:ℂ)* (conj (occupationCoeff (densityMode hD k) i) *
      occupationCoeff (densityMode hD k) j * T i j)
  have he (i j : Occupancy V z) :
      (occupationScale i:ℂ)*(occupationScale j:ℂ)*D (representative j) (representative i)*T i j =
        ∑ k, E k i j := by
    rw [density_eigen_entry hD (representative j) (representative i),mul_sum,sum_mul]
    apply sum_congr rfl
    intro k _
    simp [E,occupationCoeff]
    ring
  change (∑ i : Occupancy V z, ∑ j : Occupancy V z,
    (occupationScale i:ℂ)*(occupationScale j:ℂ)*D (representative j) (representative i)*T i j).re = _
  simp_rw [he]
  calc
    _ = (∑ i : Occupancy V z, ∑ k : RawWord V z, ∑ j : Occupancy V z, E k i j).re := by
      apply congrArg Complex.re
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ = (∑ k : RawWord V z, ∑ i : Occupancy V z, ∑ j : Occupancy V z, E k i j).re :=
      congrArg Complex.re sum_comm
    _ = _ := by
      simp only [E,←mul_sum,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,sub_zero,cartesianExpectation,T]
/-- The actual finite energy trace expands as a nonnegative weighted
sum of the pure mode energies when the Hamiltonian is positive. -/
theorem trace_mul_density_spectral (H D : Matrix I I ℂ) (hD : D.PosSemidef) :
    (H*D).trace.re = ∑ k : I, densityWeight hD k *
      (star (densityMode hD k) ⬝ᵥ (H *ᵥ densityMode hD k)).re := by
  let E (k i j : I) := (densityWeight hD k:ℂ)*
    (conj (densityMode hD k i) * (H i j*densityMode hD k j))
  have he (i j : I) : H i j*D j i = ∑ k, E k i j := by
    rw [density_eigen_entry hD j i,mul_sum]
    exact sum_congr rfl (fun k _ => by unfold E; ring)
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,he]
  calc
    _ = (∑ i : I, ∑ k : I, ∑ j : I, E k i j).re := by
      apply congrArg Complex.re
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ = (∑ k : I, ∑ i : I, ∑ j : I, E k i j).re := congrArg Complex.re sum_comm
    _ = _ := by
      simp only [E,←mul_sum,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,sub_zero,Pi.star_apply,Complex.star_def,Matrix.mulVec,dotProduct]

omit [Fintype I] [DecidableEq I] in
theorem finiteDensity_zero_energy_mode {z : ℕ}
    (edges : Finset (ManySite.Bond V)) (D : Matrix (RawWord V z) (RawWord V z) ℂ)
    (hD : D.PosSemidef) (henergy : ((finiteHamiltonian edges z)*D).trace.re=0)
    (k : RawWord V z) (hk : densityWeight hD k≠0) :
    (finiteHamiltonian edges z) *ᵥ densityMode hD k=0 := by
  rw [trace_mul_density_spectral _ _ hD] at henergy
  have h := (sum_eq_zero_iff_of_nonneg (fun i _ =>
    mul_nonneg (densityWeight_nonneg hD i) (finiteHamiltonian_nonnegative edges (densityMode hD i)))).mp
    henergy k (mem_univ _)
  have hz := (mul_eq_zero.mp h).resolve_left hk
  rw [finiteHamiltonian_energy] at hz
  apply (finiteHamiltonian_kernel_iff edges (densityMode hD k)).mpr
  intro e he
  have he' := (sum_eq_zero_iff_of_nonneg (fun _ _ =>
    sum_nonneg (fun _ _ => normSq_nonneg _))).mp hz e he
  funext t
  exact normSq_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => normSq_nonneg _)).mp he' t (mem_univ _))

omit [DecidableEq I] in
theorem abs_weighted_sum_le_of_nonneg (w f : I → ℝ) (B : ℝ)
    (hw : ∀ i, 0≤w i) (hs : ∑ i, w i=1) (hf : ∀ i, w i≠0 → |f i|≤B) :
    |∑ i, w i*f i|≤B := by
  calc
    _ ≤ ∑ i, |w i*f i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, w i*B := by
      apply sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (hw i)]
      by_cases he : w i=0
      · simp [he]
      · exact mul_le_mul_of_nonneg_left (hf i he) (hw i)
    _ = _ := by rw [←sum_mul,hs,one_mul]

#print axioms density_eigen_entry
#print axioms densityMode_localSymmetry
#print axioms mixedCartesianExpectation_spectral
#print axioms trace_mul_density_spectral
#print axioms finiteDensity_zero_energy_mode

end AKLT.FiniteTensor
