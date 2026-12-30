import NT.QuantumInformation.LocalRanks.PPTGeometry

open Matrix Finset MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator NNReal ENNReal
namespace SeparableVolume
noncomputable section
set_option linter.unusedSectionVars false

variable {I A D : Type*} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype D] [DecidableEq D] [Nonempty D]

lemma vNorm_eigVec {M : Matrix I I ℂ} (hM : M.IsHermitian) (j : I) :
    vNorm (eigVec hM j)=1 := by
  apply (sq_eq_sq₀ (show 0≤vNorm (eigVec hM j) from norm_nonneg _) zero_le_one).mp
  rw [vNorm_sq,one_pow]
  exact eigVec_normalized hM j

lemma vectorTest_eigVec {M : Matrix I I ℂ} (hM : M.IsHermitian) (j : I) :
    vectorTest M (eigVec hM j)=hM.eigenvalues j := by
  let x := eigVec hM j
  have hx : M *ᵥ x = (hM.eigenvalues j) • x := by
    dsimp only [x,eigVec]
    rw [Matrix.IsHermitian.eigenvectorUnitary_col_eq]
    exact hM.mulVec_eigenvectorBasis j
  have hd : star x ⬝ᵥ x=1 := by
    have h := pureOf_trace (eigVec_normalized hM j)
    simpa only [x,pureOf,Matrix.trace_vecMulVec,dotProduct_comm] using h
  change (star x ⬝ᵥ (M *ᵥ x)).re=_
  have hc : (hM.eigenvalues j) • x=(hM.eigenvalues j:ℂ) • x := by
    funext i
    change (hM.eigenvalues j) • (x i)=(hM.eigenvalues j:ℂ)*x i
    exact RCLike.real_smul_eq_coe_mul (K:=ℂ) _ _
  rw [hx,hc,dotProduct_smul,hd,smul_eq_mul,mul_one,Complex.ofReal_re]

/-- For a Hermitian matrix its operator norm is bounded once every
unit-vector Rayleigh test is bounded in absolute value. -/
theorem hermitian_opNorm_le_of_unit_tests (M : Matrix I I ℂ) (hM : M.IsHermitian) {B : ℝ}
    (hB : 0≤B) (h : ∀ v : I→ℂ,vNorm v=1 → |vectorTest M v|≤B) :
    ‖M‖≤B := by
  let U := hM.eigenvectorUnitary
  let Δ : Matrix I I ℂ := Matrix.diagonal (fun j => (hM.eigenvalues j:ℂ))
  have hΔ : ‖Δ‖≤B := by
    unfold Δ
    rw [Matrix.l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg hB]
    intro j
    have hj := h (eigVec hM j) (vNorm_eigVec hM j)
    rw [vectorTest_eigVec hM j] at hj
    simpa only [Complex.norm_real,Real.norm_eq_abs] using hj
  have hu : ‖(U:Matrix I I ℂ)‖≤1 := opNorm_of_gram _ (matU_gram U)
  have hu' : ‖(U:Matrix I I ℂ)ᴴ‖≤1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have he : M=(U:Matrix I I ℂ)*Δ*(U:Matrix I I ℂ)ᴴ := by
    simpa only [U,Δ,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,Function.comp_apply]
      using hM.spectral_theorem
  rw [he]
  calc
    _ ≤ (‖(U:Matrix I I ℂ)‖*‖Δ‖)*‖(U:Matrix I I ℂ)ᴴ‖ :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ (1*B)*1 := mul_le_mul (mul_le_mul hu hΔ (norm_nonneg _) zero_le_one)
      hu' (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- A quarter-net controls the norm of any Hermitian operator with a
factor of two, using the unit-vector Lipschitz estimate. -/
theorem hermitian_opNorm_quarter_net (M : Matrix I I ℂ) (hM : M.IsHermitian)
    (S : Finset (ComplexUnitSphere I))
    (hS : ∀ x,∃ y∈S,dist x y≤1/4) {b : ℝ} (hb : 0≤b)
    (h : ∀ y∈S,|vectorTest M (sphereCoordinates y)|≤b) : ‖M‖≤2*b := by
  have ht : ‖M‖ ≤ b+‖M‖/2 := by
    apply hermitian_opNorm_le_of_unit_tests M hM (by positivity)
    intro v hv
    have hv' : squaredSize v=1 := by
      unfold squaredSize
      rw [← vNorm_sq,hv,one_pow]
    obtain ⟨x,rfl⟩ := sphere_of_squaredSize v hv'
    obtain ⟨y,hy,hxy⟩ := hS x
    have htest := vectorTest_vector_diff M (sphereCoordinates x) (sphereCoordinates y)
    rw [vNorm_sphereCoordinates,vNorm_sphereCoordinates,vNorm_sub_sphereCoordinates] at htest
    calc
      _ ≤ |vectorTest M (sphereCoordinates x)-vectorTest M (sphereCoordinates y)|+
          |vectorTest M (sphereCoordinates y)| := by
        convert abs_add_le
          (vectorTest M (sphereCoordinates x)-vectorTest M (sphereCoordinates y))
          (vectorTest M (sphereCoordinates y)) using 2 <;> ring
      _ ≤ ‖M‖*(1+1)*(1/4)+b :=
        add_le_add (htest.trans (mul_le_mul_of_nonneg_left hxy (by positivity))) (h y hy)
      _ = _ := by ring
  linarith only [ht]

theorem continuous_partialTranspose :
    Continuous (partialTranspose (A:=A) (D:=D)) :=
  continuous_matrix fun i j => continuous_apply_apply (i.1,j.2) (j.1,i.2)

theorem continuous_pptProbe (M : DensityMatrix A D) (v : A×D→ℂ) :
    Continuous (pptProbe M v) :=
  (continuous_vectorTest v).comp (continuous_partialTranspose.comp (continuous_fullOrbit M))

lemma pptProbe_trace (M : DensityMatrix A D) (v : A×D→ℂ) (U : FullU A D) :
    pptProbe M v U=matrixProbe (partialTranspose (pureOf v)) (fullOrbit M U) := by
  unfold pptProbe vectorTest matrixProbe pureOf
  rw [Matrix.trace_mul_comm,← trace_partialTranspose_pair,Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,
    dotProduct_comm]

/-- The same Haar law already checked for the separability estimate
centers every partial-transpose quadratic test of the traceless orbit. -/
theorem pptProbe_mean_zero (w : A×D→ℝ) (hw : ∑ i,w i=0) (v : A×D→ℂ) :
    (∫ U,pptProbe (Matrix.diagonal (fun i => (w i:ℂ))) v U
        ∂unitaryHaar (A×D))=0 := by
  simp_rw [pptProbe_trace,fullOrbit]
  simpa only [Matrix.one_mul] using
    haar_centered_diagonal_mean (1 : DensityMatrix A D) (partialTranspose (pureOf v)) w hw

#print axioms hermitian_opNorm_quarter_net
#print axioms pptProbe_mean_zero

end
end SeparableVolume
