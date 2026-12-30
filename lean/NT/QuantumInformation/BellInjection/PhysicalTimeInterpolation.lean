import NT.QuantumInformation.BellInjection.HaarTraceLipschitz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Finset Matrix
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator
namespace FastScramblers
noncomputable section

variable (d : ℕ) [NeZero d]

def normalizedBellMatrix : Matrix (Hubs d) (Hubs d) ℂ :=
  (Real.sqrt (d:ℝ):ℂ)⁻¹ • bellMatrix d

lemma bellNormalization_mul :
    (Real.sqrt (d:ℝ):ℂ)⁻¹*(Real.sqrt (d:ℝ):ℂ)⁻¹=(d:ℂ)⁻¹ := by
  rw [← pow_two,inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]

lemma normalizedBellMatrix_column_gram :
    (normalizedBellMatrix d)ᴴ*normalizedBellMatrix d=1 := by
  unfold normalizedBellMatrix
  have hc : star ((Real.sqrt (d:ℝ):ℂ)⁻¹)=(Real.sqrt (d:ℝ):ℂ)⁻¹ := by simp
  rw [Matrix.conjTranspose_smul,hc,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    bellNormalization_mul,bellMatrix_column_gram,inv_smul_smul₀ (dimension_ne_zero d)]

lemma normalizedBellMatrix_opNorm_le : ‖normalizedBellMatrix d‖≤1 := by
  apply opNorm_le_of_size_mulVec _ zero_le_one
  intro a
  rw [euclideanSize_mulVec_of_gram _ (normalizedBellMatrix_column_gram d),one_mul]

lemma bellSpectral_normalized (w : BellLabel d→ℂ) :
    bellSpectral d w =
      normalizedBellMatrix d*Matrix.diagonal w*(normalizedBellMatrix d)ᴴ := by
  rw [bellSpectral_eq_diagonal]
  change bellMatrix d*Matrix.diagonal w*((d:ℂ)⁻¹ • (bellMatrix d)ᴴ)=_
  unfold normalizedBellMatrix
  have hc : star ((Real.sqrt (d:ℝ):ℂ)⁻¹)=(Real.sqrt (d:ℝ):ℂ)⁻¹ := by simp
  simp only [Matrix.conjTranspose_smul,hc,Matrix.mul_smul,Matrix.smul_mul,smul_smul,bellNormalization_mul]

lemma bellSpectral_opNorm_le {w : BellLabel d→ℂ} {b : ℝ} (hb : 0≤b)
    (hw : ∀ u,‖w u‖≤b) : ‖bellSpectral d w‖≤b := by
  rw [bellSpectral_normalized]
  have hd : ‖(Matrix.diagonal w : Matrix (Hubs d) (Hubs d) ℂ)‖≤b := by
    rw [Matrix.l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg hb]
    exact hw
  have ha := normalizedBellMatrix_opNorm_le d
  have hca : ‖(normalizedBellMatrix d)ᴴ‖≤1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact ha
  calc
    _ ≤ (‖normalizedBellMatrix d‖*‖(Matrix.diagonal w : Matrix (Hubs d) (Hubs d) ℂ)‖)*
        ‖(normalizedBellMatrix d)ᴴ‖ := (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (1*b)*1 := mul_le_mul (mul_le_mul ha hd (norm_nonneg _) zero_le_one)
        hca (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma imaginary_phase_dist (u v : ℝ) :
    ‖Complex.exp (Complex.I*(u:ℂ))-Complex.exp (Complex.I*(v:ℂ))‖ ≤ |u-v| := by
  have he :
      Complex.exp (Complex.I*(u:ℂ))-Complex.exp (Complex.I*(v:ℂ)) =
        Complex.exp (Complex.I*(v:ℂ))*(Complex.exp (Complex.I*((u-v:ℝ):ℂ))-1) := by
    rw [mul_sub,mul_one,← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [he,norm_mul,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,one_mul,sub_zero,Real.exp_zero,one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma energyPhase_time_bound (u : BellLabel d) (t s : ℝ) :
    ‖energyPhase d t u-energyPhase d s u‖≤|t-s| := by
  have he (v : ℝ) : energyPhase d v u = Complex.exp (Complex.I*((-v*bellEnergy d u:ℝ):ℂ)) := by
    unfold energyPhase evolutionScalar
    congr 1
    push_cast
    ring
  rw [he,he]
  refine (imaginary_phase_dist _ _).trans ?_
  rw [show -t*bellEnergy d u-(-s*bellEnergy d u)=-(t-s)*bellEnergy d u by ring,
    abs_mul,abs_neg]
  exact mul_le_of_le_one_right (abs_nonneg _) (bellEnergy_abs_lt_one d u).le

theorem bellEvolution_time_bound (t s : ℝ) :
    ‖bellEvolution d t-bellEvolution d s‖≤|t-s| := by
  have he : bellEvolution d t-bellEvolution d s =
      bellSpectral d (fun u => energyPhase d t u-energyPhase d s u) := by
    unfold bellEvolution bellSpectral
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => (sub_smul _ _ _).symm)
  rw [he]
  exact bellSpectral_opNorm_le d (abs_nonneg _) (fun u => energyPhase_time_bound d u t s)

lemma bathField_abs_le {J : Type*} [Fintype J] {m : ℕ} (σ : BathBasis J m) :
    |bathField σ|≤(Fintype.card J:ℝ) := by
  unfold bathField
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h (j : J) : |bathSign (σ j)|=1 := by unfold bathSign; split <;> norm_num
  simp [h,nsmul_eq_mul]

variable {J R : Type*} [Fintype J] [Fintype R] [DecidableEq R]

def physicalPropagatorTimeConstant (J : Type*) [Fintype J] (g : ℝ) : ℝ :=
  |g| * (Fintype.card J:ℝ)

theorem physical_time_opNorm_bound (m : ℕ) (g t s : ℝ) :
    ‖NormedSpace.exp (evolutionScalar t • physicalHamiltonian d (J := J) m g)-
      NormedSpace.exp (evolutionScalar s • physicalHamiltonian d (J := J) m g)‖ ≤
        physicalPropagatorTimeConstant J g*|t-s| := by
  rw [physical_evolution_blocks,physical_evolution_blocks,← Matrix.blockDiagonal_sub]
  apply opNorm_blockDiagonal_le _ (by unfold physicalPropagatorTimeConstant; positivity)
  intro σ
  change ‖bellEvolution d (g*t*bathField σ)-bellEvolution d (g*s*bathField σ)‖ ≤ _
  refine (bellEvolution_time_bound d _ _).trans ?_
  rw [show g*t*bathField σ-g*s*bathField σ=(g*(t-s))*bathField σ by ring,abs_mul,abs_mul]
  unfold physicalPropagatorTimeConstant
  calc
    _ ≤ (|g| * |t-s|)*(Fintype.card J:ℝ) :=
      mul_le_mul_of_nonneg_left (bathField_abs_le σ) (by positivity)
    _ = _ := by ring

theorem referencedPropagator_time_opNorm_bound (m : ℕ) (g t s : ℝ) :
    ‖referencedPropagator d (J := J) (R := R) m g t-
      referencedPropagator d (J := J) (R := R) m g s‖≤
        physicalPropagatorTimeConstant J g*|t-s| := by
  let U (v : ℝ) := NormedSpace.exp (evolutionScalar v • physicalHamiltonian d (J := J) m g)
  let W (v : ℝ) := Matrix.blockDiagonal (fun _ : R => U v)
  let e := Equiv.prodComm R (PhysicalBasis d J m)
  have he : referencedPropagator d (J := J) (R := R) m g t-
      referencedPropagator d (J := J) (R := R) m g s=(W t-W s).submatrix e e := rfl
  rw [he]
  refine (opNorm_reindex e _).trans ?_
  unfold W
  rw [← Matrix.blockDiagonal_sub]
  apply opNorm_blockDiagonal_le _ (by unfold physicalPropagatorTimeConstant; positivity)
  intro _
  exact physical_time_opNorm_bound d (J := J) m g t s

#print axioms bellEvolution_time_bound
#print axioms physical_time_opNorm_bound
#print axioms referencedPropagator_time_opNorm_bound

end
end FastScramblers
