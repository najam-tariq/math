import NT.QuantumInformation.LocalRanks.PositiveProducts
import NT.QuantumInformation.LocalRanks.PauliCoefficients
import NT.QuantumInformation.LocalRanks.SpectrumHaarBound

open Finset Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator Kronecker ComplexOrder
namespace SeparableVolume
noncomputable section
set_option linter.unusedSectionVars false

variable {A D J : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype D] [DecidableEq D] [Nonempty D] [Fintype J]

/-- A Hermitian contraction makes both scalar identity shifts positive.
Use its actual unitary eigenbasis and the exact real eigenvalues. -/
lemma positive_identity_shift {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (M : Matrix X X ℂ) (hM : M.IsHermitian) {c : ℝ} (hc : ‖M‖≤c) :
    (((c:ℂ) • (1:Matrix X X ℂ))+M).PosSemidef := by
  let U := (hM.eigenvectorUnitary : Matrix X X ℂ)
  have hu : U*Uᴴ=1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hI : (c:ℂ) • (1:Matrix X X ℂ)=U*((c:ℂ) • (1:Matrix X X ℂ))*Uᴴ := by
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hu]
  have hD :
      (((c:ℂ) • (1:Matrix X X ℂ))+Matrix.diagonal (fun i => (hM.eigenvalues i:ℂ))).PosSemidef := by
    have hd : (c:ℂ) • (1:Matrix X X ℂ)=Matrix.diagonal (fun _ => (c:ℂ)) := by
      ext i j
      simp [Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_apply,Matrix.one_apply,mul_ite]
    rw [hd,Matrix.diagonal_add,Matrix.posSemidef_diagonal_iff]
    intro i
    have hnorm : |hM.eigenvalues i|≤‖M‖ := spectrum.norm_le_norm_of_mem (hM.eigenvalues_mem_spectrum_real i)
    change 0≤(c:ℂ)+(hM.eigenvalues i:ℂ)
    rw [← Complex.ofReal_add,Complex.zero_le_real]
    linarith only [(abs_le.mp (hnorm.trans hc)).1]
  have hs : M=U*Matrix.diagonal (fun i => (hM.eigenvalues i:ℂ))*Uᴴ := by
    simpa only [U,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,Function.comp_apply]
      using hM.spectral_theorem
  rw [hI,hs,← Matrix.add_mul,← Matrix.mul_add,← Matrix.star_eq_conjTranspose]
  exact (Matrix.IsUnit.posSemidef_star_right_conjugate_iff
    (Unitary.isUnit_coe (U:=hM.eigenvectorUnitary))).mpr hD

def signBool (s : Bool) : ℂ := if s then 1 else -1

def pauliProjection (S : Matrix A A ℂ) (b : Bool) : Matrix A A ℂ :=
  (2:ℂ)⁻¹ • (1+signBool b • S)

def pairedCoefficient (c : ℝ) (B : Matrix D D ℂ) (b : Bool) : Matrix D D ℂ :=
  (c:ℂ) • 1+signBool b • B

theorem pairedCoefficient_pos (B : Matrix D D ℂ) (hB : B.IsHermitian)
    {c : ℝ} (hc : ‖B‖≤c) (b : Bool) : (pairedCoefficient c B b).PosSemidef := by
  cases b
  · have hn : (-B).IsHermitian := hB.neg
    simpa only [pairedCoefficient,signBool,Bool.false_eq_true,if_false,neg_smul,one_smul] using
      (positive_identity_shift (-B) hn (by rwa [norm_neg]))
  · simpa only [pairedCoefficient,signBool,if_true,one_smul] using positive_identity_shift B hB hc

theorem pauliProjection_pos (S : Matrix A A ℂ) (hS : S.IsHermitian)
    (hg : Sᴴ*S=1) (b : Bool) : (pauliProjection S b).PosSemidef := by
  have h := pairedCoefficient_pos S hS (opNorm_of_gram S hg) b
  have h' := h.smul (a:=(2:ℂ)⁻¹) (by
    have he : (2:ℂ)⁻¹=Complex.ofReal ((2:ℝ)⁻¹) := by
      rw [Complex.ofReal_inv,Complex.ofReal_ofNat]
    rw [he,Complex.zero_le_real]
    positivity)
  simpa only [pairedCoefficient,Complex.ofReal_one,one_smul,pauliProjection] using h'

lemma pairedProduct_sum (S : Matrix A A ℂ) (B : Matrix D D ℂ) (c : ℝ) :
    (∑ b : Bool,pauliProjection S b ⊗ₖ pairedCoefficient c B b) =
      (1:Matrix A A ℂ) ⊗ₖ ((c:ℂ) • (1:Matrix D D ℂ)) + S ⊗ₖ B := by
  ext i j
  simp only [Fintype.sum_bool,Matrix.add_apply,Matrix.kroneckerMap_apply,pauliProjection,
    pairedCoefficient,Matrix.smul_apply,smul_eq_mul,signBool,if_true,Bool.false_eq_true,if_false]
  ring

/-- Constructive absolute separability of the source's operator-norm
ball, with the original s⁻² radius for a Pauli factor of size s. -/
theorem separable_pauli_ball (P : PauliFrame A J) (ρ : Matrix (A×D) (A×D) ℂ)
    (hρ : ρ.IsHermitian) (ht : ρ.trace=1)
    (hsmall : ‖(Fintype.card (A×D):ℂ) • ρ-1‖≤((Fintype.card A:ℝ)^2)⁻¹) :
    ρ∈separableDensities := by
  let s := (Fintype.card A:ℝ)
  let n := (Fintype.card (A×D):ℝ)
  let c := (s^2)⁻¹
  let M := (Fintype.card (A×D):ℂ) • ρ-1
  let B := fun j => pauliCoefficient (P.basis j) M
  let L (j : J×Bool) := pauliProjection (P.basis j.1) j.2
  let R (j : J×Bool) := (Fintype.card (A×D):ℂ)⁻¹ • pairedCoefficient c (B j.1) j.2
  have hs : 0<s := Nat.cast_pos.mpr Fintype.card_pos
  have hn : 0<n := Nat.cast_pos.mpr Fintype.card_pos
  have hn' : (Fintype.card (A×D):ℂ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hM : Mᴴ=M := by
    unfold M
    simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,star_natCast,hρ.eq,Matrix.conjTranspose_one]
  have hL (j : J×Bool) : (L j).PosSemidef :=
    pauliProjection_pos _ (P.hermitian j.1) (P.gram j.1) j.2
  have hR (j : J×Bool) : (R j).PosSemidef := by
    apply Matrix.PosSemidef.smul
    · exact pairedCoefficient_pos _ (pauliCoefficient_hermitian _ (P.hermitian j.1) _ hM)
        ((pauliCoefficient_norm_le _ (P.gram j.1) _).trans hsmall) j.2
    · rw [← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.zero_le_real]
      exact inv_nonneg.mpr hn.le
  have he : (∑ j,L j ⊗ₖ R j)=ρ := by
    unfold L R
    simp only [Matrix.kronecker_smul]
    rw [← Finset.smul_sum,Fintype.sum_prod_type]
    simp_rw [pairedProduct_sum]
    rw [Finset.sum_add_distrib]
    change (Fintype.card (A×D):ℂ)⁻¹ •
      ((∑ _j : J,(1:Matrix A A ℂ) ⊗ₖ ((c:ℂ) • (1:Matrix D D ℂ))) +
        ∑ j,P.basis j ⊗ₖ pauliCoefficient (P.basis j) M)=ρ
    rw [pauli_reconstruction,Matrix.kronecker_smul,Matrix.one_kronecker_one,Finset.sum_const]
    have hc : (Fintype.card J:ℂ)*(c:ℂ)=1 := by
      rw [P.count,Nat.cast_pow]
      unfold c s
      push_cast
      exact mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    rw [Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,hc,one_smul]
    unfold M
    rw [add_comm,sub_add_cancel,inv_smul_smul₀ hn']
  rw [← he]
  exact separable_of_psd_products L R hL hR (he.symm ▸ ht)

theorem spectralState_trace_of_sum_one (lam : A×D→ℝ) (h : ∑ i,lam i=1)
    (U : FullU A D) : (fullOrbit (Matrix.diagonal (fun i => (lam i:ℂ))) U).trace=1 := by
  unfold fullOrbit
  rw [Matrix.trace_mul_cycle,matU_gram U,Matrix.one_mul,Matrix.trace_diagonal,← Complex.ofReal_sum,h,Complex.ofReal_one]

/-- A near-uniform spectrum is separable for every eigenbasis, with
the exact source radius on the scaled spectrum. -/
theorem every_orientation_separable (P : PauliFrame A J) (lam : A×D→ℝ)
    (h : ∑ i,lam i=1)
    (hband : ∀ i,|(Fintype.card (A×D):ℝ)*lam i-1|≤((Fintype.card A:ℝ)^2)⁻¹)
    (U : FullU A D) : fullOrbit (Matrix.diagonal (fun i => (lam i:ℂ))) U ∈ separableDensities := by
  have hu := opNorm_of_gram _ (matU_gram U)
  have hu' : ‖(U:Matrix (A×D) (A×D) ℂ)ᴴ‖≤1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  let B : Matrix (A×D) (A×D) ℂ :=
    Matrix.diagonal (fun i => ((Fintype.card (A×D):ℝ)*lam i-1:ℝ))
  have hB : ‖B‖≤((Fintype.card A:ℝ)^2)⁻¹ := by
    unfold B
    rw [Matrix.l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hband i
  refine separable_pauli_ball P _ ?_ (spectralState_trace_of_sum_one lam h U) ?_
  · apply Matrix.isHermitian_mul_mul_conjTranspose
    have hdiag : (Matrix.diagonal fun i => (lam i:ℂ))ᴴ=Matrix.diagonal (fun i => (lam i:ℂ)) := by
      ext i j
      by_cases he : i=j
      · subst j; simp
      · simp [Matrix.conjTranspose_apply,Matrix.diagonal_apply_ne,he,Ne.symm he]
    exact hdiag
  · have hd :
        (Fintype.card (A×D):ℂ) • Matrix.diagonal (fun i => (lam i:ℂ))-1=B := by
      unfold B
      ext i j
      by_cases he : i=j
      · subst j
        simp [Matrix.smul_apply,smul_eq_mul,Complex.ofReal_mul]
      · simp [Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_apply_ne,Matrix.one_apply_ne,he]
    have he :
        (Fintype.card (A×D):ℂ) • fullOrbit (Matrix.diagonal (fun i => (lam i:ℂ))) U-1 =
          (U:Matrix (A×D) (A×D) ℂ)*B*(U:Matrix (A×D) (A×D) ℂ)ᴴ := by
      unfold fullOrbit
      rw [← hd,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,matU_cogram]
    rw [he]
    calc
      _ ≤ (‖(U:Matrix (A×D) (A×D) ℂ)‖*‖B‖)*‖(U:Matrix (A×D) (A×D) ℂ)ᴴ‖ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ (1*((Fintype.card A:ℝ)^2)⁻¹)*1 := by
        exact mul_le_mul (mul_le_mul hu hB (norm_nonneg _) zero_le_one) hu' (norm_nonneg _) (by positivity)
      _ = _ := by ring

#print axioms positive_identity_shift
#print axioms separable_pauli_ball
#print axioms every_orientation_separable
end
end SeparableVolume
