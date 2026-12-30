import NT.QuantumInformation.BellInjection.HaarTraceDistance
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

open Finset Matrix
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
namespace FastScramblers
noncomputable section

variable {A : Type*} [Fintype A]

def probabilityEntropy (p : A → ℝ) : ℝ := ∑ i,Real.negMulLog (p i)

lemma probability_mass_le_one {p : A → ℝ} (hp : ∀ i,0≤p i) (h₁ : (∑ i,p i)=1) (i : A) :
    p i ≤ 1 := by
  rw [← h₁]
  exact Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)

lemma probability_inv_card_le_sum_sq [Nonempty A] {p : A → ℝ}
    (h₁ : (∑ i,p i)=1) : 1/(Fintype.card A:ℝ) ≤ ∑ i,p i^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : A => (1:ℝ)) p
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,h₁] at h
  exact (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr (by linarith)

lemma probability_purity_pos [Nonempty A] {p : A → ℝ} (h₁ : (∑ i,p i)=1) :
    0 < ∑ i,p i^2 :=
  (one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).trans_le (probability_inv_card_le_sum_sq h₁)

/-- The tangent inequality for log at the purity proves the Rényi-2 lower
bound. Zero eigenvalues contribute exactly zero. -/
theorem neg_log_purity_le_probabilityEntropy [Nonempty A] {p : A → ℝ}
    (hp : ∀ i,0≤p i) (h₁ : (∑ i,p i)=1) :
    -Real.log (∑ i,p i^2) ≤ probabilityEntropy p := by
  let P := ∑ i,p i^2
  have hP : 0<P := probability_purity_pos h₁
  have hpoint (i : A) :
      p i * Real.log (p i) ≤ p i*Real.log P + (p i^2/P-p i) := by
    by_cases hi : p i=0
    · simp [hi]
    have hip : 0<p i := (hp i).lt_of_ne (Ne.symm hi)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hip hP)
    rw [Real.log_div hi hP.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (hp i)
    linarith only [hmul,show p i*(p i/P-1)=p i^2/P-p i by ring]
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpoint i)
  rw [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_sub_distrib,
    ← Finset.sum_div,h₁,one_mul,show (∑ i,p i^2)=P from rfl,div_self hP.ne',sub_self,add_zero] at hs
  unfold probabilityEntropy
  rw [show (∑ i, Real.negMulLog (p i))=-(∑ i,p i*Real.log (p i)) by
    simp only [Real.negMulLog_eq_neg,Finset.sum_neg_distrib]]
  linarith

theorem probabilityEntropy_le_log_card [Nonempty A] {p : A → ℝ}
    (hp : ∀ i,0≤p i) (h₁ : (∑ i,p i)=1) :
    probabilityEntropy p ≤ Real.log (Fintype.card A:ℝ) := by
  let N : ℝ := Fintype.card A
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hpoint (i : A) : Real.negMulLog (p i) ≤ p i*Real.log N + (1/N-p i) := by
    by_cases hi : p i=0
    · simpa [hi] using (one_div_nonneg.mpr hN.le)
    have hip : 0<p i := (hp i).lt_of_ne (Ne.symm hi)
    have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr (mul_pos hN hip))
    rw [Real.log_div (by norm_num : (1:ℝ)≠0) (mul_ne_zero hN.ne' hi),Real.log_one,zero_sub,
      Real.log_mul hN.ne' hi] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (hp i)
    have he : p i*((1:ℝ)/(N*p i)-1)=1/N-p i := by
      field_simp [hN.ne',hi]
    rw [he] at hmul
    unfold Real.negMulLog
    linarith only [hmul]
  calc
    probabilityEntropy p ≤ ∑ i,(p i*Real.log N+(1/N-p i)) :=
      Finset.sum_le_sum (fun i _ => hpoint i)
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul,h₁,one_mul]
      change Real.log N+(N*(1/N)-1)=Real.log N
      rw [mul_one_div_cancel hN.ne',sub_self,add_zero]

variable [DecidableEq A]

/-- The von Neumann entropy (in nats) as the trace of the continuous
functional calculus for `x ↦ -x log x`, with the value at zero set to zero. -/
def vonNeumannEntropy (M : Matrix A A ℂ) : ℝ := (Matrix.trace (cfc Real.negMulLog M)).re

lemma trace_cfc_re_eq_sum {M : Matrix A A ℂ} (hM : M.IsHermitian) (f : ℝ → ℝ)
    (hf : Continuous f) :
    (Matrix.trace (cfc f M)).re = ∑ i,f (hM.eigenvalues i) := by
  rw [hM.cfc_eq f,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply,Matrix.trace_mul_comm,
    ← Matrix.mul_assoc,Unitary.coe_star_mul_self,Matrix.one_mul,Matrix.trace_diagonal]
  change (∑ i,Complex.ofReal (f (hM.eigenvalues i))).re = _
  rw [← Complex.ofReal_sum,Complex.ofReal_re]

theorem vonNeumannEntropy_eq_eigenvalues {M : Matrix A A ℂ} (hM : M.IsHermitian) :
    vonNeumannEntropy M=probabilityEntropy hM.eigenvalues :=
  trace_cfc_re_eq_sum hM _ Real.continuous_negMulLog

lemma sum_eigenvalues_eq_one {M : Matrix A A ℂ} (hM : M.IsHermitian) (ht : M.trace=1) :
    (∑ i,hM.eigenvalues i)=1 := by
  have h := hM.trace_eq_sum_eigenvalues
  rw [ht] at h
  change (1:ℂ) = ∑ i,Complex.ofReal (hM.eigenvalues i) at h
  rw [← Complex.ofReal_sum] at h
  exact_mod_cast h.symm

lemma squareTrace_re_eigenvalues {M : Matrix A A ℂ} (hM : M.IsHermitian) :
    (squareTrace M).re = ∑ i,hM.eigenvalues i^2 := by
  have h := trace_cfc_re_eq_sum hM (fun x => x^2) (continuous_id.pow 2)
  rw [cfc_pow_id M 2 (show IsSelfAdjoint M from hM),pow_two] at h
  exact h

variable [Nonempty A]

theorem vonNeumannEntropy_bounds {M : Matrix A A ℂ} (hM : M.PosSemidef) (ht : M.trace=1) :
    -Real.log (squareTrace M).re ≤ vonNeumannEntropy M ∧
      vonNeumannEntropy M ≤ Real.log (Fintype.card A:ℝ) := by
  rw [vonNeumannEntropy_eq_eigenvalues hM.isHermitian,squareTrace_re_eigenvalues hM.isHermitian]
  exact ⟨neg_log_purity_le_probabilityEntropy hM.eigenvalues_nonneg
      (sum_eigenvalues_eq_one hM.isHermitian ht),
    probabilityEntropy_le_log_card hM.eigenvalues_nonneg (sum_eigenvalues_eq_one hM.isHermitian ht)⟩

theorem density_purity_lower {M : Matrix A A ℂ} (hM : M.IsHermitian) (ht : M.trace=1) :
    1/(Fintype.card A:ℝ) ≤ (squareTrace M).re := by
  rw [squareTrace_re_eigenvalues hM]
  exact probability_inv_card_le_sum_sq (sum_eigenvalues_eq_one hM ht)

/-- For a density matrix the real spectrum is confined to the unit
interval; this gives one compact spectral set for the whole family. -/
lemma density_spectrum_subset {M : Matrix A A ℂ} (hM : M.PosSemidef) (ht : M.trace=1) :
    spectrum ℝ M ⊆ Set.Icc (0:ℝ) 1 := by
  rw [hM.isHermitian.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i,rfl⟩
  exact ⟨hM.eigenvalues_nonneg i,
    probability_mass_le_one hM.eigenvalues_nonneg (sum_eigenvalues_eq_one hM.isHermitian ht) i⟩

#print axioms vonNeumannEntropy_eq_eigenvalues
#print axioms vonNeumannEntropy_bounds
#print axioms density_purity_lower

end
end FastScramblers
