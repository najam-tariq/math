import NT.QuantumInformation.BellInjection.EntropyCutLipschitz
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Analysis.Complex.Order

open Finset Matrix
open scoped Classical BigOperators ComplexOrder Matrix Matrix.Norms.L2Operator
namespace FastScramblers
noncomputable section

variable {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]

def constant_cut_lift : Matrix A A ℂ →⋆ₐ[ℝ] Matrix (A×B) (A×B) ℂ where
  toFun M := Matrix.blockDiagonal (fun _ : B => M)
  map_zero' := Matrix.blockDiagonal_zero
  map_one' := Matrix.blockDiagonal_one
  map_add' x y := Matrix.blockDiagonal_add (fun _ => x) (fun _ => y)
  map_mul' x y := Matrix.blockDiagonal_mul (fun _ => x) (fun _ => y)
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    change Matrix.blockDiagonal (r • (1 : B → Matrix A A ℂ)) =
      r • (1:Matrix (A×B) (A×B) ℂ)
    calc
      _ = r • Matrix.blockDiagonal (1 : B→Matrix A A ℂ) :=
        Matrix.blockDiagonal_smul r (1 : B→Matrix A A ℂ)
      _ = _ := by rw [Matrix.blockDiagonal_one]
  map_star' M := (Matrix.blockDiagonal_conjTranspose (fun _ : B => M)).symm

lemma constant_cut_lift_cfc {M : Matrix A A ℂ} (hM : M.IsHermitian) (f : ℝ→ℝ) :
    (constant_cut_lift (A := A) (B := B)) (cfc f M) =
      cfc f ((constant_cut_lift (A := A) (B := B)) M) := by
  let L := constant_cut_lift (A := A) (B := B)
  have hp : IsSelfAdjoint M := hM
  have hl : IsSelfAdjoint (L M) := by
    change star (L M)=L M
    rw [← map_star,show star M = M from hp]
  have hcont : Continuous L := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun x : Matrix A A ℂ => (Matrix.blockDiagonal (fun _ : B => x)) i j)
    by_cases h : i.2=j.2
    · simpa only [Matrix.blockDiagonal_apply,h,if_true] using
        ((continuous_apply j.1).comp (continuous_apply i.1) :
          Continuous (fun x : Matrix A A ℂ => x i.1 j.1))
    · simpa only [Matrix.blockDiagonal_apply,h,if_false] using
        (continuous_const : Continuous (fun _ : Matrix A A ℂ => (0:ℂ)))
  have hfs : (spectrum ℝ M).Finite := by
    rw [hM.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  exact L.map_cfc (R := ℝ) f M (hfs.continuousOn f) hcont hp hl

lemma traceOutRight_posSemidef {P : Matrix (A×B) (A×B) ℂ} (hP : P.PosSemidef) :
    (traceOutRight P).PosSemidef := by
  have he : traceOutRight P = ∑ b : B,P.submatrix (fun a => (a,b)) (fun a => (a,b)) := by
    ext i j
    simp only [traceOutRight,Matrix.sum_apply,Matrix.submatrix_apply]
  rw [he]
  exact Matrix.posSemidef_sum _ (fun b _ => hP.submatrix _)

lemma constant_cut_lift_posSemidef {M : Matrix A A ℂ} (hM : M.PosSemidef) :
    ((constant_cut_lift (A := A) (B := B)) M).PosSemidef := by
  let L := constant_cut_lift (A := A) (B := B)
  have hp : IsSelfAdjoint M := hM.isHermitian
  have hl : IsSelfAdjoint (L M) := by
    change star (L M)=L M
    rw [← map_star,show star M = M from hp]
  have hs := AlgHom.spectrum_apply_subset L.toAlgHom M
  apply hl.isHermitian.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  have hMem := hs (hl.isHermitian.eigenvalues_mem_spectrum_real i)
  rw [hM.isHermitian.spectrum_real_eq_range_eigenvalues] at hMem
  obtain ⟨k,hk⟩ := hMem
  rw [← hk]
  exact hM.eigenvalues_nonneg k

lemma traceOutRight_constant_cut_lift (M : Matrix A A ℂ) :
    traceOutRight ((constant_cut_lift (A := A) (B := B)) M)=(Fintype.card B:ℂ) • M := by
  ext i j
  unfold constant_cut_lift traceOutRight
  simp only [StarAlgHom.coe_mk,AlgHom.coe_mk,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,
    Matrix.blockDiagonal_apply_eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Matrix.smul_apply,
    smul_eq_mul]

lemma trace_re_constant_cut_lift (M : Matrix A A ℂ) :
    (Matrix.trace ((constant_cut_lift (A := A) (B := B)) M)).re=
      (Fintype.card B:ℝ)*M.trace.re := by
  rw [← traceOutRight_trace,traceOutRight_constant_cut_lift,Matrix.trace_smul,smul_eq_mul,
    ← Complex.ofReal_natCast,Complex.re_ofReal_mul]

def regularEntropy (ε : ℝ) {I : Type*} [Fintype I] [DecidableEq I] (P : Matrix I I ℂ) : ℝ :=
  (Matrix.trace (cfc (entropyReg ε) P)).re

lemma regularEntropy_approx {I : Type*} [Fintype I] [DecidableEq I] {ε : ℝ} (hε : 0<ε)
    {P : Matrix I I ℂ} (hP : P.PosSemidef) :
    0≤vonNeumannEntropy P-regularEntropy ε P ∧
      vonNeumannEntropy P-regularEntropy ε P ≤ (Fintype.card I:ℝ)*ε := by
  unfold regularEntropy
  rw [vonNeumannEntropy_eq_eigenvalues hP.isHermitian,trace_cfc_re_sum hP.isHermitian,
    probabilityEntropy,← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_nonneg (fun i _ => (entropyReg_approx hε (hP.eigenvalues_nonneg i)).1),?_⟩
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    (entropyReg_approx hε (hP.eigenvalues_nonneg i)).2)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using h

/-- Partial trace cannot increase the deficit from the appropriate
maximal entropy. The proof compares P to its marginal tensored with
the uniform discarded factor, using the regularized spectral
supporting line. No general data-processing theorem is assumed. -/
theorem vonNeumannEntropy_partialTrace_add_log {P : Matrix (A×B) (A×B) ℂ}
    (hP : P.PosSemidef) (ht : P.trace=1) :
    vonNeumannEntropy P ≤ vonNeumannEntropy (traceOutRight P)+Real.log (Fintype.card B:ℝ) := by
  let N := traceOutRight P
  let L := constant_cut_lift (A := A) (B := B)
  let b : ℝ := Fintype.card B
  let M := b⁻¹ • N
  let Q := L M
  have hb : 0<b := Nat.cast_pos.mpr Fintype.card_pos
  have hN : N.PosSemidef := traceOutRight_posSemidef hP
  have hNt : N.trace=1 := (traceOutRight_trace P).trans ht
  have hM : M.PosSemidef := by
    change (((b⁻¹:ℝ):ℂ) • N).PosSemidef
    exact hN.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hb.le))
  have hQ : Q.PosSemidef := constant_cut_lift_posSemidef hM
  have hQN : traceOutRight Q=N := by
    change traceOutRight (L (b⁻¹ • N))=N
    rw [traceOutRight_constant_cut_lift]
    change (b:ℂ) • ((b⁻¹:ℝ):ℂ) • N = N
    rw [Complex.ofReal_inv,smul_smul,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hb.ne'),one_smul]
  have hre (ε : ℝ) (hε : 0<ε) : regularEntropy ε P≤regularEntropy ε Q := by
    have h := trace_cfc_tangent_of_pointwise hQ.isHermitian hP.isHermitian (entropyReg ε)
      (entropyRegSlope ε) (fun i j =>
        entropyReg_tangent hε (hQ.eigenvalues_nonneg i) (hP.eigenvalues_nonneg j))
    change regularEntropy ε P-regularEntropy ε Q≤
      (Matrix.trace (cfc (entropyRegSlope ε) Q*(P-Q))).re at h
    have he := constant_cut_lift_cfc (B := B) hM.isHermitian (entropyRegSlope ε)
    change L (cfc (entropyRegSlope ε) M)=cfc (entropyRegSlope ε) Q at he
    rw [← he] at h
    change _ ≤ (Matrix.trace (Matrix.blockDiagonal (fun _ : B => cfc (entropyRegSlope ε) M)*
      (P-Q))).re at h
    rw [← trace_mul_traceOutRight,traceOutRight_sub,hQN,show traceOutRight P=N from rfl,
      sub_self,Matrix.mul_zero,Matrix.trace_zero,Complex.zero_re] at h
    linarith
  have hPQ : vonNeumannEntropy P≤vonNeumannEntropy Q := by
    by_contra! hh
    let C : ℝ := Fintype.card (A×B)
    let ε := (vonNeumannEntropy P-vonNeumannEntropy Q)/(2*C)
    have hC : 0<C := Nat.cast_pos.mpr Fintype.card_pos
    have hε : 0<ε := div_pos (sub_pos.mpr hh) (by positivity)
    have heq : C*ε = (vonNeumannEntropy P-vonNeumannEntropy Q)/2 := by
      unfold ε
      field_simp [hC.ne']
    have hε' := (regularEntropy_approx hε hP).2
    change _ ≤ C*ε at hε'
    rw [heq] at hε'
    linarith only [hh,hε',(regularEntropy_approx hε hQ).1,hre ε hε]
  have hS : vonNeumannEntropy Q=vonNeumannEntropy N+Real.log b := by
    have he := constant_cut_lift_cfc (B := B) hM.isHermitian Real.negMulLog
    change L (cfc Real.negMulLog M)=cfc Real.negMulLog Q at he
    unfold vonNeumannEntropy
    rw [← he,trace_re_constant_cut_lift]
    change b*(Matrix.trace (cfc Real.negMulLog M)).re=(Matrix.trace (cfc Real.negMulLog N)).re+Real.log b
    have hf := cfc_comp_const_mul (p := IsSelfAdjoint) b⁻¹ Real.negMulLog N
      Real.continuous_negMulLog.continuousOn (show IsSelfAdjoint N from hN.isHermitian)
    change cfc (fun x => Real.negMulLog (b⁻¹*x)) N=cfc Real.negMulLog M at hf
    rw [← hf,trace_cfc_re_sum hN.isHermitian,trace_cfc_re_sum hN.isHermitian]
    simp_rw [Real.negMulLog_mul]
    rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,sum_eigenvalues_eq_one hN.isHermitian hNt,
      one_mul]
    simp only [Real.negMulLog_eq_neg,Real.log_inv]
    field_simp [hb.ne']
    <;> ring
  exact hPQ.trans_eq hS

theorem vonNeumannEntropy_deficit_traceOutRight_le {P : Matrix (A×B) (A×B) ℂ}
    (hP : P.PosSemidef) (ht : P.trace=1) :
    Real.log (Fintype.card A:ℝ)-vonNeumannEntropy (traceOutRight P)≤
      Real.log (Fintype.card (A×B):ℝ)-vonNeumannEntropy P := by
  rw [Fintype.card_prod,Nat.cast_mul,Real.log_mul
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  linarith only [vonNeumannEntropy_partialTrace_add_log hP ht]

#print axioms vonNeumannEntropy_partialTrace_add_log
#print axioms vonNeumannEntropy_deficit_traceOutRight_le

end
end FastScramblers
