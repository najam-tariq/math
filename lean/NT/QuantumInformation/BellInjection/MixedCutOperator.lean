import NT.QuantumInformation.BellInjection.MixedCutBound

open Finset Matrix
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator
namespace FastScramblers
noncomputable section

variable {A U V : Type*} [Fintype A] [Fintype U] [Fintype V] [DecidableEq A] [DecidableEq U] [DecidableEq V]

def withUniform (U : Type*) [Fintype U] [DecidableEq U] (M : Matrix A A ℂ) :
    Matrix (A×U) (A×U) ℂ :=
  (Fintype.card U:ℂ)⁻¹ • Matrix.blockDiagonal (fun _ : U => M)

lemma withUniform_apply (M : Matrix A A ℂ) (x y : A×U) :
    withUniform U M x y=if x.2=y.2 then M x.1 y.1/(Fintype.card U:ℂ) else 0 := by
  unfold withUniform
  by_cases h : x.2=y.2
  · simp [Matrix.blockDiagonal_apply,Matrix.smul_apply,h,smul_eq_mul,div_eq_mul_inv,mul_comm]
  · simp [Matrix.blockDiagonal_apply,Matrix.smul_apply,h]

lemma withUniform_norm_le (M : Matrix A A ℂ) (hM : ‖M‖≤1) :
    ‖withUniform U M‖≤1/(Fintype.card U:ℝ) := by
  unfold withUniform
  rw [norm_smul,norm_inv,Complex.norm_natCast,one_div]
  exact (mul_le_mul_of_nonneg_left (opNorm_blockDiagonal_le _ zero_le_one (fun _ => hM))
    (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (mul_one _)

lemma traceOutLeft_withUniform (M : Matrix A A ℂ) :
    traceOutLeft (withUniform U M)=(Matrix.trace M/(Fintype.card U:ℂ)) • (1 : Matrix U U ℂ) := by
  ext x y
  unfold traceOutLeft Matrix.trace
  simp only [Matrix.diag_apply,withUniform_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  by_cases h : x=y
  · simp only [if_pos h,←Finset.sum_div,mul_one]
  · simp [h]

variable (d : ℕ) [NeZero d]

lemma referenceBellPinch_uniform {R : Type*} [Fintype R] [DecidableEq R]
    (M : Matrix (R×Site d) (R×Site d) ℂ) :
    referenceBellPinch d M=withUniform (Hubs d) (referenceMarginal d M) := by
  rw [bell_pinching_with_reference]
  ext x y
  rw [withUniform_apply]
  simp only [show Fintype.card (Hubs d)=d*d from bellLabel_card d,Nat.cast_mul,pow_two]

lemma traceOutRight_trace {R S : Type*} [Fintype R] [Fintype S] (M : Matrix (R×S) (R×S) ℂ) :
    Matrix.trace (traceOutRight M)=Matrix.trace M := by
  simp only [Matrix.trace,Matrix.diag_apply,traceOutRight,Fintype.sum_prod_type]

lemma trace_outer_self {R : Type*} [Fintype R] (a : R→ℂ) :
    Matrix.trace (outer a a)=(euclideanSize a:ℂ)^2 := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply,outer,Complex.star_def,Complex.mul_conj]
  rw [← Complex.ofReal_sum,← Complex.ofReal_pow,euclideanSize_sq]
  congr 1
  exact Finset.sum_congr rfl (fun x _ => (Complex.sq_norm (a x)).symm)

lemma referenceMarginal_opNorm {R : Type*} [Fintype R] [DecidableEq R]
    (ψ : R×Site d→ℂ) (hψ : euclideanSize ψ≤1) : ‖referenceMarginal d (outer ψ ψ)‖≤1 := by
  change ‖traceOutRight (outer ψ ψ)‖≤1
  have hbound := (traceBound_outer ψ ψ).traceOutRight.opNorm_le
  exact hbound.trans (by nlinarith only [hψ, mul_le_mul hψ hψ (euclideanSize_nonneg ψ) zero_le_one])

lemma referenceMarginal_trace_abs {R : Type*} [Fintype R] [DecidableEq R]
    (ψ : R×Site d→ℂ) (hψ : euclideanSize ψ≤1) : ‖Matrix.trace (referenceMarginal d (outer ψ ψ))‖≤1 := by
  change ‖Matrix.trace (traceOutRight (outer ψ ψ))‖≤1
  rw [traceOutRight_trace,trace_outer_self,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (euclideanSize_nonneg ψ)]
  simpa only [one_pow] using pow_le_pow_left₀ (euclideanSize_nonneg ψ) hψ 2

def keepReferenceMap {R : Type*} (e : U×V≃Hubs d) : (R×U)×V≃R×Hubs d :=
  (Equiv.prodAssoc R U V).trans ((Equiv.refl R).prodCongr e)

lemma keepReferenceMap_apply {R : Type*} (e : U×V≃Hubs d) (x : (R×U)×V) :
    keepReferenceMap d e x=(x.1.1,e (x.1.2,x.2)) := rfl

lemma pinched_cut_with_reference {R : Type*} [Fintype R] [DecidableEq R]
    [Nonempty U] [Nonempty V] (ψ : R×Site d→ℂ) (e : U×V≃Hubs d) :
    traceOutRight ((referenceBellPinch d (outer ψ ψ)).submatrix (keepReferenceMap d e) (keepReferenceMap d e)) =
      withUniform U (referenceMarginal d (outer ψ ψ)) := by
  rw [referenceBellPinch_uniform]
  have hCard : Fintype.card (Hubs d)=Fintype.card U*Fintype.card V := by
    rw [← Fintype.card_prod]
    exact Fintype.card_congr e.symm
  ext a b
  simp only [traceOutRight,Matrix.submatrix_apply,keepReferenceMap_apply,withUniform_apply,e.apply_eq_iff_eq,
    Prod.mk.injEq,and_true]
  by_cases h : a.2=b.2
  · rw [if_pos h]
    simp only [h,if_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hCard,Nat.cast_mul]
    have hv : (Fintype.card V:ℂ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hv]
    <;> ring
  · simp [h]

lemma ideal_cut_with_reference_bound {R : Type*} [Fintype R] [DecidableEq R]
    [Nonempty U] [Nonempty V] (ψ : R×Site d→ℂ) (hψ : euclideanSize ψ≤1) (e : U×V≃Hubs d) :
    ‖traceOutRight ((referenceBellPinch d (outer ψ ψ)).submatrix (keepReferenceMap d e) (keepReferenceMap d e))‖≤
      1/(Fintype.card U:ℝ) := by
  rw [pinched_cut_with_reference]
  exact withUniform_norm_le _ (referenceMarginal_opNorm d ψ hψ)

lemma ideal_cut_without_reference_bound {R : Type*} [Fintype R] [DecidableEq R]
    [Nonempty U] [Nonempty V] (ψ : R×Site d→ℂ) (hψ : euclideanSize ψ≤1) (e : U×V≃Hubs d) :
    ‖traceOutLeft (traceOutRight ((referenceBellPinch d (outer ψ ψ)).submatrix (keepReferenceMap d e) (keepReferenceMap d e)))‖≤
      1/(Fintype.card U:ℝ) := by
  rw [pinched_cut_with_reference,traceOutLeft_withUniform,norm_smul,norm_one,mul_one,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (referenceMarginal_trace_abs d ψ hψ) (Nat.cast_nonneg _)

variable {R : Type*} [Fintype R] [DecidableEq R]
variable {J : Type*} [Fintype J]

def retainedReferenceBlock (m : ℕ) (g t visible : ℝ) (ψ : R×Site d→ℂ) (e : U×V≃Hubs d) :
    Matrix (R×U) (R×U) ℂ :=
  traceOutRight ((averagedReferenceBlock d (J := J) m g t visible ψ).submatrix (keepReferenceMap d e) (keepReferenceMap d e))

theorem mixed_cut_opNorm_reference (m n : ℕ) [NeZero m] [Nonempty U] [Nonempty V]
    {γ T t visible : ℝ} (hγ : 0≤γ) (hT : 0≤T) (ht₀ : T≤t) (ht₁ : t≤2*T)
    (hn : 0<n) (hsize : (4*γ*T)^2≤(n:ℝ)) {c : ℝ} (hhidden : c*(n:ℝ) ≤ (Fintype.card J:ℝ))
    (ψ : R×Site d→ℂ) (hψ : euclideanSize ψ≤1) (e : U×V≃Hubs d) :
    ‖retainedReferenceBlock d (J := J) m (collectiveScale γ n) t visible ψ e‖≤
      1/(Fintype.card U:ℝ)+(d:ℝ)^4*dephasingEnvelope d γ T c := by
  let M := retainedReferenceBlock d (J := J) m (collectiveScale γ n) t visible ψ e
  let P := traceOutRight ((referenceBellPinch d (outer ψ ψ)).submatrix (keepReferenceMap d e) (keepReferenceMap d e))
  have hE := retainedReference_opNorm_error d (J := J) m n (visible := visible) hγ hT ht₀ ht₁ hn hsize hhidden ψ hψ (keepReferenceMap d e)
  change ‖M‖≤_
  rw [show M=(M-P)+P by abel]
  exact (norm_add_le _ _).trans ((add_le_add hE (ideal_cut_with_reference_bound d ψ hψ e)).trans_eq (add_comm _ _))

theorem mixed_cut_opNorm_no_reference (m n : ℕ) [NeZero m] [Nonempty U] [Nonempty V]
    {γ T t visible : ℝ} (hγ : 0≤γ) (hT : 0≤T) (ht₀ : T≤t) (ht₁ : t≤2*T)
    (hn : 0<n) (hsize : (4*γ*T)^2≤(n:ℝ)) {c : ℝ} (hhidden : c*(n:ℝ) ≤ (Fintype.card J:ℝ))
    (ψ : R×Site d→ℂ) (hψ : euclideanSize ψ≤1) (e : U×V≃Hubs d) :
    ‖traceOutLeft (retainedReferenceBlock d (J := J) m (collectiveScale γ n) t visible ψ e)‖≤
      1/(Fintype.card U:ℝ)+(d:ℝ)^4*dephasingEnvelope d γ T c := by
  let M := traceOutLeft (retainedReferenceBlock d (J := J) m (collectiveScale γ n) t visible ψ e)
  let P := traceOutLeft (traceOutRight ((referenceBellPinch d (outer ψ ψ)).submatrix (keepReferenceMap d e) (keepReferenceMap d e)))
  have hh := retainedReference_trace_error d (J := J) m n (visible := visible) hγ hT ht₀ ht₁ hn hsize hhidden ψ hψ (keepReferenceMap d e)
  have he := (TraceBound.traceOutLeft (A := R) (B := U) hh).opNorm_le
  have htrace (B C : Matrix (R×U) (R×U) ℂ) : traceOutLeft (B-C)=traceOutLeft B-traceOutLeft C := by
    ext x y
    simp only [traceOutLeft,Matrix.sub_apply,Finset.sum_sub_distrib]
  rw [htrace] at he
  change ‖M‖≤_
  rw [show M=(M-P)+P by abel]
  exact (norm_add_le _ _).trans ((add_le_add he (ideal_cut_without_reference_bound d ψ hψ e)).trans_eq (add_comm _ _))

#print axioms pinched_cut_with_reference
#print axioms mixed_cut_opNorm_reference
#print axioms mixed_cut_opNorm_no_reference

end
end FastScramblers
