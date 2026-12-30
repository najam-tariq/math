import NT.QuantumInformation.BellInjection.HaarEntropy

open Finset Matrix MeasureTheory
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
namespace FastScramblers
noncomputable section

variable {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
variable [Fintype B] [DecidableEq B] [Nonempty B]

lemma traceOutRight_scalar_identity (c : ℂ) :
    traceOutRight (c • (1 : Matrix (A×B) (A×B) ℂ)) =
      ((Fintype.card B:ℂ)*c) • (1 : Matrix A A ℂ) := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [traceOutRight,Matrix.one_apply, nsmul_eq_mul]
  · simp [traceOutRight,Matrix.one_apply,h]

lemma traceOutLeft_scalar_identity (c : ℂ) :
    traceOutLeft (c • (1 : Matrix (A×B) (A×B) ℂ)) =
      ((Fintype.card A:ℂ)*c) • (1 : Matrix B B ℂ) := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [traceOutLeft,Matrix.one_apply,nsmul_eq_mul]
  · simp [traceOutLeft,Matrix.one_apply,h]

lemma squareTrace_scalar_identity (c : ℂ) :
    squareTrace (c • (1 : Matrix A A ℂ)) = c^2*(Fintype.card A:ℂ) := by
  unfold squareTrace
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,Matrix.trace_smul,Matrix.trace_one]
  simp [pow_two]

abbrev initialHaarIdentity (A B : Type*) [DecidableEq A] [DecidableEq B] :
    Matrix (A×B) (A×B) ℂ := 1

lemma initialHaar_avg_right :
    traceOutRight (averageIsometryOutput (initialHaarIdentity A B)) =
      (Fintype.card A:ℂ)⁻¹ • (1 : Matrix A A ℂ) := by
  unfold initialHaarIdentity averageIsometryOutput
  rw [Matrix.conjTranspose_one,Matrix.mul_one,traceOutRight_scalar_identity,
    Fintype.card_prod,Nat.cast_mul,_root_.mul_inv_rev,← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_mul]

lemma initialHaar_avg_left :
    traceOutLeft (averageIsometryOutput (initialHaarIdentity A B)) =
      (Fintype.card B:ℂ)⁻¹ • (1 : Matrix B B ℂ) := by
  unfold initialHaarIdentity averageIsometryOutput
  rw [Matrix.conjTranspose_one,Matrix.mul_one,traceOutLeft_scalar_identity,
    Fintype.card_prod,Nat.cast_mul,_root_.mul_inv_rev,mul_comm ((Fintype.card B:ℂ)⁻¹),
    ← mul_assoc,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_mul]

lemma real_purity_uniform_identity :
    (squareTrace ((Fintype.card A:ℂ)⁻¹ • (1 : Matrix A A ℂ))).re =
      (Fintype.card A:ℝ)⁻¹ := by
  rw [squareTrace_scalar_identity]
  have hA : (Fintype.card A:ℂ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h : ((Fintype.card A:ℂ)⁻¹)^2*(Fintype.card A:ℂ) = (Fintype.card A:ℂ)⁻¹ := by
    field_simp
  rw [h,← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.ofReal_re]

lemma initialHaar_gram :
    (initialHaarIdentity A B)ᴴ * (initialHaarIdentity A B)=1 := by
  simp [initialHaarIdentity]

/-- Initial Haar reservoir, before injection: true trace distance to the
uniform cut is at most the square root of the dimension ratio, and the
absolute expected entropy deficit is at most log(1 + that ratio). -/
theorem initialHaar_expected_trace_and_entropy :
    let W := initialHaarIdentity A B
    (∫ ξ,dualTraceNorm (haarCutDelta W ξ) ∂complexHaarInput (A×B)) ≤
      Real.sqrt ((Fintype.card A:ℝ)/(Fintype.card B:ℝ)) ∧
    (∫ ξ,Real.log (Fintype.card A:ℝ)-vonNeumannEntropy (haarOutputCut W ξ)
      ∂complexHaarInput (A×B)) ≤ Real.log (1+(Fintype.card A:ℝ)/(Fintype.card B:ℝ)) := by
  dsimp only
  let W := initialHaarIdentity A B
  let μ := complexHaarInput (A×B)
  let a : ℝ := Fintype.card A
  let b : ℝ := Fintype.card B
  have ha : 0<a := Nat.cast_pos.mpr Fintype.card_pos
  have hb : 0<b := Nat.cast_pos.mpr Fintype.card_pos
  have hW : Wᴴ*W=1 := initialHaar_gram
  constructor
  · have ht := complexHaar_expected_cut_trace_distance W
    change (∫ ξ,dualTraceNorm (haarCutDelta W ξ) ∂μ) ≤ Real.sqrt (a/b)
    apply ht.trans
    change Real.sqrt (a*(squareTrace (traceOutLeft
      (averageIsometryOutput (initialHaarIdentity A B)))).re) ≤ _
    rw [initialHaar_avg_left,real_purity_uniform_identity]
    apply le_of_eq
    congr 1
  · apply (complexHaar_expected_entropyDeficit W hW).trans
    have hP : 1/a ≤ ∫ ξ,haarCutPurity W ξ ∂μ := by
      calc
        1/a = ∫ _ : ComplexUnitSphere (A×B),1/a ∂μ := by simp [μ]
        _ ≤ _ := integral_mono (integrable_const _)
          (integrable_haar_real_continuous (continuous_haarCutPurity W))
          (fun ξ => density_purity_lower (haarOutputCut_posSemidef W ξ).isHermitian
            (haarOutputCut_trace_one W hW ξ))
    apply Real.log_le_log (mul_pos ha ((one_div_pos.mpr ha).trans_le hP))
    change a*(∫ ξ,haarCutPurity (initialHaarIdentity A B) ξ ∂μ) ≤ 1+a/b
    rw [complexHaar_expected_real_cut_purity,initialHaar_avg_right,initialHaar_avg_left,
      real_purity_uniform_identity,real_purity_uniform_identity]
    let D := Fintype.card (A×B)
    let f : ℝ := (D:ℝ)/(D+1:ℕ)
    change a*(f*(a⁻¹+b⁻¹)) ≤ 1+a/b
    have hf : f≤1 := by
      apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos D))).mpr
      simpa only [one_mul] using (show (D:ℝ) ≤ ((D+1:ℕ):ℝ) by exact_mod_cast Nat.le_succ D)
    calc
      _ ≤ a*(a⁻¹+b⁻¹) := by
        apply mul_le_mul_of_nonneg_left _ ha.le
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hf (by positivity : 0≤a⁻¹+b⁻¹)
      _ = _ := by field_simp <;> ring

/-- The reservoir has n+1 d-level sites. Every cut of s sites with
2s ≤ n gets the manuscript's initial estimates. -/
theorem initialHaar_expected_trace_and_entropy_sites (d n s : ℕ) (hd : 0<d)
    (hs : 2*s≤n) (hA : Fintype.card A=d^s) (hB : Fintype.card B=d^(n+1-s)) :
    let W := initialHaarIdentity A B
    (∫ ξ,dualTraceNorm (haarCutDelta W ξ) ∂complexHaarInput (A×B)) ≤
      Real.sqrt (1/(d:ℝ)) ∧
    (∫ ξ,Real.log (Fintype.card A:ℝ)-vonNeumannEntropy (haarOutputCut W ξ)
      ∂complexHaarInput (A×B)) ≤ Real.log (1+1/(d:ℝ)) := by
  dsimp only
  have hd' : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hb : (1:ℝ)≤(d:ℝ) := by exact_mod_cast hd
  have hp : (d:ℝ)^(s+1)≤(d:ℝ)^(n+1-s) := pow_le_pow_right₀ hb (by omega)
  have hr : (Fintype.card A:ℝ)/(Fintype.card B:ℝ) ≤ 1/(d:ℝ) := by
    rw [hA,hB,Nat.cast_pow,Nat.cast_pow,div_le_div_iff₀ (pow_pos hd' _) hd',one_mul]
    simpa only [pow_succ] using hp
  have h := initialHaar_expected_trace_and_entropy (A := A) (B := B)
  exact ⟨h.1.trans (Real.sqrt_le_sqrt hr),
    h.2.trans (Real.log_le_log (by positivity) (add_le_add_right hr 1))⟩

#print axioms initialHaar_expected_trace_and_entropy
#print axioms initialHaar_expected_trace_and_entropy_sites

end
end FastScramblers
