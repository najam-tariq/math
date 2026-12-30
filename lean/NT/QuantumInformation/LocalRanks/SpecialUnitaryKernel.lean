import NT.QuantumInformation.LocalRanks.SpecialUnitaryEntropyLimit

open BoundedContinuousFunction Complex Filter Finset Matrix MeasureTheory Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator ContDiff Topology ComplexConjugate

namespace SeparableVolume
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
local notation "G" => MatSU J
local notation "M" => Matrix J J ℂ
local notation "B" => G →ᵇ ℝ
local notation "nuSU" => specialUnitaryHaar J

private instance suKernelHaarOpenPos : Measure.IsOpenPosMeasure nuSU := by
  unfold specialUnitaryHaar
  infer_instance

omit [DecidableEq J] in
private theorem suRank_pos : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos

/-- The polynomial kernel peaks at the identity of the actual measured group. -/
def suKernelBase (V : G) : ℝ := (1 + (specialUnitaryMatrix V).trace.re / (Fintype.card J : ℝ))/2

@[simp] theorem suKernelBase_one : suKernelBase (1 : G) = 1 := by
  have hn := (suRank_pos (J := J)).ne'
  simp [suKernelBase, hn]

/-- Real trace in the ambient real matrix normed space. -/
def suTraceReCLM (J : Type*) [Fintype J] : Matrix J J ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap J ℝ ℂ))

omit [DecidableEq J] [Nonempty J] in
@[simp] theorem suTraceReCLM_apply (A : M) : suTraceReCLM J A = A.trace.re := rfl

omit [Nonempty J] in
theorem suKernelBase_continuous : Continuous (suKernelBase (J := J)) := by
  have h : Continuous (fun V : G => (specialUnitaryMatrix V).trace.re) :=
    (suTraceReCLM J).continuous.comp specialUnitaryMatrix_continuous
  exact (continuous_const.add (h.div_const _)).div_const _

omit [Nonempty J] in
private theorem suTrace_re_ge (V : G) : -(Fintype.card J : ℝ) ≤ (specialUnitaryMatrix V).trace.re := by
  have hi (i : J) : -1 ≤ (specialUnitaryMatrix V i i).re := by
    have h := entry_norm_bound_of_unitary (V : MatU J).2 i i
    exact (abs_le.mp ((Complex.abs_re_le_norm _).trans h)).1
  unfold Matrix.trace Matrix.diag
  rw [Complex.re_sum]
  have h : (∑ _ : J, (-1 : ℝ)) ≤ ∑ i : J, (specialUnitaryMatrix V i i).re :=
    sum_le_sum fun i _ => hi i
  simpa using h

theorem suKernelBase_nonneg (V : G) : 0 ≤ suKernelBase V := by
  have hr := suRank_pos (J := J)
  have h := (le_div_iff₀ hr).2 (show (-1 : ℝ) * (Fintype.card J : ℝ) ≤ (specialUnitaryMatrix V).trace.re by
    simpa only [neg_one_mul] using suTrace_re_ge V)
  unfold suKernelBase
  linarith only [h]

/-- The kernel's distance profile is exact in the chordal Hilbert–Schmidt metric. -/
theorem suKernelBase_eq_distance (V : G) :
    suKernelBase V = 1 - hs (specialUnitaryMatrix V - 1)^2 / (4 * (Fintype.card J : ℝ)) := by
  let A := specialUnitaryMatrix V
  have hg : Aᴴ * A = 1 := matU_gram (V : MatU J)
  have he : (A-1)ᴴ * (A-1) = 1 - A - Aᴴ + 1 := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul,
      Matrix.mul_sub, hg, Matrix.one_mul, Matrix.mul_one]
    abel
  have hd : hs (A-1)^2 = 2*(Fintype.card J : ℝ) - 2*A.trace.re := by
    rw [← trace_adjoint_mul_re, he]
    simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_conjTranspose,
      Complex.add_re, Complex.sub_re, Complex.star_def, Complex.conj_re, Complex.natCast_re]
    ring
  change (1+A.trace.re / (Fintype.card J : ℝ))/2 = _
  rw [hd]
  field_simp [(suRank_pos (J := J)).ne']
  ring

def suKernelWeight (m : ℕ) (V : G) : ℝ := suKernelBase V ^ m

def suKernelMass (J : Type*) [Fintype J] [DecidableEq J] [Nonempty J] (m : ℕ) : ℝ :=
  ∫ V : MatSU J, suKernelWeight m V ∂specialUnitaryHaar J

omit [Nonempty J] in
theorem suKernelWeight_continuous (m : ℕ) : Continuous (suKernelWeight (J := J) m) :=
  suKernelBase_continuous.pow m

theorem suKernelWeight_nonneg (m : ℕ) (V : G) : 0 ≤ suKernelWeight m V :=
  pow_nonneg (suKernelBase_nonneg V) m

omit [Nonempty J] in
private theorem suKernel_integrable {f : G → ℝ} (hf : Continuous f) : Integrable f nuSU :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem suKernelMass_pos (m : ℕ) : 0 < suKernelMass J m := by
  apply integral_pos_of_integrable_nonneg_nonzero (x := (1 : G))
    (suKernelWeight_continuous m) (suKernel_integrable (suKernelWeight_continuous m)) (suKernelWeight_nonneg m)
  simp [suKernelWeight]

/-- The normalized convolution, kept in translation form so that its
logarithmic modulus is preserved before any polynomial representation. -/
def suKernelApprox (p : B) (m : ℕ) (U : G) : ℝ :=
  (∫ V : G, p (U*V) * suKernelWeight m V ∂nuSU) / suKernelMass J m

theorem suKernelApprox_change_variables (p : B) (m : ℕ) (U : G) :
    suKernelApprox p m U = (∫ W : G, p W * suKernelWeight m (U⁻¹*W) ∂nuSU) / suKernelMass J m := by
  unfold suKernelApprox
  congr 1
  have h := integral_mul_left_eq_self (μ := nuSU) (fun W : G => p W * suKernelWeight m (U⁻¹*W)) U
  simpa only [inv_mul_cancel_left] using h

omit [Nonempty J] in
private theorem suKernelApprox_integrable (p : B) (m : ℕ) (U : G) :
    Integrable (fun V : G => p (U*V) * suKernelWeight m V) nuSU :=
  suKernel_integrable ((p.continuous.comp (continuous_const.mul continuous_id)).mul (suKernelWeight_continuous m))

theorem suKernelApprox_pos (p : B) (hp : ∀ U, 0 < p U) (m : ℕ) (U : G) : 0 < suKernelApprox p m U := by
  apply div_pos _ (suKernelMass_pos m)
  apply integral_pos_of_integrable_nonneg_nonzero (x := (1 : G))
    ((p.continuous.comp (continuous_const.mul continuous_id)).mul (suKernelWeight_continuous m))
    (suKernelApprox_integrable p m U) (fun V => mul_nonneg (hp (U*V)).le (suKernelWeight_nonneg m V))
  change p (U*1) * suKernelWeight m (1 : G) ≠ 0
  simpa only [mul_one,suKernelWeight,suKernelBase_one,one_pow] using (hp U).ne'

omit [Nonempty J] in
theorem suLogLip_le_exp_mul (p : B) (hp : ∀ U, 0 < p U) {L : ℝ}
    (hlog : ∀ U V : G, |Real.log (p U) - Real.log (p V)| ≤
      L * hs (specialUnitaryMatrix U - specialUnitaryMatrix V)) (U V : G) :
    p U ≤ Real.exp (L * hs (specialUnitaryMatrix U - specialUnitaryMatrix V)) * p V := by
  have hle := (le_abs_self _).trans (hlog U V)
  have he : Real.log (p U) ≤ L * hs (specialUnitaryMatrix U - specialUnitaryMatrix V) + Real.log (p V) := by
    linarith only [hle]
  simpa only [Real.exp_add, Real.exp_log (hp U), Real.exp_log (hp V)] using Real.exp_le_exp.mpr he

/-- Positive convolution preserves the original logarithmic Lipschitz
constant exactly in the bi-invariant Hilbert–Schmidt distance. -/
theorem suKernelApprox_logLip (p : B) (hp : ∀ U, 0 < p U) {L : ℝ}
    (hlog : ∀ U V : G, |Real.log (p U) - Real.log (p V)| ≤
      L * hs (specialUnitaryMatrix U - specialUnitaryMatrix V)) (m : ℕ) (U V : G) :
    |Real.log (suKernelApprox p m U) - Real.log (suKernelApprox p m V)| ≤
      L * hs (specialUnitaryMatrix U - specialUnitaryMatrix V) := by
  have h (U₁ U₂ : G) : suKernelApprox p m U₁ ≤
      Real.exp (L * hs (specialUnitaryMatrix U₁ - specialUnitaryMatrix U₂)) * suKernelApprox p m U₂ := by
    unfold suKernelApprox
    rw [← mul_div_assoc, ← integral_const_mul]
    apply div_le_div_of_nonneg_right _ (suKernelMass_pos m).le
    apply integral_mono (suKernelApprox_integrable p m U₁)
      ((suKernelApprox_integrable p m U₂).const_mul _)
    intro W
    have hpt := suLogLip_le_exp_mul p hp hlog (U₁*W) (U₂*W)
    have he := (specialUnitary_chordal_biinvariant W U₁ U₂).2
    change hs (specialUnitaryMatrix (U₁*W) - specialUnitaryMatrix (U₂*W)) =
      hs (specialUnitaryMatrix U₁ - specialUnitaryMatrix U₂) at he
    rw [he] at hpt
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hpt (suKernelWeight_nonneg m W)
  have hlog' (U₁ U₂ : G) : Real.log (suKernelApprox p m U₁) - Real.log (suKernelApprox p m U₂) ≤
      L * hs (specialUnitaryMatrix U₁ - specialUnitaryMatrix U₂) := by
    have he := Real.log_le_log (suKernelApprox_pos p hp m U₁) (h U₁ U₂)
    rw [Real.log_mul (Real.exp_ne_zero _) (suKernelApprox_pos p hp m U₂).ne',Real.log_exp] at he
    linarith only [he]
  rw [abs_le]
  refine ⟨?_,hlog' U V⟩
  have he := hlog' V U
  have hsym : hs (specialUnitaryMatrix V - specialUnitaryMatrix U) =
      hs (specialUnitaryMatrix U - specialUnitaryMatrix V) := by
    rw [show specialUnitaryMatrix V - specialUnitaryMatrix U =
      -(specialUnitaryMatrix U - specialUnitaryMatrix V) by abel]
    simp only [hs, Matrix.neg_apply, norm_neg]
  rw [hsym] at he
  linarith only [he]

#print axioms suKernelBase_eq_distance
#print axioms suKernelApprox_change_variables
#print axioms suKernelApprox_logLip

end
end SeparableVolume
