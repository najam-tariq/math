import Witness.GapTransfer

namespace FeigenbaumTangency

/-- The archived positive coordinate, with primitive P of 1/w.
The primitive's identity along the local flow is an explicit input
to the coordinate computation. -/
noncomputable def embedding (P : ℝ→ℝ) (pStar eps x : ℝ) : ℝ :=
  pStar*Real.exp (P x/eps)

theorem embedding_positive (P : ℝ→ℝ) {pStar : ℝ} (hpValue : 0<pStar) (eps x : ℝ) :
    0<embedding P pStar eps x := mul_pos hpValue (Real.exp_pos _)

theorem embedding_strictMono (P : ℝ→ℝ) (hP : StrictMono P)
    {pStar eps : ℝ} (hpValue : 0<pStar) (heps : 0<eps) :
    StrictMono (embedding P pStar eps) := by
  intro x y hxy
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (hP hxy) heps)) hpValue

/-- A translated primitive really conjugates postcomposition in the
flow chart to multiplication of one fixed physical shape. -/
theorem literal_multiplication_at_point
    (P F f : ℝ→ℝ) {pStar eps pValue x y : ℝ} (hpValues : 0<pStar) (heps : eps≠0) (hpValue : 0<pValue)
    (hshape : f (embedding P pStar eps x)=embedding P pStar eps (F x)/pStar)
    (hflow : P y=P (F x)+eps*Real.log (pValue/pStar)) :
    embedding P pStar eps y=pValue*f (embedding P pStar eps x) := by
  rw [hshape]
  have hr : 0<pValue/pStar := div_pos hpValue hpValues
  unfold embedding
  rw [hflow,add_div,mul_div_cancel_left₀ _ heps,Real.exp_add,Real.exp_log hr]
  field_simp [hpValues.ne']

theorem multiplier_inverts_log_time {pStar eps pValue : ℝ} (hpValues : 0<pStar)
    (heps : eps≠0) (hpValue : 0<pValue) :
    physicalParameter pStar eps (eps*Real.log (pValue/pStar))=pValue := by
  rw [physicalParameter,mul_div_cancel_left₀ _ heps,Real.exp_log (div_pos hpValue hpValues),
    mul_div_cancel₀ _ hpValues.ne']

#print axioms literal_multiplication_at_point

end FeigenbaumTangency
