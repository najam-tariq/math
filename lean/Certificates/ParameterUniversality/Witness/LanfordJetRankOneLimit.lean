import Witness.LanfordStableJetPowers

namespace FeigenbaumTangency
open Set Function Filter
open scoped Topology
noncomputable section

/-- After removing the known expanding eigenvalue, the residual of a real
bounded linear iterate is the stable iterate divided by the same power. -/
theorem normalized_iterate_rankOne_error {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : X→L[ℝ] X) (L : X→L[ℝ] ℝ) (v : X) {lam : ℝ} (hLam : 0<lam)
    (hLv : L v=1) (hAv : A v=lam • v)
    {C ρ : ℝ} (hPow : ∀ z : X, L z=0 → ∀ n : ℕ, ‖(A^[n]) z‖≤C*ρ^n*‖z‖)
    (x : X) (n : ℕ) :
    ‖(lam^n)⁻¹ • (A^[n]) x-L x • v‖≤C*(ρ/lam)^n*‖x-L x • v‖ := by
  let w := x-L x • v
  have hw : L w=0 := by simp [w,hLv]
  have hSplit (m : ℕ) : (A^[m]) x=lam^m • (L x • v)+(A^[m]) w := by
    induction m with
    | zero =>
      change x=(lam^0) • (L x • v)+(x-L x • v)
      rw [pow_zero,one_smul,add_sub_cancel]
    | succ m ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,map_add,
        map_smul,map_smul,hAv]
      congr 1
      simp only [smul_smul,pow_succ]
      congr 1
      ring
  have hEq :
      (lam^n)⁻¹ • (A^[n]) x-L x • v = (lam^n)⁻¹ • (A^[n]) w := by
    rw [hSplit,smul_add,smul_smul,inv_mul_cancel₀ (pow_ne_zero n hLam.ne'),one_smul,
      add_sub_cancel_left]
  rw [hEq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hLam.le n))]
  calc
    _ ≤ (lam^n)⁻¹*(C*ρ^n*‖w‖) :=
      mul_le_mul_of_nonneg_left (hPow w hw n) (inv_nonneg.mpr (pow_nonneg hLam.le n))
    _ = C*(ρ/lam)^n*‖w‖ := by rw [div_pow,div_eq_mul_inv]; ring

theorem normalized_iterate_tendsto_rankOne {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : X→L[ℝ] X) (L : X→L[ℝ] ℝ) (v : X) {lam : ℝ} (hLam : 0<lam)
    (hLv : L v=1) (hAv : A v=lam • v)
    {C ρ : ℝ} (hρ₀ : 0≤ρ) (hρ : ρ<lam)
    (hPow : ∀ z : X, L z=0 → ∀ n : ℕ, ‖(A^[n]) z‖≤C*ρ^n*‖z‖)
    (x : X) :
    Tendsto (fun n : ℕ => (lam^n)⁻¹ • (A^[n]) x) atTop (𝓝 (L x • v)) := by
  have hlt : |ρ/lam|<1 := by
    rw [abs_of_nonneg (div_nonneg hρ₀ hLam.le)]
    exact (div_lt_one hLam).2 hρ
  have hTiny : Tendsto (fun n : ℕ => C*(ρ/lam)^n*‖x-L x • v‖) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hlt).const_mul C).mul_const ‖x-L x • v‖
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [hTiny.eventually (gt_mem_nhds hε)] with n hn
  rw [dist_eq_norm]
  exact (normalized_iterate_rankOne_error A L v hLam hLv hAv hPow x n).trans_lt hn

/-- Evaluation of the zeroth component of the completed jet at the
physical endpoint. This is the observable cutting out the exact centers. -/
def oldJetEndpoint : CompletedOldRealJets 4→L[ℝ] ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ (⟨1,by norm_num⟩ : OldRealInterval)).comp
    (((ContinuousLinearMap.proj (R:=ℝ) (0:Fin 5)) :
      OldRealFullJets 4 →L[ℝ] (BoundedContinuousFunction OldRealInterval ℝ)).comp
      (completedOldRealJetSubmodule 4).subtypeL)

theorem oldJetEndpoint_dense (h : oldSmoothEvenDirections) :
    oldJetEndpoint (oldRealJetDense 4 h)=h.val 1 := rfl

theorem oldJetEndpoint_coefficient (e : WienerCoeffs) :
    oldJetEndpoint (oldCoeffJetLinear e)= -(e 0/10) := by
  change oldJetEndpoint (oldRealJetDense 4 (oldCoeffSmoothDirection e))=_
  rw [oldJetEndpoint_dense,oldCoeffSmoothDirection_eqOn e (show (1:ℝ)∈Icc (-1) 1 by norm_num),
    oldCoeffDirection_one]

#print axioms normalized_iterate_rankOne_error
#print axioms normalized_iterate_tendsto_rankOne
#print axioms oldJetEndpoint_coefficient
end
end FeigenbaumTangency
