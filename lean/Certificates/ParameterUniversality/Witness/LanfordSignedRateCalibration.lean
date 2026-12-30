import Witness.LanfordSignedRealComparison

namespace FeigenbaumTangency
open Function Set Filter
open scoped Topology
noncomputable section
open LanfordGrid

theorem expanding_left_evaluation_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E→L[ℝ] E) (L : E→L[ℝ] ℝ) {α : ℝ} {e : E}
    (he : e≠0) (hα : 1<α) (hAe : A e=α • e)
    (hStable : ∃ C : ℝ, ∀ v, L v=0 → ∀ n : ℕ, ‖(A^[n]) v‖≤C*((99:ℝ)/100)^n*‖v‖) :
    L e≠0 := by
  have hα0 : 0<α := (by norm_num : (0:ℝ)<1).trans hα
  intro hz
  obtain ⟨C,hC⟩ := hStable
  have hPow (n : ℕ) : (A^[n]) e=α^n • e := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,map_smul,hAe,smul_smul,pow_succ]
  have hn (n : ℕ) : 1≤C*(((99:ℝ)/100)/α)^n := by
    have hh := hC e hz n
    rw [hPow,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hα0 _)] at hh
    have ht := le_of_mul_le_mul_right hh (norm_pos_iff.mpr he)
    rw [div_pow,←mul_div_assoc]
    apply (le_div_iff₀ (pow_pos hα0 n)).2
    simpa only [one_mul] using ht
  have hr : |((99:ℝ)/100)/α|<1 := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_lt_one hα0).2 ((by norm_num : (99:ℝ)/100<1).trans hα)
  have hT : Tendsto (fun n : ℕ => C*(((99:ℝ)/100)/α)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).const_mul C
  obtain ⟨n,hn'⟩ := (hT.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))).exists
  exact (not_le_of_gt hn') (hn n)

/-- A left eigenfunctional with a contracting kernel identifies
every genuine expanding eigenvalue of the same operator. -/
theorem expanding_rate_eq_of_left_kernel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E→L[ℝ] E) (L : E→L[ℝ] ℝ) {α β : ℝ} {e : E}
    (he : e≠0) (hα : 1 < α) (hAe : A e=α • e)
    (hL : ∀ v, L (A v)=β*L v)
    (hStable : ∃ C : ℝ, ∀ v, L v=0 → ∀ n : ℕ, ‖(A^[n]) v‖≤C*((99:ℝ)/100)^n*‖v‖) :
    α=β := by
  have hLe := expanding_left_evaluation_ne_zero A L he hα hAe hStable
  have h := hL e
  rw [hAe,map_smul,smul_eq_mul] at h
  exact mul_right_cancel₀ hLe h

/-- In a split with a contracting kernel, normalization by the left
functional identifies the entire expanding eigendirection. -/
theorem expanding_direction_eq_of_left_kernel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E→L[ℝ] E) (L : E→L[ℝ] ℝ) {α : ℝ} {e f : E}
    (hα : 1<α) (he : A e=α • e) (hf : A f=α • f) (hLf : L f=1)
    (hStable : ∃ C : ℝ, ∀ v, L v=0 → ∀ n : ℕ, ‖(A^[n]) v‖≤C*((99:ℝ)/100)^n*‖v‖) :
    e=L e • f := by
  apply sub_eq_zero.mp
  by_contra h
  have hr : A (e-L e • f)=α • (e-L e • f) := by
    rw [map_sub,map_smul,he,hf,smul_sub,smul_comm (L e) α]
  have hL : L (e-L e • f)=0 := by rw [map_sub,map_smul,hLf,smul_eq_mul,mul_one,sub_self]
  exact (expanding_left_evaluation_ne_zero A L h hα hr hStable) hL

private theorem oldCoeffJetLinear_ne_zero_of_head {e : WienerCoeffs} (he : e 0≠0) :
    oldCoeffJetLinear e≠0 := by
  intro hz
  let h := oldCoeffSmoothDirection e
  have hN : oldDirectionJetNorm 4 h=0 := by
    change ‖oldCoeffJetLinear e‖=0
    change ‖((oldCoeffJetLinear e : CompletedOldRealJets 4):OldRealFullJets 4)‖=0
    rw [hz,Submodule.coe_zero,norm_zero]
  have hh := oldDirectionJetNorm_bound 4 h 0 (by norm_num) 1 (by norm_num)
  rw [iteratedDeriv_zero,hN] at hh
  change |(oldCoeffSmoothDirection e).val 1|≤0 at hh
  rw [oldCoeffSmoothDirection_eqOn e (by norm_num : (1:ℝ)∈Icc (-1:ℝ) 1),
    oldCoeffDirection_one,abs_neg,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤10)] at hh
  have hAbs : |e 0|≤0 := by linarith only [hh]
  exact he (abs_eq_zero.mp (le_antisymm hAbs (abs_nonneg _)))

/-- The signed-family real-jet expanding rate agrees with the coefficient
rate and inherits its numerical enclosure. -/
theorem LanfordBranchSetup.signed_expanding_rate_calibrated
    {p : WienerCoeffs} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q)
    (hp : p∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000))
    (hN : lanfordWeightedNewton p=p)
    (L : CompletedOldRealJets 4→L[ℝ] ℝ) {lam : ℝ}
    (hLeft : ∀ v, L (B.realJetLinearReturn 4 v)=lam*L v)
    (hStable : ∃ C : ℝ, ∀ v, L v=0 → ∀ n : ℕ,
      ‖((B.realJetLinearReturn 4)^[n]) v‖≤C*((99:ℝ)/100)^n*‖v‖) :
    (4669201609101:ℝ)/10^12≤lam ∧ lam≤(4669201609105:ℝ)/10^12 ∧ 21<lam^2 := by
  have hpB := Metric.ball_subset_closedBall hp
  obtain ⟨ell,e,lam0,hRate,he,h0,hAe,hEll,hS,_,hL,hE,_⟩ := lanfordReturn_derivative_hyperbolic_quantitative hpB
  have he' : e≠0 := by
    intro he0
    rw [he0,map_zero] at he
    exact zero_ne_one he
  have hHead := lanford_expanding_vector_head_ne_zero hpB hRate he' hAe
  have hA : B.realJetLinearReturn 4 (oldCoeffJetLinear e)=lam0 • oldCoeffJetLinear e := by
    rw [B.realJetLinearReturn_intertwines_coefficient hp,hAe,map_smul]
  have hEq : lam0=lam := by
    exact expanding_rate_eq_of_left_kernel (E:=CompletedOldRealJets 4)
      (α:=lam0) (β:=lam) (e:=oldCoeffJetLinear e) (B.realJetLinearReturn 4) L
      (oldCoeffJetLinear_ne_zero_of_head hHead) (by linarith only [hRate]) hA hLeft hStable
  have hV : ‖trialVector-wienerOriginUnit‖≤(1:ℝ)/3 := by
    have h0' : (trialVector-wienerOriginUnit) 0=0 := by
      simp only [lp.coeFn_sub,Pi.sub_apply,trialVector_head,wienerOriginUnit,
        wienerMonomial_apply,if_true,sub_self]
    have ht : (∑' n, |(trialVector-wienerOriginUnit) (n+1)|)=(∑' n, |trialVector (n+1)|) := by
      apply tsum_congr
      intro n
      simp only [lp.coeFn_sub,Pi.sub_apply,wienerOriginUnit,wienerMonomial_apply,
        if_neg (Nat.succ_ne_zero n),sub_zero]
    have h := trialVector_norm
    rw [wiener_norm_tail_eq,trialVector_head,abs_one] at h
    rw [wiener_norm_tail_eq (trialVector-wienerOriginUnit),h0',abs_zero,zero_add,ht]
    linarith only [h]
  have hMu := trialLambda_bounds
  have h := (lanford_eigen_residual_to_expanding_component h0 he hL hE hAe hEll hS hV
    (by linarith only [hMu.1]) (exact_fixed_point_eigen_residual hpB hN)).2.2.1
  rw [hEq] at h
  have hlo : (4669201609101:ℝ)/10^12≤lam := by linarith only [hMu.1,(abs_le.mp h).1]
  have hhi : lam≤(4669201609105:ℝ)/10^12 := by linarith only [hMu.2,(abs_le.mp h).2]
  have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4669201609101/10^12) hlo 2
  exact ⟨hlo,hhi,(by norm_num : (21:ℝ)<((4669201609101:ℝ)/10^12)^2).trans_le hsq⟩

/-- Once the rates agree, the coefficient eigenvector and the
signed-family normal describe the same real jet direction. -/
theorem LanfordBranchSetup.signed_jet_direction_align
    {p : WienerCoeffs} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q)
    (hp : p∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000))
    (L : CompletedOldRealJets 4→L[ℝ] ℝ) {lam : ℝ} {e : WienerCoeffs} {f : CompletedOldRealJets 4}
    (hLam : 1<lam) (he : lanfordReturnDerivative p e=lam • e)
    (hf : B.realJetLinearReturn 4 f=lam • f) (hLf : L f=1)
    (hStable : ∃ C : ℝ, ∀ v, L v=0 → ∀ n : ℕ,
      ‖((B.realJetLinearReturn 4)^[n]) v‖≤C*((99:ℝ)/100)^n*‖v‖) :
    oldCoeffJetLinear e=L (oldCoeffJetLinear e) • f := by
  have hA := B.realJetLinearReturn_intertwines_coefficient hp e
  rw [he,map_smul] at hA
  exact expanding_direction_eq_of_left_kernel (E:=CompletedOldRealJets 4) (α:=lam)
    (e:=oldCoeffJetLinear e) (f:=f) (B.realJetLinearReturn 4) L hLam hA hf hLf hStable

#print axioms expanding_rate_eq_of_left_kernel
#print axioms expanding_direction_eq_of_left_kernel
#print axioms LanfordBranchSetup.signed_jet_direction_align
#print axioms LanfordBranchSetup.signed_expanding_rate_calibrated

end
end FeigenbaumTangency
