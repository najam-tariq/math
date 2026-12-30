import Mathlib

namespace AutonomousStrange

open Filter Set Function
open scoped BigOperators Topology

variable {X : Type*} [MetricSpace X]

noncomputable def responseGraph (F : X ≃ₜ X) (ρ : ℝ) (h : X→ℝ) (x : X) : ℝ :=
  ∑' n : ℕ, ρ^n*h ((F.symm^[n+1]) x)

theorem responseGraph_summable (F : X ≃ₜ X) {ρ M : ℝ} (hρ₀ : 0≤ρ) (hρ₁ : ρ<1)
    (h : X→ℝ) (hM : ∀ x, |h x|≤M) (x : X) :
    Summable (fun n : ℕ => ρ^n*h ((F.symm^[n+1]) x)) := by
  apply Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hρ₀ hρ₁).mul_right M)
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hρ₀ _)]
  exact mul_le_mul_of_nonneg_left (hM _) (pow_nonneg hρ₀ _)

theorem responseGraph_continuous (F : X ≃ₜ X) {ρ M : ℝ} (hρ₀ : 0≤ρ) (hρ₁ : ρ<1)
    {h : X→ℝ} (hh : Continuous h) (hM : ∀ x, |h x|≤M) :
    Continuous (responseGraph F ρ h) := by
  apply continuous_tsum (fun n => continuous_const.mul (hh.comp (F.symm.continuous.iterate _)))
    ((summable_geometric_of_lt_one hρ₀ hρ₁).mul_right M)
  intro n x
  change ‖ρ^n*h ((F.symm^[n+1]) x)‖≤ρ^n*M
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hρ₀ _)]
  exact mul_le_mul_of_nonneg_left (hM _) (pow_nonneg hρ₀ _)

/-- The discounted past is an invariant response graph. -/
theorem responseGraph_equation (F : X ≃ₜ X) {ρ M : ℝ} (hρ₀ : 0≤ρ) (hρ₁ : ρ<1)
    (h : X→ℝ) (hM : ∀ x, |h x|≤M) (x : X) :
    responseGraph F ρ h (F x)=ρ*responseGraph F ρ h x+h x := by
  have hF (n : ℕ) : (F.symm^[n+1]) (F x)=(F.symm^[n]) x := by
    rw [Function.iterate_succ_apply,F.symm_apply_apply]
  have hstep (n : ℕ) :
      ρ^(n+1)*h ((F.symm^[n+1+1]) (F x))=
        ρ*(ρ^n*h ((F.symm^[n+1]) x)) := by
    rw [hF (n+1),pow_succ']
    ring
  unfold responseGraph
  have hsum := (responseGraph_summable F hρ₀ hρ₁ h hM (F x)).sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one] at hsum
  simp only [pow_zero,one_mul,hF 0,Function.iterate_zero_apply] at hsum
  simp only [hstep,tsum_mul_left] at hsum
  rw [← hsum,add_comm]

def responseMap (F : X→X) (ρ : ℝ) (h : X→ℝ) (p : X×ℝ) : X×ℝ :=
  (F p.1,ρ*p.2+h p.1)

omit [MetricSpace X] in
@[simp] theorem responseMap_iterate_base (F : X→X) (ρ : ℝ) (h : X→ℝ)
    (p : X×ℝ) (n : ℕ) : ((responseMap F ρ h)^[n] p).1=(F^[n]) p.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',responseMap]
    simp only [ih]

/-- Exact transverse contraction, including for points not on the
graph. -/
theorem response_defect_iterate (F : X ≃ₜ X) {ρ M : ℝ} (hρ₀ : 0≤ρ) (hρ₁ : ρ<1)
    (h : X→ℝ) (hM : ∀ x, |h x|≤M) (p : X×ℝ) (n : ℕ) :
    ((responseMap F ρ h)^[n] p).2-responseGraph F ρ h (((responseMap F ρ h)^[n] p).1)=
      ρ^n*(p.2-responseGraph F ρ h p.1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',responseMap,responseGraph_equation F hρ₀ hρ₁ h hM]
    change
      ρ*((responseMap F ρ h)^[n] p).2+h (((responseMap F ρ h)^[n] p).1) -
        (ρ*responseGraph F ρ h (((responseMap F ρ h)^[n] p).1)+h (((responseMap F ρ h)^[n] p).1))=_
    rw [show ∀ a b c : ℝ, ρ*a+c-(ρ*b+c)=ρ*(a-b) from fun a b c => by ring]
    rw [ih,pow_succ']
    ring

theorem response_defect_tendsto_zero (F : X ≃ₜ X) {ρ M : ℝ} (hρ₀ : 0≤ρ) (hρ₁ : ρ<1)
    (h : X→ℝ) (hM : ∀ x, |h x|≤M) (p : X×ℝ) :
    Tendsto (fun n => ((responseMap F ρ h)^[n] p).2-
      responseGraph F ρ h (((responseMap F ρ h)^[n] p).1)) atTop (𝓝 0) := by
  simp only [response_defect_iterate F hρ₀ hρ₁ h hM p]
  have hp := tendsto_pow_atTop_nhds_zero_of_abs_lt_one
    (show |ρ|<1 by rw [abs_of_nonneg hρ₀]; exact hρ₁)
  simpa only [zero_mul] using hp.mul_const (p.2-responseGraph F ρ h p.1)

theorem unique_bounded_graph (F : X ≃ₜ X) {ρ M N : ℝ} (hρ₀ : 0≤ρ) (hρ₁ : ρ<1)
    (h ψ : X→ℝ) (hM : ∀ x, |h x|≤M) (hN : ∀ x, |ψ x|≤N)
    (hψ : ∀ x, ψ (F x)=ρ*ψ x+h x) (x : X) :
    ψ x=responseGraph F ρ h x := by
  have hG : ∀ z, |responseGraph F ρ h z|≤M*(1-ρ)⁻¹ := by
    intro z
    have hu := ((summable_geometric_of_lt_one hρ₀ hρ₁).mul_left M).hasSum
    rw [tsum_mul_left,tsum_geometric_of_lt_one hρ₀ hρ₁] at hu
    rw [← Real.norm_eq_abs]
    exact tsum_of_norm_bounded hu (fun n => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hρ₀ _),mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM _) (pow_nonneg hρ₀ _))
  have hstep (z : X) :
      ψ z-responseGraph F ρ h z =
        ρ*(ψ (F.symm z)-responseGraph F ρ h (F.symm z)) := by
    have hu := hψ (F.symm z)
    have hv := responseGraph_equation F hρ₀ hρ₁ h hM (F.symm z)
    rw [F.apply_symm_apply] at hu hv
    linarith only [hu,hv]
  have hiter (n : ℕ) : ψ x-responseGraph F ρ h x =
      ρ^n*(ψ ((F.symm^[n]) x)-responseGraph F ρ h ((F.symm^[n]) x)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',pow_succ,mul_assoc,← hstep,← ih]
  have hbound (n : ℕ) : |ψ x-responseGraph F ρ h x|≤ρ^n*(N+M*(1-ρ)⁻¹) := by
    rw [hiter,abs_mul,abs_of_nonneg (pow_nonneg hρ₀ _)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hN _) (hG _)))
      (pow_nonneg hρ₀ _)
  have hlim := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      (show |ρ|<1 by rwa [abs_of_nonneg hρ₀])).mul_const (N+M*(1-ρ)⁻¹)
  rw [zero_mul] at hlim
  have hh := ge_of_tendsto hlim (Eventually.of_forall hbound)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hh (abs_nonneg _)))

#print axioms responseGraph_equation
#print axioms response_defect_tendsto_zero
#print axioms unique_bounded_graph

end AutonomousStrange
