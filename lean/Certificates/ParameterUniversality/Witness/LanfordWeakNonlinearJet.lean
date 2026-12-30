import Witness.LanfordNonlinearReturnRemainder

namespace FeigenbaumTangency
open Set Function Filter
open scoped Topology
noncomputable section

private theorem normalizedRealReturn_smooth_of_smooth {F : ℝ→ℝ}
    (hF : ContDiff ℝ shapeSmoothOrder F) :
    ContDiff ℝ shapeSmoothOrder (normalizedRealReturn F) :=
  (hF.comp (hF.comp (contDiff_const.mul contDiff_id))).div_const _

private theorem normalizedRealReturn_tip_of_ne {F : ℝ→ℝ}
    (hF : F 0=1) (hF₁ : F 1≠0) :
    normalizedRealReturn F 0=1 := by
  unfold normalizedRealReturn
  rw [mul_zero,hF,div_self hF₁]

/-- The fourth-jet input norm controls the quadratic error of the actual
nonlinear return in the completed third-jet norm, on the certified branch. -/
theorem LanfordBranchSetup.real_nonlinear_return_weak_jet_error
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) :
    ∃ ε>0, ∃ K≥0, ∀ h : oldSmoothEvenDirections,
      ‖oldRealJetDense 4 h‖≤ε →
      MapsTo (F+h.val) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1) ∧
      ∃ d : oldSmoothEvenDirections,
        d.val=normalizedRealReturn (F+h.val)-normalizedRealReturn F ∧
        ‖oldRealJetDense 3 d-B.realJetLinearReturn 3 (oldRealJetDense 3 h)‖ ≤
          K*‖oldRealJetDense 4 h‖^2 := by
  obtain ⟨r,hr,K,hK,hR⟩ := B.real_return_quadratic_remainder 3
  refine ⟨min r (1/10),lt_min hr (by norm_num),K,hK,fun h hn => ?_⟩
  let E := ‖oldRealJetDense 4 h‖
  have hE0 : 0≤E := norm_nonneg _
  have hEa : E≤(1:ℝ)/10 := hn.trans (min_le_right _ _)
  have hEr : E≤r := hn.trans (min_le_left _ _)
  have hj : FiniteJetBound 4 h.val (Icc (-1:ℝ) 1) E :=
    (oldRealFullJet_norm_iff 4 h.val h.property.1 hE0).1 le_rfl
  have hGm := B.small_even_perturbation_maps_old h ⟨hE0,hEa⟩
    (hj.weaken (by decide : 2≤4) le_rfl)
  let G := F+h.val
  have hG := B.branch.smoothF.add h.property.1
  have hGe : Function.Even G := fun x => by
    simp only [G,Pi.add_apply,B.chart.evenF x,h.property.2.1 x]
  have hG₀ : G 0=1 := by
    change F 0+h.val 0=1
    rw [B.branch.critical_value,h.property.2.2,add_zero]
  have hG₁neg : G 1<0 := by
    have hh1 : |h.val 1|≤E := by
      simpa only [iteratedDeriv_zero] using hj 0 (by norm_num) 1 (by norm_num)
    change F 1+h.val 1<0
    rw [B.branch.right_endpoint]
    linarith only [B.scale_interval.1,(abs_le.mp hh1).2,hEa]
  let d : oldSmoothEvenDirections :=
    ⟨normalizedRealReturn G-normalizedRealReturn F,
      (normalizedRealReturn_smooth_of_smooth hG).sub
        (normalizedRealReturn_smooth_of_smooth B.branch.smoothF),
      fun x => by
        simp only [Pi.sub_apply,normalizedRealReturn_even hGe x,normalizedRealReturn_even B.chart.evenF x],
      by
        change normalizedRealReturn G 0-normalizedRealReturn F 0=0
        rw [normalizedRealReturn_tip_of_ne hG₀ hG₁neg.ne,
          normalizedRealReturn_tip_of_ne B.branch.critical_value B.real_scale_ne_zero,sub_self]⟩
  refine ⟨hGm,d,rfl,?_⟩
  let z := normalizedRealTangentOnDirections B.branch.smoothF B.chart.evenF
    B.branch.critical_value B.real_scale_ne_zero h
  rw [B.realJetLinearReturn_dense]
  change ‖(oldRealFullJetLinear 3) d-(oldRealFullJetLinear 3) z‖≤K*E^2
  rw [← (oldRealFullJetLinear 3).map_sub]
  exact (oldRealFullJet_norm_iff 3 (d-z).val (d-z).property.1 (mul_nonneg hK (sq_nonneg E))).2
    (hR h E ⟨hE0,hEr⟩ hj)

theorem exists_lanford_fixed_branch_weak_nonlinear_remainder :
    ∃ p∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000), lanfordWeightedNewton p=p ∧
      ∃ F a ψ W U q, ∃ B : LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q,
        EqOn (normalizedRealReturn F) F (Icc (-1:ℝ) 1) ∧
        ∃ ε>0, ∃ K≥0, ∀ h : oldSmoothEvenDirections,
          ‖oldRealJetDense 4 h‖≤ε →
          MapsTo (F+h.val) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1) ∧
          ∃ d : oldSmoothEvenDirections,
            d.val=normalizedRealReturn (F+h.val)-normalizedRealReturn F ∧
            ‖oldRealJetDense 3 d-B.realJetLinearReturn 3 (oldRealJetDense 3 h)‖ ≤
              K*‖oldRealJetDense 4 h‖^2 := by
  obtain ⟨p,hp,hFix,F,a,ψ,W,U,q,B,hEq,_⟩ := exists_lanford_real_fixed_point_certified
  have hpO := lanford_certified_fixed_point_mem_open_ball (Metric.mem_closedBall.mpr hp) hFix
  exact ⟨p,hpO,hFix,F,a,ψ,W,U,q,B,B.normalized_return_fixed_of_equation hEq,
    B.real_nonlinear_return_weak_jet_error⟩

#print axioms LanfordBranchSetup.real_nonlinear_return_weak_jet_error
#print axioms exists_lanford_fixed_branch_weak_nonlinear_remainder
end
end FeigenbaumTangency
