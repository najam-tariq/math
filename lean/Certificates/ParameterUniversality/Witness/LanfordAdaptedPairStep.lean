import Witness.LanfordRealReturnSecants
import Witness.LanfordFourthJetSecant
import Witness.LanfordAdaptedJetGrowth

namespace FeigenbaumTangency
open Set Function
noncomputable section

/-- Combine the actual paired strong and weak bounds in an adapted
gauge. This is a local estimate on two maps, not just on their
separate distances from the fixed point. -/
theorem LanfordBranchSetup.real_adapted_nonlinear_pair_step
    {u : ℝ} {ν : ℕ → ℝ} {F ψ W U : ℝ → ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (HB : LanfordCoefficientEnclosure u ν)
    {lam P J : ℝ} (hLam : 1<lam) (hP₀ : 1 ≤ P) (hJ : 0 ≤ J)
    (hP : ∀ x : CompletedOldRealJets 3, ∀ n : ℕ,
      ‖((B.realJetLinearReturn 3)^[n]) x‖ ≤ P*lam^n*‖x‖) :
    ∃ ε>0, ∃ μ>0, ∃ K≥0, ∃ size : oldSmoothEvenDirections → ℝ,
      (∀ h, μ*oldDirectionJetNorm 4 h ≤ size h ∧ size h ≤ P*oldDirectionJetNorm 4 h) ∧
      (∀ h h', EqOn h.val h'.val (Icc (-1:ℝ) 1) → size h=size h') ∧
      ∀ (h₁ h₂ d : oldSmoothEvenDirections) (E : ℝ),
        E∈Icc (0:ℝ) ε →
        oldDirectionJetNorm 4 h₁ ≤ E → oldDirectionJetNorm 4 h₂ ≤ E →
        (∀ x∈Icc (-1:ℝ) 1, |iteratedDeriv 5 (F+h₁.val) x| ≤ J) →
        d.val=normalizedRealReturn (F+h₂.val)-normalizedRealReturn (F+h₁.val) →
        size d ≤ lam*size (h₂-h₁)+K*E*size (h₂-h₁) := by
  obtain ⟨ε,hε,Q,hQ,hWeak⟩ := B.real_return_two_input_weak_jet_estimate
  obtain ⟨C,hC,hStrong⟩ := B.real_nonlinear_top_fourth_secant_bound HB hJ
  let μ := min 1 ((lam-7/10)/(C+1))
  let A := B.realJetLinearReturn 3
  let G := fun h : oldSmoothEvenDirections => iterateGrowthGauge A lam (oldRealJetDense 3 h)
  let S := oldDirectionJetNorm 4
  let size := fun h => max (G h) (μ*S h)
  let K := P*Q/μ
  have hlam : 0<lam := by linarith only [hLam]
  have hPp : 0 ≤ P := zero_le_one.trans hP₀
  have hgap : 0<lam-(7:ℝ)/10 := by linarith only [hLam]
  have hCp : 0<C+1 := by linarith only [hC]
  have hμ : 0<μ := lt_min (by norm_num) (div_pos hgap hCp)
  have hμ₁ : μ ≤ 1 := min_le_left _ _
  have hμC : (7:ℝ)/10+μ*C ≤ lam := by
    have h := (le_div_iff₀ hCp).1 (min_le_right 1 ((lam-7/10)/(C+1)))
    linarith only [h,hμ.le]
  have hK : 0 ≤ K := div_nonneg (mul_nonneg hPp hQ) hμ.le
  have hGauge (h : oldSmoothEvenDirections) :
      oldDirectionJetNorm 3 h ≤ G h ∧ G h ≤ P*oldDirectionJetNorm 3 h :=
    @iterateGrowthGauge_norm_bounds (CompletedOldRealJets 3)
      (completedOldRealJetSubmodule 3).normedAddCommGroup A lam P hlam hP (oldRealJetDense 3 h)
  have hSize (h : oldSmoothEvenDirections) : μ*S h ≤ size h ∧ size h ≤ P*S h := by
    refine ⟨le_max_right _ _,max_le ?_ ?_⟩
    · exact (hGauge h).2.trans (mul_le_mul_of_nonneg_left
        (oldDirectionJetNorm_mono (by decide : 3 ≤ 4) h) hPp)
    · exact mul_le_mul_of_nonneg_right (hμ₁.trans hP₀) (oldDirectionJetNorm_nonneg 4 h)
  have hSizeEq (h h' : oldSmoothEvenDirections) (he : EqOn h.val h'.val (Icc (-1:ℝ) 1)) :
      size h=size h' := by
    dsimp only [size,G,S,oldDirectionJetNorm]
    rw [oldRealJetDense_eq_of_eqOn 3 h h' he,oldRealJetDense_eq_of_eqOn 4 h h' he]
  refine ⟨min ε (1/100),lt_min hε (by norm_num),μ,hμ,K,hK,size,hSize,hSizeEq,?_⟩
  intro h₁ h₂ d E hE h₁E h₂E h5 hd
  let w := h₂-h₁
  have hW := hWeak h₁ h₂ d E ⟨hE.1,hE.2.trans (min_le_left _ _)⟩ h₁E h₂E hd
  have hE' := hE.2.trans (min_le_right _ _)
  have hT : S d ≤ max (oldDirectionJetNorm 3 d) ((7:ℝ)/10*S w+C*oldDirectionJetNorm 3 w) := by
    apply (oldRealFullJet_norm_iff 4 d.val d.property.1
      ((oldDirectionJetNorm_nonneg 3 d).trans (le_max_left _ _))).2
    intro j hj x hx
    by_cases hj' : j ≤ 3
    · exact (oldDirectionJetNorm_bound 3 d j hj' x hx).trans (le_max_left _ _)
    · have h : j=4 := by omega
      rw [h,hd]
      exact (hStrong h₁ h₂ (h₁E.trans hE') (h₂E.trans hE') h5 x hx).trans
        (le_max_right _ _)
  have hSμ : S w ≤ size w/μ := (le_div_iff₀ hμ).2 (by rw [mul_comm]; exact (hSize w).1)
  have hErr : P*(Q*E*S w) ≤ K*E*size w := by
    calc
      _ ≤ P*(Q*E*(size w/μ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSμ (mul_nonneg hQ hE.1)) hPp
      _ = _ := by dsimp only [K]; ring
  have hGw : G d ≤ lam*size w+K*E*size w := by
    have h := @iterateGrowthGauge_step (CompletedOldRealJets 3)
      (completedOldRealJetSubmodule 3).normedAddCommGroup (completedOldRealJets_normedSpace 3)
      A lam P hlam hP (oldRealJetDense 3 w) (oldRealJetDense 3 d)
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hlam.le)
      ((mul_le_mul_of_nonneg_left hW hPp).trans hErr))
  have hSize0 : 0 ≤ size w := (mul_nonneg hμ.le (oldDirectionJetNorm_nonneg _ _)).trans (hSize w).1
  have hST : μ*S d ≤ lam*size w+K*E*size w := by
    have hh := mul_le_mul_of_nonneg_left hT hμ.le
    rw [mul_max_of_nonneg _ _ hμ.le] at hh
    refine hh.trans (max_le ?_ ?_)
    · exact ((mul_le_of_le_one_left (oldDirectionJetNorm_nonneg _ _) hμ₁).trans (hGauge d).1).trans hGw
    · calc
        _ = (7:ℝ)/10*(μ*S w)+(μ*C)*oldDirectionJetNorm 3 w := by ring
        _ ≤ (7:ℝ)/10*size w+(μ*C)*size w :=
          add_le_add (mul_le_mul_of_nonneg_left (hSize w).1 (by norm_num))
            (mul_le_mul_of_nonneg_left ((hGauge w).1.trans (le_max_left _ _)) (mul_nonneg hμ.le hC))
        _ = ((7:ℝ)/10+μ*C)*size w := by ring
        _ ≤ lam*size w := mul_le_mul_of_nonneg_right hμC hSize0
        _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (mul_nonneg hK hE.1) hSize0)
  exact max_le hGw hST

#print axioms LanfordBranchSetup.real_adapted_nonlinear_pair_step

end
end FeigenbaumTangency
