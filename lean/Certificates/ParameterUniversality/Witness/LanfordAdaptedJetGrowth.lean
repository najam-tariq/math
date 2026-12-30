import Witness.LanfordThirdJetPowerGrowth

namespace FeigenbaumTangency
open Set Function
noncomputable section

/-- The norm adapted to an upper power rate, as a scalar gauge on the
existing normed space. Its value is the least orbit envelope at that rate. -/
def iterateGrowthGauge {X : Type*} [Norm X] (T : X→X) (lam : ℝ) (x : X) : ℝ :=
  sSup (Set.range (fun n : ℕ => ‖(T^[n]) x‖/lam^n))

private theorem iterateGrowthGauge_nonempty {X : Type*} [Norm X] (T : X→X) (lam : ℝ) (x : X) :
    (Set.range (fun n : ℕ => ‖(T^[n]) x‖/lam^n)).Nonempty :=
  Set.range_nonempty _

theorem iterateGrowthGauge_norm_bounds {X : Type*} [NormedAddCommGroup X]
    (T : X→X) {lam C : ℝ} (hLam : 0<lam)
    (hP : ∀ x : X, ∀ n : ℕ, ‖(T^[n]) x‖≤C*lam^n*‖x‖) (x : X) :
    ‖x‖≤ iterateGrowthGauge T lam x ∧ iterateGrowthGauge T lam x≤C*‖x‖ := by
  have hb (n : ℕ) : ‖(T^[n]) x‖/lam^n≤C*‖x‖ := by
    apply (div_le_iff₀ (pow_pos hLam _)).2
    simpa only [mul_right_comm] using hP x n
  have hBdd : BddAbove (Set.range (fun n : ℕ => ‖(T^[n]) x‖/lam^n)) :=
    ⟨C*‖x‖,by rintro _ ⟨n,rfl⟩; exact hb n⟩
  exact ⟨by
    simpa only [iterate_zero_apply,pow_zero,div_one] using le_csSup hBdd (mem_range_self (0:ℕ)),
    csSup_le (iterateGrowthGauge_nonempty T lam x) (by rintro _ ⟨n,rfl⟩; exact hb n)⟩

theorem iterateGrowthGauge_iterate_le {X : Type*} [NormedAddCommGroup X]
    (T : X→X) {lam C : ℝ} (hLam : 0<lam)
    (hP : ∀ x : X, ∀ n : ℕ, ‖(T^[n]) x‖≤C*lam^n*‖x‖) (x : X) (n : ℕ) :
    ‖(T^[n]) x‖/lam^n≤ iterateGrowthGauge T lam x := by
  apply le_csSup _ (mem_range_self n)
  refine ⟨C*‖x‖,?_⟩
  rintro _ ⟨k,rfl⟩
  apply (div_le_iff₀ (pow_pos hLam _)).2
  simpa only [mul_right_comm] using hP x k

/-- The one-step growth in the adapted norm is exactly bounded by the target
rate, with a quadratic error measured in the original norm. -/
theorem iterateGrowthGauge_step {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X→L[ℝ] X) {lam C : ℝ} (hLam : 0<lam)
    (hP : ∀ x : X, ∀ n : ℕ, ‖(T^[n]) x‖≤C*lam^n*‖x‖) (x y : X) :
    iterateGrowthGauge T lam y ≤ lam*iterateGrowthGauge T lam x+C*‖y-T x‖ := by
  have hAdd (n : ℕ) (f g : X) : (T^[n]) (f+g)=(T^[n]) f+(T^[n]) g := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',ih,iterate_succ_apply',iterate_succ_apply',map_add]
  apply csSup_le (iterateGrowthGauge_nonempty T lam y)
  rintro _ ⟨n,rfl⟩
  have hSplit : (T^[n]) y=(T^[n+1]) x+(T^[n]) (y-T x) := by
    rw [iterate_succ_apply,←hAdd,show T x+(y-T x)=y by abel]
  have hHigh : ‖(T^[n+1]) x‖/lam^n ≤ lam*iterateGrowthGauge T lam x := by
    apply (div_le_iff₀ (pow_pos hLam _)).2
    have h := (div_le_iff₀ (pow_pos hLam (n+1))).1 (iterateGrowthGauge_iterate_le T hLam hP x (n+1))
    rw [pow_succ] at h
    exact h.trans_eq (by ring)
  have hLow : ‖(T^[n]) (y-T x)‖/lam^n≤C*‖y-T x‖ := by
    apply (div_le_iff₀ (pow_pos hLam _)).2
    simpa only [mul_right_comm] using hP (y-T x) n
  change ‖(T^[n]) y‖/lam^n ≤ _
  rw [hSplit]
  exact ((div_le_div_of_nonneg_right (norm_add_le _ _) (pow_nonneg hLam.le n)).trans_eq
    (add_div _ _ _)).trans (add_le_add hHigh hLow)

/-- Combine exact weak linear growth and the strong recurrence into one
scalar estimate for the actual nonlinear return. -/
theorem LanfordBranchSetup.real_adapted_nonlinear_jet_step
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (HB : LanfordCoefficientEnclosure u ν)
    {lam P : ℝ} (hLam : 1<lam) (hP₀ : 1≤P)
    (hP : ∀ x : CompletedOldRealJets 3, ∀ n : ℕ,
      ‖((B.realJetLinearReturn 3)^[n]) x‖≤P*lam^n*‖x‖) :
    ∃ ε>0, ∃ μ>0, ∃ K≥0, ∃ size : oldSmoothEvenDirections → ℝ,
      (∀ h, μ*oldDirectionJetNorm 4 h≤ size h ∧ size h≤P*oldDirectionJetNorm 4 h) ∧
      ∀ h, size h≤μ*ε →
        MapsTo (F+h.val) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1) ∧
        ∃ d : oldSmoothEvenDirections,
          d.val=normalizedRealReturn (F+h.val)-normalizedRealReturn F ∧
          size d≤lam*size h+K*(size h)^2 := by
  obtain ⟨ε,hε,C,hC,Q,hQ,hStep⟩ := B.real_nonlinear_strong_weak_step HB
  let μ := min 1 ((lam-7/10)/(C+1))
  let A := B.realJetLinearReturn 3
  let G := fun h : oldSmoothEvenDirections => iterateGrowthGauge A lam (oldRealJetDense 3 h)
  let S := oldDirectionJetNorm 4
  let size := fun h => max (G h) (μ*S h)
  let K := P*Q/μ^2
  have hlam : 0<lam := by linarith only [hLam]
  have hPp : 0≤P := by linarith only [hP₀]
  have hgap : 0<lam-(7:ℝ)/10 := by linarith only [hLam]
  have hCp : 0<C+1 := by linarith only [hC]
  have hμ : 0<μ := lt_min (by norm_num) (div_pos hgap hCp)
  have hμ₁ : μ≤1 := min_le_left _ _
  have hμC : (7:ℝ)/10+μ*C≤lam := by
    have h := (le_div_iff₀ hCp).1 (min_le_right 1 ((lam-7/10)/(C+1)))
    linarith only [h,hμ.le]
  have hK : 0≤K := by dsimp [K]; positivity
  have hGauge (h : oldSmoothEvenDirections) :
      oldDirectionJetNorm 3 h≤G h ∧ G h≤P*oldDirectionJetNorm 3 h :=
    @iterateGrowthGauge_norm_bounds (CompletedOldRealJets 3)
      (completedOldRealJetSubmodule 3).normedAddCommGroup A lam P hlam hP (oldRealJetDense 3 h)
  have hSize (h : oldSmoothEvenDirections) : μ*S h≤ size h ∧ size h≤P*S h := by
    refine ⟨le_max_right _ _,max_le ?_ ?_⟩
    · exact (hGauge h).2.trans (mul_le_mul_of_nonneg_left
        (oldDirectionJetNorm_mono (by decide : 3≤4) h) hPp)
    · exact mul_le_mul_of_nonneg_right (hμ₁.trans hP₀) (oldDirectionJetNorm_nonneg 4 h)
  refine ⟨ε,hε,μ,hμ,K,hK,size,hSize,fun h hh => ?_⟩
  have hS : S h≤ε := le_of_mul_le_mul_left ((hSize h).1.trans hh) hμ
  have hM : 0≤ size h := (mul_nonneg hμ.le (oldDirectionJetNorm_nonneg _ _)).trans (hSize h).1
  obtain ⟨hMap,d,hd,hWeak,hStrong⟩ := hStep h hS
  have hSμ : S h≤ size h/μ := (le_div_iff₀ hμ).2 (by
    rw [mul_comm]; exact (hSize h).1)
  have hE : P*(Q*(S h)^2)≤K*(size h)^2 := by
    calc
      _ ≤ P*(Q*(size h/μ)^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (oldDirectionJetNorm_nonneg 4 h) hSμ 2) hQ) hPp
      _ = _ := by dsimp [K]; rw [div_pow]; ring
  have hGw : G d≤lam*size h+K*(size h)^2 := by
    have hW := @iterateGrowthGauge_step (CompletedOldRealJets 3)
      (completedOldRealJetSubmodule 3).normedAddCommGroup (completedOldRealJets_normedSpace 3)
      A lam P hlam hP (oldRealJetDense 3 h) (oldRealJetDense 3 d)
    exact hW.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hlam.le)
      ((mul_le_mul_of_nonneg_left hWeak hPp).trans hE))
  have hWn : 0≤oldDirectionJetNorm 3 d := oldDirectionJetNorm_nonneg _ _
  have hS' : μ*S d≤lam*size h+K*(size h)^2 := by
    have hh' := mul_le_mul_of_nonneg_left hStrong hμ.le
    rw [mul_max_of_nonneg _ _ hμ.le] at hh'
    refine hh'.trans (max_le ?_ ?_)
    · exact ((mul_le_of_le_one_left hWn hμ₁).trans (hGauge d).1).trans hGw
    · calc
        _ = (7:ℝ)/10*(μ*S h)+(μ*C)*oldDirectionJetNorm 3 h := by ring
        _ ≤ (7:ℝ)/10*size h+(μ*C)*size h :=
          add_le_add (mul_le_mul_of_nonneg_left (hSize h).1 (by norm_num))
            (mul_le_mul_of_nonneg_left ((hGauge h).1.trans (le_max_left _ _)) (mul_nonneg hμ.le hC))
        _ = ((7:ℝ)/10+μ*C)*size h := by ring
        _ ≤ lam*size h := mul_le_mul_of_nonneg_right hμC hM
        _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hK (sq_nonneg _))
  exact ⟨hMap,d,hd,max_le hGw hS'⟩

#print axioms iterateGrowthGauge_norm_bounds
#print axioms iterateGrowthGauge_step
#print axioms LanfordBranchSetup.real_adapted_nonlinear_jet_step
end
end FeigenbaumTangency
