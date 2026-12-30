import Witness.LanfordNonlinearOrbitComparison

namespace FeigenbaumTangency
open Set Function Filter
open scoped Topology
noncomputable section

private theorem linear_iterate_initial_error {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : X→L[ℝ] X) {lam P : ℝ} (hlam : 0≤lam) (hPp : 0≤P)
    (hP : ∀ x : X, ∀ n : ℕ, ‖(A^[n]) x‖≤P*lam^n*‖x‖)
    (y x z : X) (c E E' : ℝ) (k : ℕ)
    (hY : ‖y-(A^[k]) x‖≤E) (hX : ‖x-c • z‖≤E') :
    ‖y-c • (A^[k]) z‖≤E+P*lam^k*E' := by
  have hL (j : ℕ) : (A^[j]) (x-c • z)=(A^[j]) x-c • (A^[j]) z := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [iterate_succ_apply',ih,iterate_succ_apply',iterate_succ_apply',map_sub,map_smul]
  have he : y-c • (A^[k]) z=(y-(A^[k]) x)+(A^[k]) (x-c • z) := by
    rw [hL]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add hY ((hP _ k).trans
    (mul_le_mul_of_nonneg_left hX (mul_nonneg hPp (pow_nonneg hlam _)))))

/-- Uniform weak comparison with the linearized quadratic initial condition,
on the actual scaled orbit, through every depth up to n. -/
theorem LanfordBranchSetup.signed_scaled_weak_quadratic_comparison
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U v b : ℝ→ℝ} {a q : ℝ} {Φ : ℝ→ℝ→ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (HB : LanfordCoefficientEnclosure u ν)
    (hFix : EqOn (normalizedRealReturn F) F (Icc (-1:ℝ) 1))
    (D : AnalyticQuadraticConjugateData F v b Φ)
    {lam P : ℝ} (hLam : 1<lam) (hP₀ : 1≤P)
    (hP : ∀ x : CompletedOldRealJets 3, ∀ k : ℕ,
      ‖((B.realJetLinearReturn 3)^[k]) x‖≤P*lam^k*‖x‖) :
    let G := oddQuadraticConjugate F v Φ
    ∃ β>0, ∃ C≥0, ∃ M≥0, ∃ h : oldSmoothEvenDirections,
      EqOn h.val (normalizedMapTangent F (familySecondTimeJet G)) (Icc (-1:ℝ) 1) ∧
      ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ|≤β →
        let t := τ*((Real.sqrt lam)⁻¹)^n
        ∃ w : ℕ → oldSmoothEvenDirections, ∀ k≤n,
          EqOn (finiteNormalizedTimeReturn G k t) (F+(w k).val) (Icc (-1:ℝ) 1) ∧
          ‖oldRealJetDense 3 (w k)-(t^2/2) •
            ((B.realJetLinearReturn 3)^[k]) (oldRealJetDense 3 h)‖≤C*(lam^k)^2*t^4+M*lam^k*|t|^3 := by
  let G := oddQuadraticConjugate F v Φ
  obtain ⟨α,hα,D₀,hD₀,hOrb⟩ := B.signed_family_stays_local_at_scaled_time HB hFix D hLam hP₀ hP
  have hPp : 0≤P := by linarith only [hP₀]
  obtain ⟨ε,hε,C,hC,hCmp⟩ := B.real_return_prefix_weak_comparison hFix hLam hPp hD₀ hP
  obtain ⟨Z,h,M,_,_,_,_,hM,hZE,hJet,hTaylor⟩ := B.signed_family_completed_time_curve D 3
  have hD₁ : 0<D₀+1 := by linarith only [hD₀]
  let β := min α (min 1 (Real.sqrt (ε/(D₀+1))))
  have hβ : 0<β := lt_min hα (lt_min zero_lt_one (Real.sqrt_pos.2 (div_pos hε hD₁)))
  let r := (Real.sqrt lam)⁻¹
  have hlam : 0<lam := by linarith only [hLam]
  have hS : 1<Real.sqrt lam := by
    nlinarith only [Real.sq_sqrt hlam.le,Real.sqrt_nonneg lam,hLam]
  have hr0 : 0<r := inv_pos.mpr (zero_lt_one.trans hS)
  have hr1 : r<1 := (inv_lt_one₀ (zero_lt_one.trans hS)).2 hS
  have hrT : Tendsto (fun n : ℕ => r^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_of_pos hr0])
  obtain ⟨δ,hδ,hδEq⟩ := Metric.mem_nhds_iff.mp hZE
  have hUnit : lam*r^2=1 := by
    dsimp only [r]
    rw [inv_pow,Real.sq_sqrt hlam.le,mul_inv_cancel₀ hlam.ne']
  have hScale (n : ℕ) : lam^n*(r^n)^2=1 := by
    rw [pow_right_comm r n 2,←mul_pow,hUnit,one_pow]
  refine ⟨β,hβ,C,hC,P*M,mul_nonneg hPp hM,h,hJet,?_⟩
  filter_upwards [hOrb,hrT.eventually (gt_mem_nhds (lt_min hδ zero_lt_one))] with n hn ht₀
  intro τ hτ
  let t := τ*r^n
  have ht : |t|≤r^n := by
    change |τ*r^n|≤_
    rw [abs_mul,abs_of_nonneg (pow_nonneg hr0.le _)]
    exact mul_le_of_le_one_left (pow_nonneg hr0.le _) (hτ.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have htd : t∈Metric.ball 0 δ := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs]
    exact ht.trans_lt (ht₀.trans_le (min_le_left _ _))
  have ht1 : |t|≤1 := ht.trans (ht₀.le.trans (min_le_right _ _))
  obtain ⟨w,hw⟩ := hn τ (hτ.trans (min_le_left _ _))
  have hτ₂ : τ^2≤ε/(D₀+1) := by
    rw [←sq_abs τ,←Real.sq_sqrt (div_nonneg hε.le hD₁.le)]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (hτ.trans ((min_le_right _ _).trans (min_le_right _ _))) 2
  have hLocal (k : ℕ) (hk : k<n) : oldDirectionJetNorm 4 (w k)≤ε := by
    apply (hw k hk.le).2.1.trans
    have he : D₀*lam^n*t^2=D₀*τ^2 := by
      dsimp only [t]
      calc
        _ = D₀*τ^2*(lam^n*(r^n)^2) := by ring
        _ = _ := by rw [hScale,mul_one]
    calc
      _ ≤ D₀*lam^n*t^2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_right_mono₀ hLam.le hk.le) hD₀) (sq_nonneg _)
      _ = _ := he
      _ ≤ (D₀+1)*τ^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ (D₀+1)*(ε/(D₀+1)) := mul_le_mul_of_nonneg_left hτ₂ hD₁.le
      _ = _ := by rw [mul_comm,div_mul_cancel₀ _ hD₁.ne']
  have hR := hCmp (normalizeCriticalValue (G t)) w t n
    (fun k hk => ⟨(hw k hk).1,(hw k hk).2.1⟩) hLocal
  obtain ⟨f,hf,hEq⟩ := hδEq htd
  have hW0 : EqOn (w 0).val f.val (Icc (-1:ℝ) 1) := by
    intro x hx
    have h₀ := (hw 0 (Nat.zero_le n)).1 hx
    change normalizeCriticalValue (G t) x=F x+(w 0).val x at h₀
    linarith only [hEq hx,h₀]
  have hInit : ‖oldRealJetDense 3 (w 0)-(t^2/2) • oldRealJetDense 3 h‖≤M*|t|^3 := by
    rw [oldRealJetDense_eq_of_eqOn 3 (w 0) f hW0,←hf]
    exact hTaylor t ht1
  refine ⟨w,fun k hk => ⟨(hw k hk).1,?_⟩⟩
  have hTotal := @linear_iterate_initial_error (CompletedOldRealJets 3)
    (completedOldRealJetSubmodule 3).normedAddCommGroup (completedOldRealJets_normedSpace 3)
    (B.realJetLinearReturn 3) lam P hlam.le hPp hP (oldRealJetDense 3 (w k)) (oldRealJetDense 3 (w 0))
    (oldRealJetDense 3 h) (t^2/2) (C*(lam^k)^2*t^4) (M*|t|^3) k (hR k hk) hInit
  refine hTotal.trans_eq ?_
  ring

#print axioms LanfordBranchSetup.signed_scaled_weak_quadratic_comparison
end
end FeigenbaumTangency
