import Witness.LanfordInverseSignedPhase

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

/-- One starting depth works for every allowed amplitude and every
backward itinerary with the same quadratic entrance budget. -/
theorem LanfordBranchSetup.signed_scaled_uniform_backward_itineraries
    {p : WienerCoeffs} {F ψ W U v b : ℝ→ℝ} {a q : ℝ} {Φ : ℝ→ℝ→ℝ}
    (B : LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q)
    (hp : p∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000))
    (hFix : EqOn (normalizedRealReturn F) F (Icc (-1:ℝ) 1))
    (D : AnalyticQuadraticConjugateData F v b Φ)
    (N : (ℝ→ℝ)→ₗ[ℝ] ℝ) (hN : FeigenbaumMapNormalData F (realFeigenbaumCantor F a) N 4)
    (L : CompletedOldRealJets 4→L[ℝ] ℝ) (v₄ : CompletedOldRealJets 4)
    {lam P d : ℝ} {e : WienerCoeffs}
    (hLam : 1 < lam) (hRate : 21 < lam^2) (hP₀ : 1 ≤ P)
    (hP : ∀ x : CompletedOldRealJets 3, ∀ k : ℕ,
      ‖((B.realJetLinearReturn 3)^[k]) x‖ ≤ P*lam^k*‖x‖)
    (hLv : L v₄=1) (hAv : B.realJetLinearReturn 4 v₄=lam • v₄)
    (hPow : ∃ C : ℝ, ∀ z : CompletedOldRealJets 4, L z=0 → ∀ n : ℕ,
      ‖((B.realJetLinearReturn 4)^[n]) z‖ ≤ C*((99:ℝ)/100)^n*‖z‖)
    (hAgree : ∀ h : oldSmoothEvenDirections, N h.val=L (oldRealJetDense 4 h))
    (hAlign : v₄=d • oldCoeffJetLinear e) :
    let G := oddQuadraticConjugate F v Φ
    let c := N (familySecondTimeJet G)*d/2
    ∃ β>0, ∀ Q ≥ 0, ∀ ε>0, ∀ᶠ n : ℕ in atTop,
      ∀ τ : ℝ, |τ| ≤ β → ∀ orbit : ℕ→WienerCoeffs,
      (∀ m, orbit m∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000)) →
      (∀ m, lanfordWeightedReturn (orbit (m+1))=orbit m) →
      (∀ m, ‖orbit m-p-((c*τ^2)/(lam^m)) • e‖ ≤ Q/(lam^2)^m) →
        let t := τ*((Real.sqrt lam)⁻¹)^n
        ∀ x∈Icc (-1:ℝ) 1, |finiteNormalizedTimeReturn G n t x-
          lanfordRealCoeffMap (orbit 0) x| ≤ ε := by
  have HB := lanford_enclosure_of_weighted_dist (Metric.mem_ball.mp hp).le
  obtain ⟨β₀,hβ₀,A,hA,hEnter⟩ := B.signed_entrance_of_quadratic_predecessor hp hFix D N hN L v₄
    hLam hP₀ hP hLv hAv hPow hAgree hAlign
  obtain ⟨β₁,hβ₁,hTransport⟩ := B.signed_scaled_quadratic_entrance_transport HB hFix D
    hLam hRate hP₀ hP
  refine ⟨min β₀ β₁,lt_min hβ₀ hβ₁,?_⟩
  intro Q hQ ε hε
  obtain ⟨m,hm⟩ := (hTransport (A+Q) (add_nonneg hA hQ) ε hε).exists
  filter_upwards [hm,hEnter m,eventually_ge_atTop m] with n hn hnE hNm
  intro τ hτ orbit hBall hStep hAsym t x hx
  let path := fun j : ℕ => orbit (m-j)
  have hPstep (j : ℕ) (hj : j < m) : lanfordWeightedReturn (path j)=path (j+1) := by
    change lanfordWeightedReturn (orbit (m-j))=orbit (m-(j+1))
    rw [show m-j=m-(j+1)+1 by omega,hStep]
  have he := hnE τ (hτ.trans (min_le_left _ _)) (orbit m) Q hQ (hAsym m)
  have hC := hn τ (hτ.trans (min_le_right _ _)) path (fun j _ => hBall _) hPstep
    (by simpa only [path,Nat.sub_zero] using he) x hx
  simpa only [path,Nat.sub_self] using hC

/-- The inverse phase provides a common quadratic budget for the
whole matched interval of scaled signed times. -/
theorem LanfordBranchSetup.signed_scaled_uniform_inverse_phase
    {p : WienerCoeffs} {F ψ W U v b : ℝ→ℝ} {a q : ℝ} {Φ : ℝ→ℝ→ℝ}
    (B : LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q)
    (hp : p∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000))
    (hFix : EqOn (normalizedRealReturn F) F (Icc (-1:ℝ) 1))
    (D : AnalyticQuadraticConjugateData F v b Φ)
    (N : (ℝ→ℝ)→ₗ[ℝ] ℝ) (hN : FeigenbaumMapNormalData F (realFeigenbaumCantor F a) N 4)
    (L : CompletedOldRealJets 4→L[ℝ] ℝ) (v₄ : CompletedOldRealJets 4)
    {lam P d : ℝ} {e : WienerCoeffs}
    (hLam : 1 < lam) (hRate : 21 < lam^2) (hP₀ : 1 ≤ P)
    (hP : ∀ x : CompletedOldRealJets 3, ∀ k : ℕ,
      ‖((B.realJetLinearReturn 3)^[k]) x‖ ≤ P*lam^k*‖x‖)
    (hLv : L v₄=1) (hAv : B.realJetLinearReturn 4 v₄=lam • v₄)
    (hPow : ∃ C : ℝ, ∀ z : CompletedOldRealJets 4, L z=0 → ∀ n : ℕ,
      ‖((B.realJetLinearReturn 4)^[n]) z‖ ≤ C*((99:ℝ)/100)^n*‖z‖)
    (hAgree : ∀ h : oldSmoothEvenDirections, N h.val=L (oldRealJetDense 4 h))
    (hAlign : v₄=d • oldCoeffJetLinear e)
    {Γ : ℝ→WienerCoeffs} {inv κ : ℝ→ℝ} {r J K ρ : ℝ}
    (hJ : 0 ≤ J) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hb : ∀ y, |y| ≤ r → |inv y| ≤ ρ*|y|)
    (hk : ∀ y, |y| ≤ r → κ (inv y)=lam⁻¹*κ y)
    (hQ : ∀ y, |y| ≤ r → |κ y-y| ≤ K*y^2)
    (hΓ : ∀ y, |y| ≤ r → ‖Γ y-p-y • e‖ ≤ J*y^2)
    (hDom : ∀ y, |y| ≤ r → Γ y∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hInv : ∀ y, |y| ≤ r → lanfordWeightedReturn (Γ (inv y))=Γ y) :
    let G := oddQuadraticConjugate F v Φ
    let c := N (familySecondTimeJet G)*d/2
    ∃ β>0, ∀ ε>0, ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ β →
      ∀ x : ℝ, |x| ≤ r → K*|x|≤(1:ℝ)/2 → κ x=c*τ^2 →
        let t := τ*((Real.sqrt lam)⁻¹)^n
        ∀ y∈Icc (-1:ℝ) 1, |finiteNormalizedTimeReturn G n t y-lanfordRealCoeffMap (Γ x) y| ≤ ε := by
  obtain ⟨β,hβ,hT⟩ := B.signed_scaled_uniform_backward_itineraries hp hFix D N hN L v₄
    hLam hRate hP₀ hP hLv hAv hPow hAgree hAlign
  let c := N (familySecondTimeJet (oddQuadraticConjugate F v Φ))*d/2
  let Q := 4*(J+K*‖e‖)*(|c| *β^2)^2
  have hQ₀ : 0 ≤ Q := by dsimp only [Q]; positivity
  refine ⟨β,hβ,fun ε hε => ?_⟩
  filter_upwards [hT Q hQ₀ ε hε] with n hn
  intro τ hτ x hx hClose hMatch
  obtain ⟨orbit,h0,hBall,hStep,hE⟩ :=
    lanford_inverse_graph_itinerary hLam hJ hK hρ hρ' hx hClose hb hk hQ hΓ hDom hInv
  have hAmp : |κ x| ≤ |c| *β^2 := by
    change κ x=c*τ^2 at hMatch
    rw [hMatch,abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg τ) hτ 2) (abs_nonneg c)
  have hBound : 4*(J+K*‖e‖)*|κ x|^2 ≤ Q :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hAmp 2) (by positivity)
  have hAsym (m : ℕ) : ‖orbit m-p-((c*τ^2)/(lam^m)) • e‖ ≤ Q/(lam^2)^m := by
    rw [←hMatch]
    exact (hE m).trans (div_le_div_of_nonneg_right hBound (pow_nonneg (sq_nonneg _) _))
  rw [←h0]
  exact hn τ hτ orbit hBall hStep hAsym

#print axioms LanfordBranchSetup.signed_scaled_uniform_backward_itineraries
#print axioms LanfordBranchSetup.signed_scaled_uniform_inverse_phase

end
end FeigenbaumTangency
