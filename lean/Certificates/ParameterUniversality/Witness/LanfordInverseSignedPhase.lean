import Witness.LanfordSignedEntrance
import Witness.LanfordInversePredecessor

namespace FeigenbaumTangency
open Function Set Filter
open scoped Topology
noncomputable section

/-- Read the inverse phase of a quadratic graph as an actual coefficient
itinerary with a second-order entrance discrepancy. -/
theorem lanford_inverse_graph_itinerary
    {Γ : ℝ→WienerCoeffs} {p e : WienerCoeffs} {b κ : ℝ→ℝ} {lam r J K q x : ℝ}
    (hL : 1 < lam) (hJ : 0 ≤ J) (hK : 0 ≤ K) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hSmall : |x| ≤ r) (hClose : K*|x|≤(1:ℝ)/2)
    (hb : ∀ y, |y| ≤ r → |b y| ≤ q*|y|)
    (hk : ∀ y, |y| ≤ r → κ (b y)=lam⁻¹*κ y)
    (hQ : ∀ y, |y| ≤ r → |κ y-y| ≤ K*y^2)
    (hΓ : ∀ y, |y| ≤ r → ‖Γ y-p-y • e‖ ≤ J*y^2)
    (hDom : ∀ y, |y| ≤ r → Γ y∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hInv : ∀ y, |y| ≤ r → lanfordWeightedReturn (Γ (b y))=Γ y) :
    ∃ orbit : ℕ→WienerCoeffs, orbit 0=Γ x ∧
      (∀ m, orbit m∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000)) ∧
      (∀ m, lanfordWeightedReturn (orbit (m+1))=orbit m) ∧
      ∀ m, ‖orbit m-p-(κ x/lam^m) • e‖≤(4*(J+K*‖e‖)*|κ x|^2)/(lam^2)^m := by
  let orbit := fun m : ℕ => Γ ((b^[m]) x)
  have hIn (m : ℕ) : |(b^[m]) x| ≤ r := by
    induction m with
    | zero => exact hSmall
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ((hb _ ih).trans (mul_le_of_le_one_left (abs_nonneg _) hq')).trans ih
  refine ⟨orbit,rfl,fun m => hDom _ (hIn m),fun m => ?_,?_⟩
  · simpa only [orbit,Function.iterate_succ_apply'] using hInv _ (hIn m)
  · exact inverse_predecessor_vector hL hJ hK hq hq' hSmall hClose hb hk hQ hΓ

/-- Exact phase matching on a local inverse graph suffices to identify
the limit of the actual signed scaled returns. The parameter τ is
matched to the inverse phase, not to the uncorrected graph coordinate. -/
theorem LanfordBranchSetup.signed_scaled_matches_inverse_phase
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
    ∃ β>0, ∀ τ : ℝ, |τ| ≤ β → ∀ x : ℝ, |x| ≤ r → K*|x|≤(1:ℝ)/2 →
      κ x=c*τ^2 → ∀ ε>0, ∀ᶠ n : ℕ in atTop,
        let t := τ*((Real.sqrt lam)⁻¹)^n
        ∀ y∈Icc (-1:ℝ) 1, |finiteNormalizedTimeReturn G n t y-lanfordRealCoeffMap (Γ x) y| ≤ ε := by
  obtain ⟨β,hβ,hT⟩ := B.signed_scaled_matches_backward_itinerary hp hFix D N hN L v₄
    hLam hRate hP₀ hP hLv hAv hPow hAgree hAlign
  refine ⟨β,hβ,?_⟩
  intro τ hτ x hx hClose hMatch ε hε
  obtain ⟨orbit,h0,hBall,hStep,hE⟩ :=
    lanford_inverse_graph_itinerary hLam hJ hK hρ hρ' hx hClose hb hk hQ hΓ hDom hInv
  have hC : 0 ≤ 4*(J+K*‖e‖)*|κ x|^2 := by positivity
  rw [hMatch] at hC hE
  rw [←h0]
  exact hT τ hτ orbit hBall hStep _ hC hE ε hε

/-- The sign of a small coordinate agrees with the sign of its
quadratically corrected phase, so a signed quadratic time can be
matched to it by a positive square root. -/
theorem inverse_phase_exists_matching_time {κ : ℝ→ℝ} {r K c β : ℝ}
    (hr : 0 < r) (hK : 0 ≤ K) (hc : c≠0) (hβ : 0 < β)
    (hQ : ∀ y, |y| ≤ r → |κ y-y| ≤ K*y^2) :
    ∃ η>0, η ≤ r ∧ ∀ x : ℝ, |x| ≤ η → 0 < c*x →
      K*|x|≤(1:ℝ)/2 ∧ ∃ τ>0, |τ| ≤ β ∧ κ x=c*τ^2 := by
  let η := min r (min (1/(2*(K+1))) (|c| *β^2/2))
  have hK' : 0 < K+1 := by linarith only [hK]
  have hη : 0 < η := lt_min hr (lt_min (by positivity) (by positivity [abs_pos.mpr hc]))
  have hηr : η ≤ r := min_le_left _ _
  refine ⟨η,hη,hηr,?_⟩
  intro x hx hs
  have hA : |x| ≤ 1/(2*(K+1)) := hx.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hB : |x| ≤ |c| *β^2/2 := hx.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hClose : K*|x|≤(1:ℝ)/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*(K+1))).1 hA
    nlinarith only [h,abs_nonneg x]
  have hD : |κ x-x| ≤ |x|/2 := by
    have h := mul_le_mul_of_nonneg_right hClose (abs_nonneg x)
    rw [mul_assoc,←pow_two,sq_abs] at h
    exact (hQ x (hx.trans hηr)).trans (h.trans_eq (by ring))
  have hPos : 0 < κ x/c := by
    rcases mul_pos_iff.mp hs with ⟨hc',hx'⟩ | ⟨hc',hx'⟩
    · rw [abs_of_pos hx'] at hD
      exact div_pos (by linarith only [(abs_le.mp hD).1,hx']) hc'
    · rw [abs_of_neg hx'] at hD
      exact div_pos_of_neg_of_neg (by linarith only [(abs_le.mp hD).2,hx']) hc'
  have hTan : |κ x| ≤ 2*|x| := by
    have h := abs_sub_le (κ x) x 0
    rw [sub_zero,sub_zero] at h
    linarith only [h,hD,abs_nonneg x]
  have hUb : κ x/c ≤ β^2 := by
    rw [←abs_of_pos hPos,abs_div]
    apply (div_le_iff₀ (abs_pos.mpr hc)).2
    linarith only [hB,hTan]
  let τ := Real.sqrt (κ x/c)
  have hτ : 0 < τ := Real.sqrt_pos.2 hPos
  have hτ2 : τ^2=κ x/c := Real.sq_sqrt hPos.le
  have hτβ : |τ| ≤ β := by
    rw [abs_of_pos hτ]
    by_contra h
    have hprod := mul_pos (sub_pos.mpr (lt_of_not_ge h)) (add_pos hτ hβ)
    nlinarith only [hprod,hτ2,hUb]
  refine ⟨hClose,τ,hτ,hτβ,?_⟩
  rw [hτ2]
  field_simp

/-- Every sufficiently small compatible phase of an exact local
inverse graph admits a signed time whose limiting real map is
the endpoint of that graph itinerary. No finite crossing is needed
for this local transport result. -/
theorem LanfordBranchSetup.signed_inverse_phase_reachable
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
    (hr : 0 < r) (hJ : 0 ≤ J) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hb : ∀ y, |y| ≤ r → |inv y| ≤ ρ*|y|)
    (hk : ∀ y, |y| ≤ r → κ (inv y)=lam⁻¹*κ y)
    (hQ : ∀ y, |y| ≤ r → |κ y-y| ≤ K*y^2)
    (hΓ : ∀ y, |y| ≤ r → ‖Γ y-p-y • e‖ ≤ J*y^2)
    (hDom : ∀ y, |y| ≤ r → Γ y∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hInv : ∀ y, |y| ≤ r → lanfordWeightedReturn (Γ (inv y))=Γ y)
    (hc : N (familySecondTimeJet (oddQuadraticConjugate F v Φ))*d/2≠0) :
    let G := oddQuadraticConjugate F v Φ
    let c := N (familySecondTimeJet G)*d/2
    ∃ η>0, η ≤ r ∧ ∀ x : ℝ, |x| ≤ η → 0 < c*x →
      ∃ τ>0, κ x=c*τ^2 ∧ ∀ σ : ℝ, |σ|=τ → ∀ ε>0, ∀ᶠ n : ℕ in atTop,
        let t := σ*((Real.sqrt lam)⁻¹)^n
        ∀ y∈Icc (-1:ℝ) 1, |finiteNormalizedTimeReturn G n t y-lanfordRealCoeffMap (Γ x) y| ≤ ε := by
  obtain ⟨β,hβ,hT⟩ := B.signed_scaled_matches_inverse_phase hp hFix D N hN L v₄
    hLam hRate hP₀ hP hLv hAv hPow hAgree hAlign hJ hK hρ hρ' hb hk hQ hΓ hDom hInv
  obtain ⟨η,hη,hηr,hηQ⟩ := inverse_phase_exists_matching_time hr hK hc hβ hQ
  refine ⟨η,hη,hηr,fun x hx hSign => ?_⟩
  obtain ⟨hClose,τ,hτ,hτβ,hMatch⟩ := hηQ x hx hSign
  refine ⟨τ,hτ,hMatch,fun σ hσ => ?_⟩
  have hSq : σ^2=τ^2 := by rw [←sq_abs σ,hσ]
  have hσβ : |σ|≤β := by rw [hσ]; simpa only [abs_of_pos hτ] using hτβ
  exact hT σ hσβ x (hx.trans hηr) hClose (by rwa [hSq])

#print axioms lanford_inverse_graph_itinerary
#print axioms LanfordBranchSetup.signed_scaled_matches_inverse_phase
#print axioms inverse_phase_exists_matching_time
#print axioms LanfordBranchSetup.signed_inverse_phase_reachable

end
end FeigenbaumTangency
