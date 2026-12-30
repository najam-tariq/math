import Witness.LanfordActualScaledWeakProfile
import Witness.LanfordSignedRateCalibration

namespace FeigenbaumTangency
open Set Function Filter
open scoped Topology
noncomputable section

/-- Old-interval value evaluation is bounded by the weighted
coefficient norm on differences. -/
theorem lanford_real_direction_abs_le {x : ℝ} (hx : |x| ≤ 1) (e : WienerCoeffs) :
    |lanfordRealCoeffDirection e x|≤‖e‖ := by
  let z := (x^2-1)/(5/2)
  have hx2 : x^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hz : |z| ≤ 1 := by
    dsimp only [z]
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg x,hx2]
  change |1-x^2*wienerEval z (lanfordUnweight e)-1| ≤ _
  rw [show 1-x^2*wienerEval z (lanfordUnweight e)-1= -(x^2*wienerEval z (lanfordUnweight e)) by ring,
    abs_neg,abs_mul,abs_of_nonneg (sq_nonneg x)]
  exact (mul_le_of_le_one_left (abs_nonneg _) hx2).trans
    ((wienerEval_abs_le hz _).trans (unweight_norm e))

theorem lanford_real_line_error {p q e : WienerCoeffs} {s δ : ℝ}
    (h : ‖q-p-s • e‖ ≤ δ) {x : ℝ} (hx : |x| ≤ 1) :
    |lanfordRealCoeffMap q x-(lanfordRealCoeffMap p x+s*lanfordRealCoeffDirection e x)| ≤ δ := by
  let D := lanfordRealCoeffDirectionCLM x hx
  have hq : lanfordRealCoeffMap q x=1+D q := lanfordRealCoeffMap_eq_affine q hx
  have hp : lanfordRealCoeffMap p x=1+D p := lanfordRealCoeffMap_eq_affine p hx
  have he : lanfordRealCoeffDirection e x=D e := (lanfordRealCoeffDirectionCLM_apply e hx).symm
  have hdiff : lanfordRealCoeffMap q x-(lanfordRealCoeffMap p x+s*lanfordRealCoeffDirection e x)=
      D (q-p-s • e) := by
    rw [hq,hp,he,map_sub,map_sub,map_smul,smul_eq_mul]
    ring
  rw [hdiff,show D (q-p-s • e)=lanfordRealCoeffDirection (q-p-s • e) x from
    lanfordRealCoeffDirectionCLM_apply _ hx]
  exact (lanford_real_direction_abs_le hx _).trans h

/-- The weak third-jet approximation in the actual signed family
also bounds its real values along any aligned coefficient direction. -/
theorem LanfordBranchSetup.signed_scaled_value_profile
    {p : WienerCoeffs} {F ψ W U v b : ℝ→ℝ} {a q : ℝ} {Φ : ℝ→ℝ→ℝ}
    (B : LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q)
    (hp : p∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000))
    (hFix : EqOn (normalizedRealReturn F) F (Icc (-1:ℝ) 1))
    (D : AnalyticQuadraticConjugateData F v b Φ)
    (N : (ℝ→ℝ)→ₗ[ℝ] ℝ) (hN : FeigenbaumMapNormalData F (realFeigenbaumCantor F a) N 4)
    (L : CompletedOldRealJets 4→L[ℝ] ℝ) (v₄ : CompletedOldRealJets 4)
    {lam P d : ℝ} {e : WienerCoeffs}
    (hLam : 1 < lam) (hP₀ : 1 ≤ P)
    (hP : ∀ x : CompletedOldRealJets 3, ∀ k : ℕ,
      ‖((B.realJetLinearReturn 3)^[k]) x‖ ≤ P*lam^k*‖x‖)
    (hLv : L v₄=1) (hAv : B.realJetLinearReturn 4 v₄=lam • v₄)
    (hPow : ∃ C : ℝ, ∀ z : CompletedOldRealJets 4, L z=0 → ∀ n : ℕ,
      ‖((B.realJetLinearReturn 4)^[n]) z‖ ≤ C*((99:ℝ)/100)^n*‖z‖)
    (hAgree : ∀ h : oldSmoothEvenDirections, N h.val=L (oldRealJetDense 4 h))
    (hAlign : v₄=d • oldCoeffJetLinear e) :
    let G := oddQuadraticConjugate F v Φ
    let c := N (familySecondTimeJet G)*d/2
    ∃ β>0, ∃ K ≥ 0, ∀ ε>0, ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ β →
      let t := τ*((Real.sqrt lam)⁻¹)^n
      ∀ x∈Icc (-1:ℝ) 1, |finiteNormalizedTimeReturn G n t x-
        (lanfordRealCoeffMap p x+(c*τ^2)*lanfordRealCoeffDirection e x)| ≤ K*τ^4+ε*τ^2 := by
  let G := oddQuadraticConjugate F v Φ
  let c := N (familySecondTimeJet G)*d/2
  let E := oldCoeffSmoothDirection e
  obtain ⟨β,hβ,K,hK,h⟩ := B.signed_scaled_weak_expanding_profile
    (lanford_enclosure_of_weighted_dist (Metric.mem_ball.mp hp).le) hFix D N hN L v₄
    hLam hP₀ hP hLv hAv hPow hAgree
  have hDrop : oldJetDrop43 v₄=d • oldRealJetDense 3 E := by
    rw [hAlign,map_smul,oldCoeffJetLinear_apply,oldCoeffJet,oldJetDrop43_dense]
  refine ⟨β,hβ,K,hK,fun ε hε => ?_⟩
  filter_upwards [h ε hε] with n hn
  intro τ hτ t x hx
  obtain ⟨w,hw,hW⟩ := hn τ hτ
  change ‖oldRealJetDense 3 w-(τ^2/2) • (N (familySecondTimeJet G) • oldJetDrop43 v₄)‖ ≤ _ at hW
  rw [hDrop,smul_smul,smul_smul,show (τ^2/2*N (familySecondTimeJet G))*d=c*τ^2 by dsimp [c]; ring] at hW
  have hf : F x=lanfordRealCoeffMap p x :=
    ((B.agrees_near_old x hx).eq_of_nhds).trans (lanfordUnweight_real_old (abs_le.mpr hx)).symm
  have hJet : oldDirectionJetNorm 3 (w-(c*τ^2) • E) ≤ K*τ^4+ε*τ^2 := by
    unfold oldDirectionJetNorm
    rw [map_sub,map_smul]
    exact hW
  have hPoint := oldDirectionJetNorm_bound 3 (w-(c*τ^2) • E) 0 (by decide) x hx
  rw [iteratedDeriv_zero] at hPoint
  change |w.val x-(c*τ^2)*E.val x| ≤ _ at hPoint
  have hEx : E.val x=lanfordRealCoeffDirection e x := oldCoeffSmoothDirection_eqOn e hx
  rw [hEx] at hPoint
  rw [hw hx]
  change |F x+w.val x-(lanfordRealCoeffMap p x+(c*τ^2)*lanfordRealCoeffDirection e x)| ≤ _
  rw [hf,add_sub_add_left_eq_sub]
  exact hPoint.trans hJet

/-- An inverse-quadratic coefficient entrance estimate supplies the
required inverse-quadratic error for the actual signed real entrance.
The coefficient predecessor is still an explicit hypothesis. -/
theorem LanfordBranchSetup.signed_entrance_of_quadratic_predecessor
    {p : WienerCoeffs} {F ψ W U v b : ℝ→ℝ} {a q : ℝ} {Φ : ℝ→ℝ→ℝ}
    (B : LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q)
    (hp : p∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000))
    (hFix : EqOn (normalizedRealReturn F) F (Icc (-1:ℝ) 1))
    (D : AnalyticQuadraticConjugateData F v b Φ)
    (N : (ℝ→ℝ)→ₗ[ℝ] ℝ) (hN : FeigenbaumMapNormalData F (realFeigenbaumCantor F a) N 4)
    (L : CompletedOldRealJets 4→L[ℝ] ℝ) (v₄ : CompletedOldRealJets 4)
    {lam P d : ℝ} {e : WienerCoeffs}
    (hLam : 1 < lam) (hP₀ : 1 ≤ P)
    (hP : ∀ x : CompletedOldRealJets 3, ∀ k : ℕ,
      ‖((B.realJetLinearReturn 3)^[k]) x‖ ≤ P*lam^k*‖x‖)
    (hLv : L v₄=1) (hAv : B.realJetLinearReturn 4 v₄=lam • v₄)
    (hPow : ∃ C : ℝ, ∀ z : CompletedOldRealJets 4, L z=0 → ∀ n : ℕ,
      ‖((B.realJetLinearReturn 4)^[n]) z‖ ≤ C*((99:ℝ)/100)^n*‖z‖)
    (hAgree : ∀ h : oldSmoothEvenDirections, N h.val=L (oldRealJetDense 4 h))
    (hAlign : v₄=d • oldCoeffJetLinear e) :
    let G := oddQuadraticConjugate F v Φ
    let c := N (familySecondTimeJet G)*d/2
    ∃ β>0, ∃ A ≥ 0, ∀ m : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ τ : ℝ, |τ| ≤ β → ∀ q₀ : WienerCoeffs, ∀ Q ≥ 0,
        ‖q₀-p-((c*τ^2)/(lam^m)) • e‖ ≤ Q/(lam^2)^m →
        let t := τ*((Real.sqrt lam)⁻¹)^n
        ∀ x∈Icc (-1:ℝ) 1, |finiteNormalizedTimeReturn G (n-m) t x-
          lanfordRealCoeffMap q₀ x|≤(A+Q)/(lam^2)^m := by
  obtain ⟨β,hβ,K,hK,hProfile⟩ := B.signed_scaled_value_profile hp hFix D N hN L v₄
    hLam hP₀ hP hLv hAv hPow hAgree hAlign
  let A := K*β^4+β^2
  let c := N (familySecondTimeJet (oddQuadraticConjugate F v Φ))*d/2
  let r := (Real.sqrt lam)⁻¹
  have hL : 0 < lam := by linarith only [hLam]
  have hsr : 1 < Real.sqrt lam := by
    nlinarith only [Real.sq_sqrt hL.le,Real.sqrt_nonneg lam,hLam]
  have hr : 0 ≤ r := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hr1 : r ≤ 1 := ((inv_lt_one₀ (zero_lt_one.trans hsr)).2 hsr).le
  have hr2 : r^2=lam⁻¹ := by
    dsimp only [r]
    rw [inv_pow,Real.sq_sqrt hL.le]
  refine ⟨β,hβ,A,by positivity,fun m => ?_⟩
  filter_upwards [(tendsto_sub_atTop_nat m).eventually (hProfile (lam^m)⁻¹ (by positivity)),
    eventually_ge_atTop m] with n hn hmn
  intro τ hτ q₀ Q hQ hqc t x hx
  let σ := τ*r^m
  have hσ : |σ| ≤ β := by
    dsimp only [σ]
    rw [abs_mul,abs_of_nonneg (pow_nonneg hr _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hr hr1)).trans hτ
  have hTime : σ*r^(n-m)=t := by
    change (τ*r^m)*r^(n-m)=τ*r^n
    rw [mul_assoc,←pow_add,Nat.add_sub_of_le hmn]
  have hσ2 : σ^2=τ^2/(lam^m) := by
    dsimp only [σ]
    rw [mul_pow,pow_right_comm,hr2,inv_pow,div_eq_mul_inv]
  have hσ4 : σ^4=(τ^2/lam^m)^2 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,hσ2]
  have hE := hn σ hσ x hx
  change |finiteNormalizedTimeReturn _ (n-m) (σ*r^(n-m)) x-
    (lanfordRealCoeffMap p x+(c*σ^2)*lanfordRealCoeffDirection e x)|≤K*σ^4+(lam^m)⁻¹*σ^2 at hE
  rw [hTime,hσ4,hσ2] at hE
  have hCoeff := lanford_real_line_error hqc (abs_le.mpr hx)
  have hBound : K*(τ^2/lam^m)^2+(lam^m)⁻¹*(τ^2/lam^m) ≤ A/(lam^2)^m := by
    have ht2 := pow_le_pow_left₀ (abs_nonneg _) hτ 2
    rw [sq_abs] at ht2
    have ht4 : τ^4 ≤ β^4 := by
      have hx := pow_le_pow_left₀ (abs_nonneg _) hτ 4
      simpa only [show (4:ℕ)=2*2 from rfl,pow_mul,sq_abs] using hx
    have hh : K*τ^4+τ^2 ≤ A := add_le_add (mul_le_mul_of_nonneg_left ht4 hK) ht2
    calc
      _ = (K*τ^4+τ^2)/(lam^2)^m := by rw [pow_right_comm lam,div_eq_mul_inv]; ring
      _ ≤ _ := div_le_div_of_nonneg_right hh (pow_nonneg (sq_nonneg _) _)
  rw [show c*(τ^2/(lam^m))=(c*τ^2)/(lam^m) by ring] at hE
  have hh := abs_sub_le (finiteNormalizedTimeReturn (oddQuadraticConjugate F v Φ) (n-m) t x)
    (lanfordRealCoeffMap p x+(c*τ^2/(lam^m))*lanfordRealCoeffDirection e x)
    (lanfordRealCoeffMap q₀ x)
  exact (hh.trans (add_le_add (hE.trans hBound) ((abs_sub_comm _ _).trans_le hCoeff))).trans_eq
    (by ring)

/-- The actual signed scaled returns converge in old-interval values
to the endpoint of any local coefficient backward itinerary with
the indicated second-order entrance asymptotic. -/
theorem LanfordBranchSetup.signed_scaled_matches_backward_itinerary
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
    ∃ β>0, ∀ τ : ℝ, |τ| ≤ β → ∀ orbit : ℕ→WienerCoeffs,
      (∀ m, orbit m∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000)) →
      (∀ m, lanfordWeightedReturn (orbit (m+1))=orbit m) →
      ∀ Q ≥ 0, (∀ m, ‖orbit m-p-((c*τ^2)/(lam^m)) • e‖ ≤ Q/(lam^2)^m) →
      ∀ ε>0, ∀ᶠ n : ℕ in atTop,
        let t := τ*((Real.sqrt lam)⁻¹)^n
        ∀ x∈Icc (-1:ℝ) 1, |finiteNormalizedTimeReturn G n t x-
          lanfordRealCoeffMap (orbit 0) x| ≤ ε := by
  have HB := lanford_enclosure_of_weighted_dist (Metric.mem_ball.mp hp).le
  obtain ⟨β₀,hβ₀,A,hA,hEnter⟩ := B.signed_entrance_of_quadratic_predecessor hp hFix D N hN L v₄
    hLam hP₀ hP hLv hAv hPow hAgree hAlign
  obtain ⟨β₁,hβ₁,hTransport⟩ := B.signed_scaled_quadratic_entrance_transport HB hFix D
    hLam hRate hP₀ hP
  refine ⟨min β₀ β₁,lt_min hβ₀ hβ₁,?_⟩
  intro τ hτ orbit hBall hStep Q hQ hAsym ε hε
  obtain ⟨m,hm⟩ := (hTransport (A+Q) (add_nonneg hA hQ) ε hε).exists
  filter_upwards [hm,hEnter m,eventually_ge_atTop m] with n hn hnE hNm
  intro t x hx
  let path := fun j : ℕ => orbit (m-j)
  have hPstep (j : ℕ) (hj : j < m) : lanfordWeightedReturn (path j)=path (j+1) := by
    change lanfordWeightedReturn (orbit (m-j))=orbit (m-(j+1))
    rw [show m-j=m-(j+1)+1 by omega,hStep]
  have he := hnE τ (hτ.trans (min_le_left _ _)) (orbit m) Q hQ (hAsym m)
  have hC := hn τ (hτ.trans (min_le_right _ _)) path (fun j _ => hBall _) hPstep
    (by simpa only [path,Nat.sub_zero] using he) x hx
  simpa only [path,Nat.sub_self] using hC

#print axioms lanford_real_line_error
#print axioms LanfordBranchSetup.signed_scaled_value_profile
#print axioms LanfordBranchSetup.signed_entrance_of_quadratic_predecessor
#print axioms LanfordBranchSetup.signed_scaled_matches_backward_itinerary

end
end FeigenbaumTangency
