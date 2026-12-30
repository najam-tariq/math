import Witness.LanfordSignedScaledComparison

namespace FeigenbaumTangency
open Set Function Filter Polynomial
open scoped Topology
noncomputable section

private def weakEndpoint (x : OldRealFullJets 3) : ℝ :=
  x 0 ⟨1,by norm_num⟩

private theorem weakEndpoint_bound (x : OldRealFullJets 3) : |weakEndpoint x|≤‖x‖ := by
  rw [←Real.norm_eq_abs]
  exact (BoundedContinuousFunction.norm_coe_le_norm (f:=x 0) _).trans (norm_le_pi_norm _ 0)

private theorem weakEndpoint_dense (h : oldSmoothEvenDirections) :
    weakEndpoint (oldRealJetDense 3 h) = h.val 1 := rfl

/-- The scaled nonlinear endpoint has a uniform quartic error compared
with its exact finite-depth quadratic coefficient. The cubic error
from the initial chart decays geometrically in depth. -/
theorem LanfordBranchSetup.signed_scaled_endpoint_quartic_comparison
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U v b : ℝ→ℝ} {a q : ℝ} {Φ : ℝ→ℝ→ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (HB : LanfordCoefficientEnclosure u ν)
    (hFixed : ∀ x∈Icc (-1:ℝ) 1, F (F (-a*x))= -a*F x)
    (D : AnalyticQuadraticConjugateData F v b Φ)
    (hSmoothV : ContDiff ℝ shapeSmoothOrder v) (hSmoothB : ContDiff ℝ shapeSmoothOrder b)
    {lam P : ℝ} (hLam : 1<lam) (hP₀ : 1≤P)
    (hP : ∀ x : CompletedOldRealJets 3, ∀ k : ℕ,
      ‖((B.realJetLinearReturn 3)^[k]) x‖≤P*lam^k*‖x‖) :
    let G := oddQuadraticConjugate F v Φ
    ∃ β>0, ∃ C≥0, ∃ M≥0, ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ|≤β →
      let t := τ*((Real.sqrt lam)⁻¹)^n
      let c := familySecondTimeJet (finiteNormalizedTimeReturn G n) 1 /lam^n
      |finiteNormalizedTimeReturn G n t 1-(F 1+(τ^2/2)*c)|≤
        C*τ^4+M*|τ|^3*((Real.sqrt lam)⁻¹)^n := by
  let G := oddQuadraticConjugate F v Φ
  let r := (Real.sqrt lam)⁻¹
  have hlam : 0<lam := by linarith only [hLam]
  have hrp : 0≤r := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hUnit : lam*r^2=1 := by
    dsimp only [r]
    rw [inv_pow,Real.sq_sqrt hlam.le,mul_inv_cancel₀ hlam.ne']
  have hScale (n : ℕ) : lam^n*(r^n)^2=1 := by
    rw [pow_right_comm r n 2,←mul_pow,hUnit,one_pow]
  obtain ⟨β,hβ,C,hC,M,hM,h,hJet,hCmp⟩ :=
    B.signed_scaled_weak_quadratic_comparison HB (B.normalized_return_fixed_of_equation hFixed)
      D hLam hP₀ hP
  obtain ⟨h₀,hJet₀,hAcc⟩ := B.signed_family_acceleration_jets hFixed D hSmoothV hSmoothB
  have he : oldRealJetDense 3 h=oldRealJetDense 3 h₀ :=
    oldRealJetDense_eq_of_eqOn 3 h h₀ (hJet.trans hJet₀.symm)
  let A := normalizedRealTangentOnDirections B.branch.smoothF B.chart.evenF
    B.branch.critical_value B.real_scale_ne_zero
  have h1 : (1:ℝ)∈Icc (-1) 1 := by norm_num
  refine ⟨β,hβ,C,hC,M,hM,?_⟩
  filter_upwards [hCmp] with n hn
  intro τ hτ
  let t := τ*r^n
  let c := familySecondTimeJet (finiteNormalizedTimeReturn G n) 1/lam^n
  obtain ⟨w,hw⟩ := hn τ hτ
  obtain ⟨hReturn,hNorm⟩ := hw n le_rfl
  have hAccE : weakEndpoint (((B.realJetLinearReturn 3)^[n]) (oldRealJetDense 3 h))=
      familySecondTimeJet (finiteNormalizedTimeReturn G n) 1 := by
    rw [he,B.realJetLinearReturn_iterate_dense_eq,weakEndpoint_dense]
    exact (hAcc n h1).symm
  have hVal : weakEndpoint (oldRealJetDense 3 (w n))=finiteNormalizedTimeReturn G n t 1-F 1 := by
    rw [weakEndpoint_dense]
    have hh := hReturn h1
    change finiteNormalizedTimeReturn G n t 1=F 1+(w n).val 1 at hh
    linarith only [hh]
  let X := oldRealJetDense 3 (w n)
  let Y := ((B.realJetLinearReturn 3)^[n]) (oldRealJetDense 3 h)
  have hh := weakEndpoint_bound ((X:OldRealFullJets 3)-(t^2/2) • (Y:OldRealFullJets 3))
  have h'' : |weakEndpoint X-(t^2/2)*weakEndpoint Y|≤
      ‖X-(t^2/2) • Y‖ := hh
  change |weakEndpoint X-(t^2/2)*weakEndpoint Y|≤_ at h''
  have hBound := h''.trans hNorm
  have hCubic : lam^n*|t|^3=|τ|^3*r^n := by
    dsimp only [t]
    rw [abs_mul,abs_of_nonneg (pow_nonneg hrp _)]
    calc
      _ = |τ|^3*(lam^n*(r^n)^2)*r^n := by ring
      _ = _ := by rw [hScale,mul_one]
  have hQuartic : (lam^n)^2*t^4=τ^4 := by
    dsimp only [t]
    calc
      _ = τ^4*(lam^n*(r^n)^2)^2 := by ring
      _ = _ := by rw [hScale,one_pow,mul_one]
  have h2 : (t^2/2)*familySecondTimeJet (finiteNormalizedTimeReturn G n) 1=(τ^2/2)*c := by
    have hT : t^2*lam^n=τ^2 := by
      dsimp only [t]
      calc
        _ = τ^2*(lam^n*(r^n)^2) := by ring
        _ = _ := by rw [hScale,mul_one]
    have ht : t^2 = τ^2/lam^n := (eq_div_iff (pow_ne_zero _ hlam.ne')).2 hT
    rw [ht]
    dsimp [c]
    ring
  change |finiteNormalizedTimeReturn G n t 1-(F 1+(τ^2/2)*c)|≤C*τ^4+M*|τ|^3*r^n
  rw [show finiteNormalizedTimeReturn G n t 1-(F 1+(τ^2/2)*c)=
      (finiteNormalizedTimeReturn G n t 1-F 1)-(t^2/2)*familySecondTimeJet (finiteNormalizedTimeReturn G n) 1
      by rw [h2]; ring]
  change |weakEndpoint (oldRealJetDense 3 (w n))-(t^2/2)*weakEndpoint
    (((B.realJetLinearReturn 3)^[n]) (oldRealJetDense 3 h))|≤_ at hBound
  rw [hVal,hAccE] at hBound
  refine hBound.trans_eq ?_
  calc
    _ = C*((lam^n)^2*t^4)+M*(lam^n*|t|^3) := by ring
    _ = _ := by rw [hQuartic,hCubic]; ring

#print axioms LanfordBranchSetup.signed_scaled_endpoint_quartic_comparison
end
end FeigenbaumTangency
