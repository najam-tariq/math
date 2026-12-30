import Witness.LanfordSignedCurveJetChart

namespace FeigenbaumTangency
open Set Filter
open scoped Topology
noncomputable section

/-- At the actual quadratic time scale, the initial error is still
negligible after multiplication by the expanding power. -/
theorem quadratic_seed_tendsto_at_scaled_times {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Z : ℝ→E) (h : E) {M lam : ℝ} (hLam : 1<lam)
    (hQuad : ∀ t : ℝ, |t|≤1 → ‖Z t-(t^2/2) • h‖≤M*|t|^3) (τ : ℝ) :
    Tendsto (fun n : ℕ => lam^n • Z (τ*((Real.sqrt lam)⁻¹)^n))
      atTop (𝓝 ((τ^2/2) • h)) := by
  let r := (Real.sqrt lam)⁻¹
  have hlam : 0<lam := zero_lt_one.trans hLam
  have hS : 1<Real.sqrt lam := by
    have hh := Real.sq_sqrt hlam.le
    have hs := Real.sqrt_nonneg lam
    nlinarith only [hh,hs,hLam]
  have hr0 : 0<r := inv_pos.mpr (zero_lt_one.trans hS)
  have hr1 : r<1 := (inv_lt_one₀ (zero_lt_one.trans hS)).2 hS
  have hrT : Tendsto (fun n : ℕ => r^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_of_pos hr0])
  have hTime : Tendsto (fun n : ℕ => τ*r^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hrT.const_mul τ
  have hUnit : lam*r^2=1 := by
    dsimp only [r]
    rw [inv_pow,Real.sq_sqrt hlam.le,mul_inv_cancel₀ hlam.ne']
  have hScale (n : ℕ) : lam^n*(r^n)^2=1 := by
    rw [pow_right_comm r n 2,←mul_pow,hUnit,one_pow]
  have hSmall (n : ℕ) (hn : |τ*r^n|≤1) :
      ‖lam^n • Z (τ*r^n)-(τ^2/2) • h‖≤(M*|τ|^3)*r^n := by
    have hsc : lam^n*((τ*r^n)^2/2)=τ^2/2 := by
      calc
        _ = (τ^2/2)*(lam^n*(r^n)^2) := by ring
        _ = _ := by rw [hScale, mul_one]
    have hEq : lam^n • Z (τ*r^n)-(τ^2/2) • h =
        lam^n • (Z (τ*r^n)-((τ*r^n)^2/2) • h) := by
      rw [smul_sub,smul_smul,hsc]
    rw [hEq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hlam.le _)]
    calc
      _ ≤ lam^n*(M*|τ*r^n|^3) :=
        mul_le_mul_of_nonneg_left (hQuad _ hn) (pow_nonneg hlam.le _)
      _ = _ := by
        rw [abs_mul,abs_of_nonneg (pow_nonneg hr0.le _)]
        calc
          _ = (M*|τ|^3)*(lam^n*(r^n)^2)*(r^n) := by ring
          _ = _ := by rw [hScale,mul_one]
  have hErr : Tendsto (fun n : ℕ => (M*|τ|^3)*r^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hrT.const_mul (M*|τ|^3)
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [hTime.eventually (Metric.ball_mem_nhds (0:ℝ) zero_lt_one),
    hErr.eventually (gt_mem_nhds hε)] with n hn he
  have hn' : |τ*r^n|≤1 := (show |τ*r^n|<1 by
    simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] using hn).le
  rw [dist_eq_norm]
  exact (hSmall n hn').trans_lt he

/-- Realize the scaled initial displacement for the actual signed family
in the completed old-jet chart, at nonzero times tending to zero. -/
theorem LanfordBranchSetup.signed_family_scaled_seed
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U v b : ℝ→ℝ} {a q : ℝ} {Φ : ℝ→ℝ→ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (D : AnalyticQuadraticConjugateData F v b Φ)
    (m : ℕ) {lam : ℝ} (hLam : 1<lam) :
    let G := oddQuadraticConjugate F v Φ
    ∃ (Z : ℝ → CompletedOldRealJets m) (h : oldSmoothEvenDirections),
      (∀ᶠ t in 𝓝 (0:ℝ), ∃ k : oldSmoothEvenDirections, Z t=oldRealJetDense m k ∧
        EqOn k.val (fun x => normalizeCriticalValue (G t) x-F x) (Icc (-1) 1)) ∧
      EqOn h.val (normalizedMapTangent F (familySecondTimeJet G)) (Icc (-1) 1) ∧
      ∀ τ : ℝ, Tendsto (fun n : ℕ => lam^n • Z (τ*((Real.sqrt lam)⁻¹)^n))
        atTop (𝓝 ((τ^2/2) • oldRealJetDense m h)) := by
  obtain ⟨H,hH,he,hz,M,_,_,_,hEq,hJ,hR⟩ := B.signed_family_uniform_quadratic_jet D m
  let w := timeJetDirection H hH he hz
  refine ⟨fun t => oldRealJetDense m (w 0 t),w 2 0,hEq.mono fun t ht => ⟨w 0 t,rfl,ht⟩,hJ,?_⟩
  intro τ
  apply @quadratic_seed_tendsto_at_scaled_times (CompletedOldRealJets m)
    (completedOldRealJetSubmodule m).normedAddCommGroup (completedOldRealJets_normedSpace m)
    (fun t => oldRealJetDense m (w 0 t)) (oldRealJetDense m (w 2 0)) M lam hLam hR τ

#print axioms quadratic_seed_tendsto_at_scaled_times
#print axioms LanfordBranchSetup.signed_family_scaled_seed
end
end FeigenbaumTangency
