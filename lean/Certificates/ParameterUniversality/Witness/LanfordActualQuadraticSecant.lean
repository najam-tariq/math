import Witness.LanfordActualPairedPrefix
import Witness.LanfordQuadraticSeedSecant

namespace FeigenbaumTangency
open Set Filter Function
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

/-- The actual local prefix transports the quadratic secant of its initial
curve. Both the accumulated nonlinear error and the decaying entry error
retain the scaled-time separation factor. -/
theorem LanfordBranchSetup.actual_scaled_prefix_quadratic_secant
    {u : ℝ} {ν : ℕ → ℝ} {F ψ W U v b : ℝ → ℝ} {a q : ℝ} {Φ : ℝ → ℝ → ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (HB : LanfordCoefficientEnclosure u ν)
    (hFix : EqOn (normalizedRealReturn F) F (Icc (-1:ℝ) 1))
    (D : AnalyticQuadraticConjugateData F v b Φ)
    {lam P : ℝ} (hLam : 1<lam) (hP₀ : 1≤P)
    (hP : ∀ x : CompletedOldRealJets 3, ∀ n : ℕ,
      ‖((B.realJetLinearReturn 3)^[n]) x‖≤P*lam^n*‖x‖) :
    let G := oddQuadraticConjugate F v Φ
    ∃ β>0, ∃ C≥0, ∃ M≥0, ∃ h : oldSmoothEvenDirections,
      EqOn h.val (normalizedMapTangent F (familySecondTimeJet G)) (Icc (-1:ℝ) 1) ∧
      ∀ᶠ n : ℕ in atTop, ∀ τ₁ τ₂ : ℝ, |τ₁|≤β → |τ₂|≤β →
        let qₙ := ((Real.sqrt lam)⁻¹)^n
        let H := max |τ₁| |τ₂|
        ∃ w₁ w₂ : ℕ → oldSmoothEvenDirections, ∀ k≤n,
          EqOn (finiteNormalizedTimeReturn G k (τ₁*qₙ)) (F+(w₁ k).val) (Icc (-1:ℝ) 1) ∧
          EqOn (finiteNormalizedTimeReturn G k (τ₂*qₙ)) (F+(w₂ k).val) (Icc (-1:ℝ) 1) ∧
          ‖oldRealJetDense 3 (w₂ k-w₁ k)-
            (qₙ^2*((τ₂^2-τ₁^2)/2)) • ((B.realJetLinearReturn 3)^[k]) (oldRealJetDense 3 h)‖≤
            (C*(lam^k*qₙ^2)^2+M*(lam^k*qₙ^2)*qₙ)*H^2*|τ₂-τ₁| := by
  let G := oddQuadraticConjugate F v Φ
  let I := Icc (-1:ℝ) 1
  let r := (Real.sqrt lam)⁻¹
  let A := B.realJetLinearReturn 3
  have hlam : 0<lam := zero_lt_one.trans hLam
  have hr : 0<r := inv_pos.mpr (Real.sqrt_pos.2 hlam)
  have hr₁ : r<1 := inv_lt_one_of_one_lt₀
    (by rw [←Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hLam)
  have hPow : Tendsto (fun n : ℕ => r^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_of_pos hr])
  obtain ⟨γ,hγ,C,hC,_,_,hPair⟩ := B.actual_scaled_paired_prefix HB hFix D hLam hP₀ hP
  obtain ⟨Z,h,_,hZ,_,hZ₀,hZ₂,_,hEq,hJet,_⟩ := B.signed_family_completed_time_curve D 3
  obtain ⟨L,hL,hSec⟩ := scaled_quadratic_seed_secant (fun t => (Z t:OldRealFullJets 3))
    (hZ.of_le (WithTop.coe_le_coe.mpr le_top)) hZ₀ (oldRealJetDense 3 h : OldRealFullJets 3) hZ₂
  obtain ⟨δ,hδ,hδEq⟩ := Metric.mem_nhds_iff.mp hEq
  have hPp : 0≤P := zero_le_one.trans hP₀
  let β := min γ 1
  refine ⟨β,lt_min hγ one_pos,C,hC,P*L,mul_nonneg hPp hL,h,hJet,?_⟩
  filter_upwards [hPair,hPow.eventually (gt_mem_nhds hδ)] with n hn hTiny
  intro τ₁ τ₂ hτ₁ hτ₂
  let qₙ := r^n
  let H := max |τ₁| |τ₂|
  let c := qₙ^2*((τ₂^2-τ₁^2)/2)
  have hq : qₙ∈Icc (0:ℝ) 1 :=
    ⟨pow_nonneg hr.le _,pow_le_one₀ hr.le hr₁.le⟩
  have hu : τ₁∈I := abs_le.mp (hτ₁.trans (min_le_right _ _))
  have hv : τ₂∈I := abs_le.mp (hτ₂.trans (min_le_right _ _))
  obtain ⟨w₁,w₂,hw⟩ := hn τ₁ τ₂ (hτ₁.trans (min_le_left _ _)) (hτ₂.trans (min_le_left _ _))
  have hOwn (τ : ℝ) (hτ : τ∈I) (w : oldSmoothEvenDirections)
      (hw : EqOn (finiteNormalizedTimeReturn G 0 (τ*qₙ)) (F+w.val) I) :
      oldRealJetDense 3 w=Z (τ*qₙ) := by
    have ht : τ*qₙ∈Metric.ball (0:ℝ) δ := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg hq.1]
      exact (mul_le_of_le_one_left hq.1 (abs_le.mpr hτ)).trans_lt hTiny
    obtain ⟨f,hf,hfEq⟩ := hδEq ht
    apply (oldRealJetDense_eq_of_eqOn 3 w f ?_).trans hf.symm
    intro x hx
    have hh := hw hx
    have he := hfEq hx
    change normalizeCriticalValue (G (τ*qₙ)) x=F x+w.val x at hh
    change f.val x=normalizeCriticalValue (G (τ*qₙ)) x-F x at he
    linarith only [hh,he]
  let x := oldRealJetDense 3 (w₂ 0-w₁ 0)
  let b := oldRealJetDense 3 h
  have hInit : ‖x-c • b‖≤L*qₙ^3*H^2*|τ₂-τ₁| := by
    dsimp only [x]
    rw [map_sub,hOwn τ₁ hu _ (hw 0 (Nat.zero_le n)).1,hOwn τ₂ hv _ (hw 0 (Nat.zero_le n)).2.1]
    exact hSec qₙ hq τ₁ hu τ₂ hv
  refine ⟨w₁,w₂,fun k hk => ⟨(hw k hk).1,(hw k hk).2.1,?_⟩⟩
  let y := oldRealJetDense 3 (w₂ k-w₁ k)
  change ‖y-c • (A^[k]) b‖ ≤ (C*(lam^k*qₙ^2)^2+(P*L)*(lam^k*qₙ^2)*qₙ)*H^2*|τ₂-τ₁|
  have hTotal := @linear_iterate_initial_error (CompletedOldRealJets 3)
    (completedOldRealJetSubmodule 3).normedAddCommGroup (completedOldRealJets_normedSpace 3)
    A lam P hlam.le hPp hP y x b c (C*(lam^k*qₙ^2)^2*H^2*|τ₂-τ₁|)
    (L*qₙ^3*H^2*|τ₂-τ₁|) k (hw k hk).2.2.2 hInit
  exact hTotal.trans_eq (by ring)

#print axioms LanfordBranchSetup.actual_scaled_prefix_quadratic_secant

end
end FeigenbaumTangency
