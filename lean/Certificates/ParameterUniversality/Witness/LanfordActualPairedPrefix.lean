import Witness.LanfordPairedOrbit
import Witness.LanfordFifthJet
import Witness.LanfordEntrySecant

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

private theorem fifth_old_interval_eq {f g : ℝ → ℝ}
    (hf : ContDiff ℝ shapeSmoothOrder f) (hg : ContDiff ℝ shapeSmoothOrder g)
    (he : EqOn f g (Icc (-1:ℝ) 1)) :
    EqOn (iteratedDeriv 5 f) (iteratedDeriv 5 g) (Icc (-1:ℝ) 1) := by
  have hn : (5:WithTop ℕ∞) ≤ shapeSmoothOrder := WithTop.coe_le_coe.mpr le_top
  have hc : IsClosed {x | iteratedDeriv 5 f x=iteratedDeriv 5 g x} :=
    isClosed_eq (hf.continuous_iteratedDeriv 5 hn) (hg.continuous_iteratedDeriv 5 hn)
  have hh : Ioo (-1:ℝ) 1 ⊆ {x | iteratedDeriv 5 f x=iteratedDeriv 5 g x} :=
    (he.mono Ioo_subset_Icc_self).iteratedDeriv_of_isOpen isOpen_Ioo 5
  have h := closure_minimal hh hc
  rwa [closure_Ioo (by norm_num : (-1:ℝ)≠1)] at h

/-- In the actual scaled time family, both orbit germs can be tracked along
the same finite local prefix. The defect from transporting their input
secant by the real linearized return is relative to the time separation. -/
theorem LanfordBranchSetup.actual_scaled_paired_prefix
    {u : ℝ} {ν : ℕ → ℝ} {F ψ W U v b : ℝ → ℝ} {a q : ℝ} {Φ : ℝ → ℝ → ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (HB : LanfordCoefficientEnclosure u ν)
    (hFix : EqOn (normalizedRealReturn F) F (Icc (-1:ℝ) 1))
    (D : AnalyticQuadraticConjugateData F v b Φ)
    {lam P : ℝ} (hLam : 1<lam) (hP₀ : 1≤P)
    (hP : ∀ x : CompletedOldRealJets 3, ∀ n : ℕ,
      ‖((B.realJetLinearReturn 3)^[n]) x‖≤P*lam^n*‖x‖) :
    let G := oddQuadraticConjugate F v Φ
    ∃ β>0, ∃ C≥0, ∃ M≥0, ∀ᶠ n : ℕ in atTop,
      ∀ τ₁ τ₂ : ℝ, |τ₁|≤β → |τ₂|≤β →
        let qₙ := ((Real.sqrt lam)⁻¹)^n
        let H := max |τ₁| |τ₂|
        ∃ w₁ w₂ : ℕ → oldSmoothEvenDirections, ∀ k≤n,
          EqOn (finiteNormalizedTimeReturn G k (τ₁*qₙ)) (F+(w₁ k).val) (Icc (-1:ℝ) 1) ∧
          EqOn (finiteNormalizedTimeReturn G k (τ₂*qₙ)) (F+(w₂ k).val) (Icc (-1:ℝ) 1) ∧
          oldDirectionJetNorm 4 (w₂ k-w₁ k)≤M*(lam^k*qₙ^2)*|τ₂-τ₁| ∧
          ‖oldRealJetDense 3 (w₂ k-w₁ k)-
            ((B.realJetLinearReturn 3)^[k]) (oldRealJetDense 3 (w₂ 0-w₁ 0))‖≤
            C*(lam^k*qₙ^2)^2*H^2*|τ₂-τ₁| := by
  let G := oddQuadraticConjugate F v Φ
  let I := Icc (-1:ℝ) 1
  let r := (Real.sqrt lam)⁻¹
  have hlam : 0<lam := zero_lt_one.trans hLam
  have hr : 0<r := inv_pos.mpr (Real.sqrt_pos.2 hlam)
  have hr₁ : r<1 := inv_lt_one_of_one_lt₀
    (by rw [←Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hLam)
  have hPow : Tendsto (fun n : ℕ => r^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_of_pos hr])
  have hScale (n : ℕ) : lam^n*(r^n)^2=1 := by
    have hUnit : lam*r^2=1 := by
      dsimp only [r]
      rw [inv_pow,Real.sq_sqrt hlam.le,mul_inv_cancel₀ hlam.ne']
    rw [pow_right_comm r n 2,←mul_pow,hUnit,one_pow]
  obtain ⟨α,hα,A,hA,hOrb⟩ := B.signed_family_stays_local_at_scaled_time HB hFix D hLam hP₀ hP
  obtain ⟨γ,hγ,J,hJ,hFifth⟩ := B.signed_family_top_fifth_at_scaled_time HB hFix D hLam hP₀ hP
  obtain ⟨η,hη,C,hC,M,hM,hPair⟩ := B.real_return_paired_prefix HB hLam hP₀ hJ hP
  obtain ⟨Z,L,hL,hZ,hInput⟩ := B.actual_scaled_input_separation D 4 hLam.le
  obtain ⟨δ,hδ,hδEq⟩ := Metric.mem_nhds_iff.mp hZ
  have hA' : 0<A+1 := by linarith only [hA]
  let β := min (min α γ) (min 1 (Real.sqrt (η/(A+1))))
  have hβ : 0<β := lt_min (lt_min hα hγ)
    (lt_min zero_lt_one (Real.sqrt_pos.2 (div_pos hη hA')))
  have hβα : β≤α := (min_le_left _ _).trans (min_le_left _ _)
  have hβγ : β≤γ := (min_le_left _ _).trans (min_le_right _ _)
  have hβ₁ : β≤1 := (min_le_right _ _).trans (min_le_left _ _)
  have hβη : β≤Real.sqrt (η/(A+1)) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨β,hβ,C*A*L,by positivity,M*L,by positivity,?_⟩
  filter_upwards [hOrb,hFifth,hPow.eventually (gt_mem_nhds hδ)] with n hOrbN hFifthN hTiny
  intro τ₁ τ₂ hτ₁ hτ₂
  let qₙ := r^n
  let H := max |τ₁| |τ₂|
  let S := A*H^2*qₙ^2
  let Δ := L*qₙ^2*|τ₂-τ₁|
  have hH : 0≤H := (abs_nonneg _).trans (le_max_left _ _)
  have hHβ : H≤β := max_le hτ₁ hτ₂
  have hq : 0≤qₙ := pow_nonneg hr.le _
  have hτ₁I : τ₁∈I := abs_le.mp (hτ₁.trans hβ₁)
  have hτ₂I : τ₂∈I := abs_le.mp (hτ₂.trans hβ₁)
  obtain ⟨w₁,hw₁⟩ := hOrbN τ₁ (hτ₁.trans hβα)
  obtain ⟨w₂,hw₂⟩ := hOrbN τ₂ (hτ₂.trans hβα)
  obtain ⟨z,hz⟩ := hFifthN τ₁ (hτ₁.trans hβγ)
  have hOwn (τ : ℝ) (hτ : τ∈I) (w : ℕ → oldSmoothEvenDirections)
      (hw : EqOn (finiteNormalizedTimeReturn G 0 (τ*qₙ)) (F+(w 0).val) I) :
      oldRealJetDense 4 (w 0)=Z (τ*qₙ) := by
    have ht : τ*qₙ∈Metric.ball (0:ℝ) δ := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg hq]
      exact (mul_le_of_le_one_left hq (abs_le.mpr hτ)).trans_lt hTiny
    obtain ⟨f,hf,hfEq⟩ := hδEq ht
    apply (oldRealJetDense_eq_of_eqOn 4 (w 0) f ?_).trans hf.symm
    intro x hx
    have hh := hw hx
    have he := hfEq hx
    change normalizeCriticalValue (G (τ*qₙ)) x=F x+(w 0).val x at hh
    change f.val x=normalizeCriticalValue (G (τ*qₙ)) x-F x at he
    linarith only [hh,he]
  have hInit : oldDirectionJetNorm 4 (w₂ 0-w₁ 0)≤Δ := by
    change ‖oldRealJetDense 4 (w₂ 0-w₁ 0)‖≤Δ
    rw [map_sub,hOwn τ₁ hτ₁I w₁ (hw₁ 0 (Nat.zero_le n)).1,
      hOwn τ₂ hτ₂I w₂ (hw₂ 0 (Nat.zero_le n)).1]
    exact hInput n τ₁ hτ₁I τ₂ hτ₂I
  have hSmall : lam^n*S≤η := by
    have hHs : H^2≤η/(A+1) := by
      rw [←Real.sq_sqrt (div_nonneg hη.le hA'.le)]
      exact pow_le_pow_left₀ hH (hHβ.trans hβη) _
    calc
      lam^n*S = A*H^2*(lam^n*qₙ^2) := by dsimp only [S]; ring
      _ = A*H^2 := by rw [hScale n,mul_one]
      _ ≤ (A+1)*H^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ η := by
        convert mul_le_mul_of_nonneg_left hHs hA'.le using 1
        rw [mul_comm,div_mul_cancel₀ _ hA'.ne']
  have hR := hPair (normalizeCriticalValue (G (τ₁*qₙ))) (normalizeCriticalValue (G (τ₂*qₙ)))
    w₁ w₂ S Δ n (by dsimp only [S]; positivity) (by dsimp only [Δ]; positivity) hSmall hInit
  have hNorm (τ : ℝ) (hτ : |τ|≤H) (w : oldSmoothEvenDirections) (k : ℕ)
      (hw : oldDirectionJetNorm 4 w≤A*lam^k*(τ*qₙ)^2) :
      oldDirectionJetNorm 4 w≤lam^k*S := by
    have hτsq : τ^2≤H^2 := by rw [←sq_abs τ]; exact pow_le_pow_left₀ (abs_nonneg _) hτ _
    apply hw.trans
    calc
      _ = (A*lam^k*qₙ^2)*τ^2 := by ring
      _ ≤ (A*lam^k*qₙ^2)*H^2 := mul_le_mul_of_nonneg_left hτsq (by positivity)
      _ = lam^k*S := by dsimp only [S]; ring
  have hData (k : ℕ) (hk : k≤n) :
      EqOn ((normalizedRealReturn^[k]) (normalizeCriticalValue (G (τ₁*qₙ)))) (F+(w₁ k).val) I ∧
      EqOn ((normalizedRealReturn^[k]) (normalizeCriticalValue (G (τ₂*qₙ)))) (F+(w₂ k).val) I ∧
      oldDirectionJetNorm 4 (w₁ k)≤lam^k*S ∧ oldDirectionJetNorm 4 (w₂ k)≤lam^k*S ∧
      ∀ x∈I, |iteratedDeriv 5 (F+(w₁ k).val) x|≤J := by
    have hk₁ := hw₁ k hk
    have hk₂ := hw₂ k hk
    have hk₅ := hz k hk
    refine ⟨hk₁.1,hk₂.1,hNorm τ₁ (le_max_left _ _) _ k hk₁.2.1,
      hNorm τ₂ (le_max_right _ _) _ k hk₂.2.1,?_⟩
    intro x hx
    have he := fifth_old_interval_eq (B.branch.smoothF.add (w₁ k).property.1)
      (B.branch.smoothF.add (z k).property.1) (hk₁.1.symm.trans hk₅.1) hx
    change iteratedDeriv 5 (F+(w₁ k).val) x=iteratedDeriv 5 (F+(z k).val) x at he
    rw [he]
    exact hk₅.2.2 x hx
  have hOut := hR hData
  refine ⟨w₁,w₂,fun k hk => ⟨(hw₁ k hk).1,(hw₂ k hk).1,?_,?_⟩⟩
  · exact (hOut k hk).1.trans_eq (by dsimp only [Δ]; ring)
  · exact (hOut k hk).2.trans_eq (by dsimp only [S,Δ]; ring)

#print axioms LanfordBranchSetup.actual_scaled_paired_prefix

/-- The exact local return family has a uniform separation bound in scaled
time at the end of its arbitrarily long local prefix. -/
theorem LanfordBranchSetup.actual_scaled_prefix_uniform_lipschitz
    {u : ℝ} {ν : ℕ → ℝ} {F ψ W U v b : ℝ → ℝ} {a q : ℝ} {Φ : ℝ → ℝ → ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (HB : LanfordCoefficientEnclosure u ν)
    (hFix : EqOn (normalizedRealReturn F) F (Icc (-1:ℝ) 1))
    (D : AnalyticQuadraticConjugateData F v b Φ)
    {lam P : ℝ} (hLam : 1<lam) (hP₀ : 1≤P)
    (hP : ∀ x : CompletedOldRealJets 3, ∀ n : ℕ,
      ‖((B.realJetLinearReturn 3)^[n]) x‖≤P*lam^n*‖x‖) :
    let G := oddQuadraticConjugate F v Φ
    ∃ β>0, ∃ M≥0, ∀ᶠ n : ℕ in atTop, ∀ τ₁ τ₂ : ℝ, |τ₁|≤β → |τ₂|≤β →
      ∀ x∈Icc (-1:ℝ) 1,
        |finiteNormalizedTimeReturn G n (τ₂*((Real.sqrt lam)⁻¹)^n) x-
          finiteNormalizedTimeReturn G n (τ₁*((Real.sqrt lam)⁻¹)^n) x|≤M*|τ₂-τ₁| := by
  let r := (Real.sqrt lam)⁻¹
  have hlam : 0<lam := zero_lt_one.trans hLam
  have hScale (n : ℕ) : lam^n*(r^n)^2=1 := by
    have hUnit : lam*r^2=1 := by
      dsimp only [r]
      rw [inv_pow,Real.sq_sqrt hlam.le,mul_inv_cancel₀ hlam.ne']
    rw [pow_right_comm r n 2,←mul_pow,hUnit,one_pow]
  obtain ⟨β,hβ,_,_,M,hM,hPair⟩ := B.actual_scaled_paired_prefix HB hFix D hLam hP₀ hP
  refine ⟨β,hβ,M,hM,?_⟩
  filter_upwards [hPair] with n hn τ₁ τ₂ hτ₁ hτ₂ x hx
  obtain ⟨w₁,w₂,hw⟩ := hn τ₁ τ₂ hτ₁ hτ₂
  obtain ⟨he₁,he₂,hBound,_⟩ := hw n le_rfl
  have hB := oldDirectionJetNorm_bound 4 (w₂ n-w₁ n) 0 (by norm_num) x hx
  rw [iteratedDeriv_zero] at hB
  have hh : lam^n*((Real.sqrt lam)⁻¹^n)^2=1 := hScale n
  rw [hh,mul_one] at hBound
  rw [he₁ hx,he₂ hx]
  change |F x+(w₂ n).val x-(F x+(w₁ n).val x)|≤_
  rw [show F x+(w₂ n).val x-(F x+(w₁ n).val x)=(w₂ n).val x-(w₁ n).val x by ring]
  exact hB.trans hBound

#print axioms LanfordBranchSetup.actual_scaled_prefix_uniform_lipschitz

end
end FeigenbaumTangency
