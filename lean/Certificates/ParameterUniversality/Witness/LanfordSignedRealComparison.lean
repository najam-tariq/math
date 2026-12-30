import Witness.LanfordRealShadowing
import Witness.LanfordActualScaledLocalOrbit

namespace FeigenbaumTangency
open Set Function Filter
open scoped Topology
noncomputable section

/-- The actual normalized signed family can be compared with a local
coefficient orbit over any trailing segment of its finite return. The
locality theorem supplies the real self-map guard, rather than requiring
it as an extra input. -/
theorem LanfordBranchSetup.signed_scaled_trailing_comparison
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U v b : ℝ→ℝ} {a q : ℝ} {Φ : ℝ→ℝ→ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (HB : LanfordCoefficientEnclosure u ν)
    (hFix : EqOn (normalizedRealReturn F) F (Icc (-1:ℝ) 1))
    (D : AnalyticQuadraticConjugateData F v b Φ)
    {lam P : ℝ} (hLam : 1 < lam) (hP₀ : 1 ≤ P)
    (hP : ∀ x : CompletedOldRealJets 3, ∀ n : ℕ,
      ‖((B.realJetLinearReturn 3)^[n]) x‖ ≤ P*lam^n*‖x‖) :
    let G := oddQuadraticConjugate F v Φ
    ∃ β>0, ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ β →
      let t := τ*((Real.sqrt lam)⁻¹)^n
      ∀ m ≤ n, ∀ p : ℕ→WienerCoeffs, ∀ δ ≥ 0,
        (∀ j ≤ m, p j∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000)) →
        (∀ j < m, lanfordWeightedReturn (p j)=p (j+1)) →
        (∀ x∈Icc (-1:ℝ) 1, |finiteNormalizedTimeReturn G (n-m) t x-lanfordRealCoeffMap (p 0) x| ≤ δ) →
        (21:ℝ)^m*δ≤(1:ℝ)/1000 →
        ∀ x∈Icc (-1:ℝ) 1, |finiteNormalizedTimeReturn G n t x-lanfordRealCoeffMap (p m) x|≤(21:ℝ)^m*δ := by
  obtain ⟨β₀,hβ₀,C,hC,hLocal⟩ := B.signed_family_stays_local_at_scaled_time HB hFix D hLam hP₀ hP
  let β := min β₀ (Real.sqrt (((1:ℝ)/10)/(C+1)))
  have hC' : 0 < C+1 := by linarith only [hC]
  have hβ : 0 < β := lt_min hβ₀ (Real.sqrt_pos.2 (div_pos (by norm_num) hC'))
  refine ⟨β,hβ,?_⟩
  filter_upwards [hLocal] with n hn
  intro τ hτ t
  let G := oddQuadraticConjugate F v Φ
  intro m hm p δ hδ hp hStep hNear hSmall
  obtain ⟨w,hw⟩ := hn τ (hτ.trans (min_le_left _ _))
  have hτ2 : τ^2≤((1:ℝ)/10)/(C+1) := by
    have h := pow_le_pow_left₀ (abs_nonneg τ) (hτ.trans (min_le_right _ _)) 2
    rwa [sq_abs,Real.sq_sqrt (by positivity)] at h
  have hSmallτ : C*τ^2≤(1:ℝ)/10 := by
    have hh := (le_div_iff₀ hC').1 hτ2
    nlinarith only [hh,sq_nonneg τ]
  have hScale : lam^n*t^2=τ^2 := by
    have hl : 0 < lam := by linarith only [hLam]
    have hUnit : lam*((Real.sqrt lam)⁻¹)^2=1 := by
      rw [inv_pow,Real.sq_sqrt hl.le,mul_inv_cancel₀ hl.ne']
    dsimp only [t]
    rw [mul_pow,pow_right_comm _ n 2,mul_left_comm,←mul_pow,hUnit,one_pow,mul_one]
  let A := fun j => finiteNormalizedTimeReturn G (n-m+j) t
  have hMaps (j : ℕ) (hj : j < m) : MapsTo (A j) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1) := by
    have hjn : n-m+j ≤ n := by omega
    have hP := pow_le_pow_right₀ hLam.le hjn
    have hh := (mul_le_mul_of_nonneg_left hP hC)
    have hh' := mul_le_mul_of_nonneg_right hh (sq_nonneg t)
    rw [mul_assoc C (lam^n),hScale] at hh'
    have hNorm : oldDirectionJetNorm 4 (w (n-m+j))≤(1:ℝ)/10 :=
      ((hw _ hjn).2.1.trans hh').trans hSmallτ
    have hMap := B.small_even_perturbation_maps_old (w (n-m+j)) (E:=(1:ℝ)/10) (by norm_num)
      ((oldDirectionJetNorm_bound 4 _).weaken (by decide) hNorm)
    intro x hx
    change finiteNormalizedTimeReturn G (n-m+j) t x∈Icc (-1:ℝ) 1
    rw [(hw _ hjn).1 hx]
    exact hMap hx
  have hA (j : ℕ) (_ : j < m) : EqOn (A (j+1)) (normalizedRealReturn (A j)) (Icc (-1:ℝ) 1) := by
    intro x hx
    dsimp only [A,finiteNormalizedTimeReturn]
    rw [show n-m+(j+1)=n-m+j+1 by omega,Function.iterate_succ_apply']
  intro x hx
  have h := lanford_real_weak_shadowing hδ hp hStep hMaps hA
    (show ∀ x∈Icc (-1:ℝ) 1, |A 0 x-lanfordRealCoeffMap (p 0) x| ≤ δ by
      simpa only [A,Nat.add_zero] using hNear) hSmall m le_rfl x hx
  simpa only [A,Nat.sub_add_cancel hm] using h

/-- A quadratic entrance comparison at the inverse scale survives
the actual trailing signed returns. The required entrance estimate
is explicit; it is not inferred from a finite endpoint crossing. -/
theorem LanfordBranchSetup.signed_scaled_quadratic_entrance_transport
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U v b : ℝ→ℝ} {a q : ℝ} {Φ : ℝ→ℝ→ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (HB : LanfordCoefficientEnclosure u ν)
    (hFix : EqOn (normalizedRealReturn F) F (Icc (-1:ℝ) 1))
    (D : AnalyticQuadraticConjugateData F v b Φ)
    {lam P : ℝ} (hLam : 1 < lam) (hRate : 21 < lam^2) (hP₀ : 1 ≤ P)
    (hP : ∀ x : CompletedOldRealJets 3, ∀ n : ℕ,
      ‖((B.realJetLinearReturn 3)^[n]) x‖ ≤ P*lam^n*‖x‖) :
    let G := oddQuadraticConjugate F v Φ
    ∃ β>0, ∀ (C : ℝ), 0 ≤ C → ∀ ε>0,
      ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ β →
        let t := τ*((Real.sqrt lam)⁻¹)^n
        ∀ p : ℕ→WienerCoeffs,
          (∀ j ≤ m, p j∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000)) →
          (∀ j < m, lanfordWeightedReturn (p j)=p (j+1)) →
          (∀ x∈Icc (-1:ℝ) 1, |finiteNormalizedTimeReturn G (n-m) t x-
            lanfordRealCoeffMap (p 0) x|≤ C/(lam^2)^m) →
          ∀ x∈Icc (-1:ℝ) 1, |finiteNormalizedTimeReturn G n t x-lanfordRealCoeffMap (p m) x| ≤ ε := by
  obtain ⟨β,hβ,hCompare⟩ := B.signed_scaled_trailing_comparison HB hFix D hLam hP₀ hP
  refine ⟨β,hβ,fun C hC ε hε => ?_⟩
  have hT := lanford_quadratic_shadowing_rate (C:=C) hRate
  filter_upwards [hT.eventually (gt_mem_nhds (lt_min hε (by norm_num : (0:ℝ) < 1/1000)))]
    with m hm
  filter_upwards [hCompare,eventually_ge_atTop m] with n hn hmn
  intro τ hτ t p hp hpR hQC
  let δ := C/(lam^2)^m
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hEq : (21:ℝ)^m*δ=C*(21/lam^2)^m := by
    dsimp only [δ]
    rw [div_pow]
    ring
  have hBudget : (21:ℝ)^m*δ≤(1:ℝ)/1000 := by
    rw [hEq]
    exact (hm.le).trans (min_le_right _ _)
  intro x hx
  have h := hn τ hτ m hmn p δ hδ hp hpR hQC hBudget x hx
  exact (h.trans (hEq.le)).trans (hm.le.trans (min_le_left _ _))

#print axioms LanfordBranchSetup.signed_scaled_trailing_comparison
#print axioms LanfordBranchSetup.signed_scaled_quadratic_entrance_transport

end
end FeigenbaumTangency
