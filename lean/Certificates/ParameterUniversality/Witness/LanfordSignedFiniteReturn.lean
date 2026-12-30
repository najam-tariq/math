import Witness.LanfordQuadraticReturnJet
import Witness.LanfordFinitePeriodExclusion
import Witness.LanfordDyadicCenterEquation

namespace FeigenbaumTangency
open Set Function Filter Polynomial
open scoped Topology
noncomputable section

/-- Physical-time second jet, as a function of the map coordinate. -/
def familySecondTimeJet (G : ℝ→ℝ→ℝ) (x : ℝ) : ℝ :=
  deriv (deriv (fun t => G t x)) 0

/-- Apply critical-value normalization before iterating the normalized return. -/
def finiteNormalizedTimeReturn (G : ℝ→ℝ→ℝ) (n : ℕ) (t : ℝ) : ℝ→ℝ :=
  (normalizedRealReturn^[n]) (normalizeCriticalValue (G t))

theorem FeigenbaumMapNormalData.normalizedMapTangent_pairing
    {F : ℝ→ℝ} {K : Set ℝ} {N : (ℝ→ℝ) →ₗ[ℝ] ℝ} {r : ℕ}
    (D : FeigenbaumMapNormalData F K N r) (h : ℝ→ℝ) :
    N (normalizedMapTangent F h)=N h := by
  have hD := D.kills_odd_conjugacy (fun x => x) contDiff_id (fun _ => rfl)
  have he : normalizedMapTangent F h = h-h 0 • (fun x => F x-deriv F x*x) := by
    funext x
    change h x+h 0*(x*deriv F x-F x) = h x-h 0*(F x-deriv F x*x)
    ring
  rw [he,map_sub,map_smul,hD,smul_zero,sub_zero]

/-- The initial normalized acceleration has one smooth even representative,
and every finite return is represented by its precise completed-jet iterate. -/
theorem LanfordBranchSetup.signed_family_acceleration_jets
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U v b : ℝ→ℝ} {a q : ℝ} {Φ : ℝ→ℝ→ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q)
    (hFixed : ∀ x∈Icc (-1:ℝ) 1, F (F (-a*x))= -a*F x)
    (D : AnalyticQuadraticConjugateData F v b Φ)
    (hSmoothV : ContDiff ℝ shapeSmoothOrder v) (hSmoothB : ContDiff ℝ shapeSmoothOrder b) :
    ∃ h : oldSmoothEvenDirections,
      EqOn h.val (normalizedMapTangent F (familySecondTimeJet (oddQuadraticConjugate F v Φ)))
        (Icc (-1:ℝ) 1) ∧
      ∀ n, EqOn (familySecondTimeJet (finiteNormalizedTimeReturn (oddQuadraticConjugate F v Φ) n))
        (((normalizedRealTangentOnDirections B.branch.smoothF B.chart.evenF
          B.branch.critical_value B.real_scale_ne_zero)^[n]) h).val (Icc (-1:ℝ) 1) := by
  let G : ℝ×ℝ→ℝ := fun z => oddQuadraticConjugate F v Φ z.1 z.2
  let J := fun x => velocityBracket v b (F x)
  have hJs : ContDiff ℝ shapeSmoothOrder J :=
    (velocityBracket_smooth hSmoothV hSmoothB).comp B.branch.smoothF
  have hJe : Function.Even J := fun x => congrArg (velocityBracket v b) (B.chart.evenF x)
  obtain ⟨O,_,hO,hA,_⟩ := D.open_chart
  have hG (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) : AnalyticAt ℝ G (0,x) :=
    hA _ (hO ⟨rfl,hx⟩)
  have hCrit (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) :=
    criticalNormalizedFamily_analytic_jet B.branch.smoothF B.branch.critical_value hG D.jet hx
  let h : oldSmoothEvenDirections := ⟨normalizedMapTangent F J,
    normalizedMapTangent_smooth B.branch.smoothF hJs,normalizedMapTangent_even B.chart.evenF hJe,
    normalizedMapTangent_zero B.branch.critical_value⟩
  have hF : EqOn (familySecondTimeJet (oddQuadraticConjugate F v Φ)) J (Icc (-1:ℝ) 1) :=
    fun x hx => (D.jet x hx).second
  refine ⟨h,normalizedMapTangent_on_old hF.symm,fun n x hx => ?_⟩
  rw [B.tangentDirection_iterate_apply]
  exact (normalizedRealReturn_iterate_quadratic_jet B.branch.smoothF
    B.real_scale_ne_zero (B.normalized_return_fixed_of_equation hFixed)
    B.real_tangent_inner_maps.1 B.real_tangent_inner_maps.2 (fun x hx => (hCrit x hx).1)
    (fun x hx => (hCrit x hx).2) n x hx).second

/-- The spectral component of the actual second derivative is
multiplied by exactly λ at each finite normalized return. -/
theorem LanfordBranchSetup.signed_family_second_jet_amplifies
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U v b : ℝ→ℝ} {a q : ℝ} {Φ : ℝ→ℝ→ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q)
    (hFixed : ∀ x∈Icc (-1:ℝ) 1, F (F (-a*x))= -a*F x)
    (D : AnalyticQuadraticConjugateData F v b Φ)
    (hSmoothV : ContDiff ℝ shapeSmoothOrder v) (hSmoothB : ContDiff ℝ shapeSmoothOrder b)
    (N : (ℝ→ℝ) →ₗ[ℝ] ℝ) (hN : FeigenbaumMapNormalData F (realFeigenbaumCantor F a) N 4)
    (L : CompletedOldRealJets 4→L[ℝ] ℝ) (lam : ℝ)
    (hLeft : ∀ z, L (B.realJetLinearReturn 4 z)=lam*L z)
    (hAgree : ∀ h : oldSmoothEvenDirections, N h.val=L (oldRealJetDense 4 h))
    (n : ℕ) :
    N (familySecondTimeJet (finiteNormalizedTimeReturn (oddQuadraticConjugate F v Φ) n)) =
      lam^n*N (familySecondTimeJet (oddQuadraticConjugate F v Φ)) := by
  obtain ⟨h,hInitial,hIter⟩ := B.signed_family_acceleration_jets hFixed D hSmoothV hSmoothB
  let A := B.realJetLinearReturn 4
  let z := oldRealJetDense 4 h
  let U := normalizedRealTangentOnDirections B.branch.smoothF B.chart.evenF
        B.branch.critical_value B.real_scale_ne_zero
  have hEig (m : ℕ) : L ((A^[m]) z)=lam^m*L z := by
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply',hLeft,ih,pow_succ',mul_assoc]
  rw [hN.interval_local _ _ (hIter n),hAgree]
  change L (oldRealJetDense 4 ((U^[n]) h))=_
  rw [← B.realJetLinearReturn_iterate_dense_eq 4 n h]
  change L ((A^[n]) z)=_
  rw [hEig,← hAgree h,hN.interval_local _ _ hInitial,hN.normalizedMapTangent_pairing]

/-- At the certified fixed point the signed analytic family persists
in its second normal jet through every fixed finite return; independently,
no bounded list of raw critical periods can approach time zero. -/
theorem exists_lanford_signed_family_finite_returns :
    ∃ p∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000), lanfordWeightedNewton p=p ∧
      ∃ F a ψ W U q, ∃ B : LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q,
        ∃ (N : (ℝ→ℝ) →ₗ[ℝ] ℝ) (lam : ℝ),
          (7:ℝ)/2≤lam ∧ FeigenbaumMapNormalData F (realFeigenbaumCantor F a) N 4 ∧
          ∀ d : ℝ, d≠0 →
            ∃ ψ' W' U' : ℝ→ℝ,
              SquarePushforwardChart F ψ' W' U' (-a) 1 ∧ TangencyRightBranch F ψ' a ∧
              ∃ (g : ℝ[X]) (b P : ℝ→ℝ) (Φ : ℝ→ℝ→ℝ),
                let v := fun x => g.eval x
                PositiveOddDirection F ψ' (Icc (-a) 1) v b ∧
                AnalyticOnNhd ℝ b (Icc (-a) 1) ∧
                PositiveVelocityFlow (v-b) (-a) 1 P Φ ∧ AnalyticQuadraticConjugateData F v b Φ ∧
                let G := oddQuadraticConjugate F v Φ
                0 < d*N (familySecondTimeJet G) ∧
                (∀ n : ℕ, N (familySecondTimeJet (finiteNormalizedTimeReturn G n)) =
                  lam^n*N (familySecondTimeJet G)) ∧
                (∀ M : ℕ, ∀ᶠ t in 𝓝 (0:ℝ), ∀ n : ℕ, 0<n → n≤M →
                  ¬ IsPeriodicPt (G t) n 0) ∧
                (∀ t : ℝ, G t 0≠0 → ∀ n : ℕ,
                  minimalPeriod (G t) 0=2^(n+1) ↔
                    realReturnScale (G t) n≠0 ∧ finiteNormalizedTimeReturn G n t 1=0) := by
  obtain ⟨p,hp,hFix,F,a,ψ,W,U,q,B,N,L,ell,e,lam,hLam,_,_,_,_,hN,⟨O⟩,hAgree,_,hLeft,hFamilies⟩ :=
    exists_lanford_actual_signed_analytic_tangency
  have hFixed := B.fixed_equation_of_weighted_fixed (Metric.mem_ball.mp hp).le hFix
  refine ⟨p,hp,hFix,F,a,ψ,W,U,q,B,N,lam,hLam,hN,fun d hd => ?_⟩
  obtain ⟨W',ψ',U',C',R',g,b,P,Φ,hDir,hBA,hFlow,hD,hSign⟩ := hFamilies d hd
  exact ⟨ψ',W',U',C',R',g,b,P,Φ,hDir,hBA,hFlow,hD,hSign,
    B.signed_family_second_jet_amplifies hFixed hD hDir.smooth_v hDir.smooth_b N hN L lam hLeft hAgree,
    hD.eventually_no_short_critical_returns O B.branch.scale_lt_one,
    fun _ ht n => exact_dyadic_center_iff_critically_normalized_endpoint ht n⟩

#print axioms LanfordBranchSetup.signed_family_acceleration_jets
#print axioms LanfordBranchSetup.signed_family_second_jet_amplifies
#print axioms exists_lanford_signed_family_finite_returns
end
end FeigenbaumTangency
