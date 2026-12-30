import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveBranchLimit
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveLogLimits

namespace AutonomousStrange.BaseProjective

open Set Filter Function SeparatedExcursions
open scoped Topology
noncomputable section

/-- Normalize a nonzero cocycle vector on its actual projective
line. The sign choice of the representative drops out of the norm. -/
theorem planeStep_norm_on_line (p : Parameter) (θ : UnitAddCircle)
    {v : ℂ} (hv : v≠0) (x : UnitAddCircle) (hx : circleLine v hv=x) :
    ‖planeStep p θ v‖=‖v‖*‖planeStep p θ (representativeVector x)‖ := by
  obtain ⟨a,ha⟩ := exists_real_mul_of_wedge_zero (representativeVector_ne x)
    (wedge_zero_of_circleLine_eq hv (representativeVector_ne x) (hx.trans (representativeVector_line x).symm))
  have he : ‖v‖=‖(a:ℂ)‖ := by rw [ha,norm_mul,representativeVector_norm,mul_one]
  conv_lhs => rw [ha]
  rw [←planeStepCLM_apply,←Complex.real_smul,map_smul,Complex.real_smul,norm_mul,planeStepCLM_apply,he]

set_option maxHeartbeats 550000 in
/-- A forward orbit segment with at most a tenth of its inputs
outside the contracting band has a large plane norm. Projective
contraction here is plane expansion along the same line. -/
theorem forwardPlane_norm_log_of_few_bad (b α τ : ℝ) (hb : 24≤b) (hb₀ : 0 < b)
    (z : Torus) (k : ℕ) :
    let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
    10*badSteps k (forwardGood b p z)≤k →
    ((k/2:ℕ):ℝ)*Real.log b/2 ≤ Real.log ‖planeOrbit p z.1 (representativeVector z.2) k‖ := by
  dsimp only
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let good := forwardGood b p z
  let v (i : ℕ) := planeOrbit p z.1 (representativeVector z.2) i
  let d (i : ℕ) := ‖v i‖⁻¹^2
  have hb₁ : 1 ≤ b := by linarith
  have hv (i : ℕ) : v i≠0 := planeOrbit_ne p z.1 (representativeVector_ne z.2) i
  have hnorm (i : ℕ) : 0<‖v i‖ := norm_pos_iff.mpr (hv i)
  have hfib (i : ℕ) : circleLine (v i) (hv i)=((baseReturn p)^[i] z).2 := by
    have h := baseReturn_planeOrbit p z.1 (representativeVector z.2) (representativeVector_ne z.2) i
    rw [representativeVector_line,Prod.mk.eta] at h
    exact (congrArg Prod.snd h).symm
  let L (i : ℕ) := ‖planeStep p (phaseOrbit p z.1 i)
      (representativeVector (((baseReturn p)^[i]) z).2)‖
  have hL (i : ℕ) : 0 < L i := norm_pos_iff.mpr (planeStep_ne _ _ (representativeVector_ne _))
  have hrec (i : ℕ) : d (i+1)=(L i)⁻¹^2*d i := by
    have hm := planeStep_norm_on_line p (phaseOrbit p z.1 i) (hv i) _ (hfib i)
    change ‖v (i+1)‖=‖v i‖*L i at hm
    change ‖v (i+1)‖⁻¹^2=(L i)⁻¹^2*‖v i‖⁻¹^2
    rw [hm,mul_inv,mul_pow,mul_comm]
  have hgood (i : ℕ) (_ : i < k) (hi : good i) : d (i+1)≤b⁻¹*d i := by
    have hB : b≤L i := firstStep_norm_on_C b hb₀ α τ _ _
      ((representativeAngle_projects _).symm ▸ hi)
    have hinv : (L i)⁻¹≤b⁻¹ := inv_anti₀ hb₀ hB
    have h₁ : (L i)⁻¹≤1 := hinv.trans (inv_le_one_of_one_le₀ hb₁)
    have hh : (L i)⁻¹^2≤b⁻¹ := calc
      _ ≤ (L i)⁻¹*1 := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ ≤ _ := by rw [mul_one]; exact hinv
    rw [hrec]
    exact mul_le_mul_of_nonneg_right hh (by dsimp [d]; positivity)
  have hglob (i : ℕ) (_ : i < k) : d (i+1)≤b^4*d i := by
    have hB : (b⁻¹)^2≤L i := (scaledStep_norm_between b α τ hb₀ hb₁ _ _).1
    have hp : 0 < (b⁻¹)^2 := by positivity
    have hi : (L i)⁻¹ ≤ b^2 := by
      simpa only [←inv_pow,inv_inv] using inv_anti₀ hp hB
    rw [hrec]
    apply mul_le_mul_of_nonneg_right _ (by dsimp [d]; positivity)
    exact (pow_le_pow_left₀ (by positivity) hi 2).trans_eq (by rw [←pow_mul])
  intro hbad
  have hd := excursion_product_half_power b hb₁ k good d (by dsimp [d]; positivity) hbad hgood hglob
  have hd₀ : d 0=1 := by simp only [d,v,planeOrbit,representativeVector_norm,inv_one,one_pow]
  rw [hd₀,mul_one] at hd
  change ‖v k‖⁻¹^2 ≤ (b⁻¹)^(k/2) at hd
  have hl := Real.log_le_log (pow_pos (inv_pos.mpr (hnorm k)) 2) hd
  rw [Real.log_pow,Real.log_pow,Real.log_inv,Real.log_inv] at hl
  linarith only [hl]

/-- Every point of the actual overlap has the stated lower bound
on its backward operator norm for each accessible suffix length. -/
theorem TerminalOverlapStage.backward_log_bound {ι : Type*} [LinearOrder ι] [OrderBot ι] [Fintype ι]
    (b α τ : ℝ) (hb : 24≤b) (hb₀ : 0 < b)
    {level : ι→Set UnitAddCircle} {size horizon : ι→ℕ}
    {previous parent : Set UnitAddCircle} {split n : ℕ}
    (hRatio : (∑ i, ((size i+2:ℕ):ℝ)/((horizon i+1:ℕ):ℝ)) ≤ 1/30) :
    let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
    TerminalOverlapStage b p level size horizon previous parent split n →
    ∀ k≤n-1, ∀ z∈closure (criticalOverlap b p parent n),
      ((k/2:ℕ):ℝ)*Real.log b/2≤backwardLogCost p k z.1 := by
  dsimp only
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  intro D k hk
  refine closure_minimal ?_ (isClosed_le continuous_const ((backwardLogCost_continuous p k).comp continuous_fst))
  intro z hz
  obtain ⟨u,hu,he⟩ := hz.1
  let a := ((baseReturn p)^[n-1-k]) u
  have ha (i : ℕ) : ((baseReturn p)^[i]) a=((baseReturn p)^[n-1-k+i]) u := by
    dsimp [a]
    rw [add_comm (n-1-k) i,iterate_add_apply]
  have hEnd : ((baseReturn p)^[k]) a=z := by
    rw [ha,show n-1-k+k=n-1 by omega]
    exact he
  have hbCount := (D.leg false u hu).suffix_budget_of_ratio_bound D.scheme hRatio k hk
  have hbCount' : 10*badSteps k (forwardGood b p a)≤k := by
    have hEq : forwardGood b p a=fun i => itineraryGood b p u false (thirdLegEnd n false-k+i) := by
      funext i
      simp only [itineraryGood,thirdLegEnd,Bool.false_eq_true,if_false,forwardGood,ha]
    simpa only [hEq] using hbCount
  have hg := forwardPlane_norm_log_of_few_bad b α τ hb hb₀ a k hbCount'
  have hOp := (planeOrbitCLM p a.1 k).le_opNorm (representativeVector a.2)
  rw [representativeVector_norm,mul_one,planeOrbitCLM_apply] at hOp
  have hShift : phaseOrbit p a.1 k=z.1 :=
    (baseReturn_first_iterate p a k).symm.trans (congrArg Prod.fst hEnd)
  have hNorm := terminal_backward_norm_eq_forward p a.1 k
  rw [hShift] at hNorm
  change _ ≤ Real.log ‖planeBackOrbitCLM p z.1 k‖
  rw [hNorm]
  exact hg.trans (Real.log_le_log (norm_pos_iff.mpr
    (planeOrbit_ne p a.1 (representativeVector_ne a.2) k)) hOp)

theorem ScheduledLayer.path_backward_growth {b α σ : ℝ} {hb : 0 < b} {c : ℝ}
    {A S M L : ℕ} (P : ScheduleParameters b α σ c A S)
    (X : ScheduledLayer b α hb c A M L 0) {τ : ℝ}
    (path : (j : ℕ)→Fin (X.run P j).count)
    (hPath : ∀ j, τ∈((X.run P j).interval (path j)).carrier)
    (hNext : ∀ j, ((X.run P j).interval (path j)).state.IsChild
      ((X.run P (j+1)).interval (path (j+1))).state) :
    let p : Parameter := (α,scaleAnisotropy b hb,τ)
    ∃ θ : UnitAddCircle, ∀ k, ((k/2:ℕ):ℝ)*Real.log b/2≤backwardLogCost p k θ := by
  dsimp only
  obtain ⟨hTime,z,hz⟩ := X.path_limit_overlap P path hPath hNext
  let D (j : ℕ) := ((X.run P j).interval (path j)).state
  refine ⟨z.1,fun k => ?_⟩
  obtain ⟨j,hj⟩ := ((tendsto_atTop.1 hTime (k+1))).exists
  change k+1≤(D j).next at hj
  have hRatio := ((D j).ratios).trans (scheduledRatioBudget_le j)
  exact TerminalOverlapStage.backward_log_bound b α τ P.base hb hRatio ((D j).history.stage τ (hPath j))
    k (by omega) z (mem_iInter.mp hz j)

#print axioms planeStep_norm_on_line
#print axioms forwardPlane_norm_log_of_few_bad
#print axioms TerminalOverlapStage.backward_log_bound
#print axioms ScheduledLayer.path_backward_growth

end
end AutonomousStrange.BaseProjective
