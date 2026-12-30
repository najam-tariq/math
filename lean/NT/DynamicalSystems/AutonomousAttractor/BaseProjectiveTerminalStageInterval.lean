import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveTerminalStageGeometry

namespace AutonomousStrange.BaseProjective

open Set SeparatedExcursions
open scoped BigOperators
noncomputable section

/-- The ratio-controlled orbit transition gives the joint angular
derivative estimate for any selected return. These are the two
unwrapped derivatives, before choosing a small-angle chart. -/
theorem TerminalOverlapStage.directional_angular {ι : Type*} [LinearOrder ι] [OrderBot ι] [Fintype ι]
    (b α : ℝ) (hb : 24 ≤ b) (hb₀ : 0 < b)
    {θ τ : ℝ→ℝ} {t dθ dτ : ℝ} (hθ : HasDerivAt θ dθ t) (hτ : HasDerivAt τ dτ t)
    {level : ι→Set UnitAddCircle} {size horizon : ι→ℕ}
    {previous parent : Set UnitAddCircle} {split next : ℕ} (hn : 0 < next)
    (hratio : (∑ i, ((size i+2:ℕ):ℝ)/((horizon i+1:ℕ):ℝ)) ≤ 1/30)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    let a := scaleAnisotropy b hb₀
    let p : Parameter := (α,a,τ t)
    TerminalOverlapStage b p level size horizon previous parent split next →
    (θ t:UnitAddCircle)∈parent →
    (∃ v, HasCircleDerivAt (firstForwardStripCurve α a θ τ x next) v t ∧
      |v-(BaseSine.slope (θ t:UnitAddCircle)*dθ+dτ)| ≤ 3*(b⁻¹)^2*stripKickBound dθ dτ) ∧
    (∃ v, HasCircleDerivAt (firstBackwardStripCurve α a θ τ y next) v t ∧
      |v| ≤ 16*(b⁻¹)^2*stripKickBound dθ dτ) := by
  dsimp only
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ t)
  intro hs hu
  have hf := hs.leg false _ (forwardPhaseSeed_mem b p _ next hu hx)
  have hB := hs.leg true _ (backwardPhaseSeed_mem b p _ next hu hy)
  exact ⟨forward_directional_of_suffix b α hb hb₀ hθ hτ hn x
      (hf.suffix_budget_of_ratio_bound hs.scheme hratio) hf.terminalGood,
    backward_directional_of_suffix b α hb hb₀ hθ hτ hn y
      (hB.suffix_budget_of_ratio_bound hs.scheme hratio) hB.terminalGood⟩

/-- The finite-history seed stage gives the exact child lift inside
any parent component. Its only geometric inputs are the shorter
chart and endpoint equations and the preceding mixed phase gap. -/
theorem TerminalOverlapStage.interval_step {ι : Type*} [LinearOrder ι] [OrderBot ι] [Fintype ι]
    (b α τ : ℝ) (hb : 24 ≤ b) (hτ : τ∈initialTwistWindow)
    {level : ι→Set UnitAddCircle} {size horizon : ι→ℕ}
    {previous parent : Set UnitAddCircle} (hopen : IsOpen parent)
    {split next : ℕ} (hsp : 0 < split) (hn : split < next)
    (hratio : (∑ i, ((size i+2:ℕ):ℝ)/((horizon i+1:ℕ):ℝ)) ≤ 1/30)
    (i : InitialArcLabel) {l r : ℝ} (hlr : l < r)
    (hJ : ∀ u∈Ioo l r, (u:UnitAddCircle)∈parent)
    (hArc : ∀ u∈Ioo l r, (u:UnitAddCircle)∈initialArc (initialBandRadius b) τ i)
    {h : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hmix : mixedSeedGap (closure parent) (firstCritical b τ) (α:UnitAddCircle) h split ε) :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    let raw := Ioo l r ∩ ((↑) : ℝ→UnitAddCircle) ⁻¹' (Prod.fst '' criticalOverlap b p parent next)
    let child := Ioo l r ∩ ((↑) : ℝ→UnitAddCircle) ⁻¹' interior (Prod.fst '' criticalOverlap b p parent next)
    TerminalOverlapStage b p level size horizon previous parent split next →
    (∀ u∈Icc l r, ∀ x∈firstContracting b, ∀ y∈firstExpanding b,
      dist (firstForwardStripCurve α a id (fun _ => τ) x split u) 0 < 1/4 ∧
      dist (firstBackwardStripCurve α a id (fun _ => τ) y split u) 0 < 1/4) →
    (if i.2=true then
      firstStripUpperDiff b α a id (fun _ => τ) split l=0 ∧ firstStripLowerDiff b α a id (fun _ => τ) split r=0
      else firstStripLowerDiff b α a id (fun _ => τ) split l=0 ∧ firstStripUpperDiff b α a id (fun _ => τ) split r=0) →
    ∃ s t, s∈Ioo l r ∧ t∈Ioo l r ∧ s < t ∧ raw=Icc s t ∧ child=Ioo s t ∧
      secondOrientedUpper b α a τ next i s=0 ∧ secondOrientedLower b α a τ next i t=0 := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  let S := Ioo l r
  intro hs hchart hsign
  have hcl : closure S=Icc l r := closure_Ioo hlr.ne
  have hchart' (u : ℝ) (hu : u∈closure S) := hchart u (hcl ▸ hu)
  have hF (u : ℝ) (hu : u∈Icc l r) (x : UnitAddCircle) (hx : x∈firstContracting b) :
      forwardSplitFiber p split next (u:UnitAddCircle) x∈interior (firstContracting b) :=
    TerminalOverlapStage.forwardSplit_interior b α τ hb hsp hn hJ hε hmix hs u (hcl.symm ▸ hu) x hx
  have hB (u : ℝ) (hu : u∈Icc l r) (y : UnitAddCircle) (hy : y∈firstExpanding b) :
      backwardSplitFiber p split next (u:UnitAddCircle) y∈firstExpanding b :=
    (hs.splitFibers_on_closure (by linarith) hJ (hcl.symm ▸ hu)
      (interior_subset (firstContracting_half_interior b (by linarith))) hy).2
  refine criticalOverlap_interval_of_parent_strips b α τ a hb parent hopen hsp hn i hlr
    hJ hchart hF hB hsign ?_
  intro x hx y hy
  let g := firstStripGraphDifference α a id (fun _ => τ) x y next
  let f (u : ℝ) := orientedStripDifference i (g u)
  have hD (u : ℝ) (hu : u∈S) : ∃ v, HasDerivAt f v u ∧ Real.pi/4 ≤ v := by
    obtain ⟨⟨vF,hvF,hFb⟩,⟨vB,hvB,hBb⟩⟩ := TerminalOverlapStage.directional_angular
      b α hb hb₀ (hasDerivAt_id u) (hasDerivAt_const u τ) (hsp.trans hn) hratio hx hy hs (hJ u hu)
    obtain ⟨hcF,hcB⟩ := TerminalOverlapStage.curves_chart_on_closure b α τ hb hsp hn.le hJ hs
      hchart' u (subset_closure hu) x hx y hy
    have hder : HasDerivAt g (vF-vB) u := (hvF.smallAngleLift hcF).sub (hvB.smallAngleLift hcB)
    let v := vF-vB
    have he : |v-BaseSine.slope (u:UnitAddCircle)| ≤ 19*(b⁻¹)^2*(2*Real.pi) := by
      simp only [id_eq,mul_one,add_zero,stripKickBound,abs_one,abs_zero] at hFb hBb
      change |vF-vB-BaseSine.slope (u:UnitAddCircle)| ≤ _
      rw [show vF-vB-BaseSine.slope (u:UnitAddCircle)=
        (vF-BaseSine.slope (u:UnitAddCircle))-vB by ring]
      exact ((abs_sub _ _).trans (add_le_add hFb hBb)).trans_eq (by ring)
    have hInv : b⁻¹ ≤ (1/24:ℝ) := by rw [←one_div]; exact (div_le_iff₀ hb₀).mpr (by linarith)
    have he' : |v-BaseSine.slope (u:UnitAddCircle)| ≤ Real.pi/4 := by
      refine he.trans ?_
      have hh := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (inv_nonneg.mpr hb₀.le) hInv 2) (show 0 ≤ 2*Real.pi by positivity)
      nlinarith only [hh,Real.pi_pos]
    have he'' := abs_le.mp he'
    have hd := initialBandRadius_pos_le hb
    have hcos := initialArc_signed_cosine hd.1.le hd.2 hτ i (hArc u hu)
    have hFirst : (u:UnitAddCircle)∈firstCritical b τ := by
      rw [firstCritical_four_arcs b τ hb hτ]
      exact mem_iUnion.mpr ⟨i,hArc u hu⟩
    have hS := firstCritical_explicit_phase_slope b τ hb hτ hFirst
    by_cases hi : i.2=true
    · rw [if_pos hi] at hcos
      have hp : 0 ≤ BaseSine.slope (u:UnitAddCircle) := by rw [BaseSine.slope,hcos]; positivity
      rw [abs_of_nonneg hp] at hS
      exact ⟨v,by simpa only [f,orientedStripDifference,if_pos hi] using hder,
        by linarith only [hS,he''.1]⟩
    · rw [if_neg hi] at hcos
      have hp : BaseSine.slope (u:UnitAddCircle) ≤ 0 := by
        rw [BaseSine.slope,hcos]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr (Real.sqrt_nonneg _))
      rw [abs_of_nonpos hp] at hS
      exact ⟨-v,by simpa only [f,orientedStripDifference,if_neg hi,Pi.neg_apply] using hder.neg,
        by linarith only [hS,he''.2]⟩
  exact strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun u hu => (hD u hu).choose_spec.1.continuousAt.continuousWithinAt)
    (fun u hu => lt_of_lt_of_le (by positivity : 0 < Real.pi/4)
      ((hD u (interior_subset hu)).choose_spec.1.deriv.symm ▸
        (hD u (interior_subset hu)).choose_spec.2))

#print axioms TerminalOverlapStage.directional_angular
#print axioms TerminalOverlapStage.interval_step

end
end AutonomousStrange.BaseProjective
