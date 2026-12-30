import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveTerminalStageClosure
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveSineMovingArcs
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveMovingRoot

namespace AutonomousStrange.BaseProjective

open Set Function SeparatedExcursions
open scoped BigOperators
noncomputable section

/-- The unwrapped derivative estimate gives the actual real
difference estimate whenever the fibers are in their common chart. -/
theorem TerminalOverlapStage.directional_difference {ι : Type*} [LinearOrder ι] [OrderBot ι] [Fintype ι]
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
    dist (firstForwardStripCurve α a θ τ x next t) 0 < 1/4 →
    dist (firstBackwardStripCurve α a θ τ y next t) 0 < 1/4 →
    ∃ v, HasDerivAt (firstStripGraphDifference α a θ τ x y next) v t ∧
      |v-(BaseSine.slope (θ t:UnitAddCircle)*dθ+dτ)| ≤ 19*(b⁻¹)^2*stripKickBound dθ dτ := by
  dsimp only
  intro hs hu hFc hBc
  obtain ⟨⟨vF,hF,hFb⟩,⟨vB,hB,hBb⟩⟩ :=
    TerminalOverlapStage.directional_angular b α hb hb₀ hθ hτ hn hratio hx hy hs hu
  exact ⟨vF-vB,(hF.smallAngleLift hFc).sub (hB.smallAngleLift hBc),by
    rw [show vF-vB-(BaseSine.slope (θ t:UnitAddCircle)*dθ+dτ)=
      (vF-(BaseSine.slope (θ t:UnitAddCircle)*dθ+dτ))-vB by ring]
    exact ((abs_sub _ _).trans (add_le_add hFb hBb)).trans_eq (by ring)⟩

/-- The numerical derivative error respects the initial signed
sine branches at every return scale. -/
theorem sine_phase_slope_signed (b τ u v : ℝ) (hb : 24 ≤ b) (hτ : τ∈initialTwistWindow)
    (i : InitialArcLabel) (hu : (u:UnitAddCircle)∈initialArc (initialBandRadius b) τ i)
    (h : |v-BaseSine.slope (u:UnitAddCircle)| ≤ 19*(b⁻¹)^2*(2*Real.pi)) :
    if i.2=true then Real.pi/4≤v else v≤ -Real.pi/4 := by
  have hb₀ : 0 < b := by linarith
  have hInv : b⁻¹ ≤ (1/24:ℝ) := by rw [←one_div]; exact (div_le_iff₀ hb₀).mpr (by linarith)
  have he : |v-BaseSine.slope (u:UnitAddCircle)| ≤ Real.pi/4 := by
    refine h.trans ?_
    have hh := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (inv_nonneg.mpr hb₀.le) hInv 2) (show 0 ≤ 2*Real.pi by positivity)
    nlinarith only [hh,Real.pi_pos]
  have he' := abs_le.mp he
  have hd := initialBandRadius_pos_le hb
  have hcos := initialArc_signed_cosine hd.1.le hd.2 hτ i hu
  have hFirst : (u:UnitAddCircle)∈firstCritical b τ := by
    rw [firstCritical_four_arcs b τ hb hτ]
    exact mem_iUnion.mpr ⟨i,hu⟩
  have hS := firstCritical_explicit_phase_slope b τ hb hτ hFirst
  by_cases hi : i.2=true
  · rw [if_pos hi] at hcos ⊢
    have hp : 0 ≤ BaseSine.slope (u:UnitAddCircle) := by rw [BaseSine.slope,hcos]; positivity
    rw [abs_of_nonneg hp] at hS
    linarith only [hS,he'.1]
  · rw [if_neg hi] at hcos ⊢
    have hp : BaseSine.slope (u:UnitAddCircle) ≤ 0 := by
      rw [BaseSine.slope,hcos]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr (Real.sqrt_nonneg _))
    rw [abs_of_nonpos hp] at hS
    linarith only [hS,he'.2]

/-- The joint estimate in a parent lift gives its signed phase
transversality. -/
theorem TerminalOverlapStage.phase_transverse {ι : Type*} [LinearOrder ι] [OrderBot ι] [Fintype ι]
    (b α τ u : ℝ) (hb : 24 ≤ b) (hτ : τ∈initialTwistWindow)
    {level : ι→Set UnitAddCircle} {size horizon : ι→ℕ}
    {previous parent : Set UnitAddCircle} {split next : ℕ} (hn : 0 < next)
    (hratio : (∑ i, ((size i+2:ℕ):ℝ)/((horizon i+1:ℕ):ℝ)) ≤ 1/30)
    (i : InitialArcLabel) (hArc : (u:UnitAddCircle)∈initialArc (initialBandRadius b) τ i)
    (hu : (u:UnitAddCircle)∈parent)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    TerminalOverlapStage b p level size horizon previous parent split next →
    dist (firstForwardStripCurve α a id (fun _ => τ) x next u) 0 < 1/4 →
    dist (firstBackwardStripCurve α a id (fun _ => τ) y next u) 0 < 1/4 →
    ∃ v, HasDerivAt (firstStripGraphDifference α a id (fun _ => τ) x y next) v u ∧
      (if i.2=true then Real.pi/4≤v else v≤ -Real.pi/4) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  intro hs hF hB
  obtain ⟨v,hv,he⟩ := TerminalOverlapStage.directional_difference b α hb hb₀
    (hasDerivAt_id u) (hasDerivAt_const u τ) hn hratio hx hy hs hu hF hB
  simp only [id_eq,mul_one,add_zero,stripKickBound,abs_one,abs_zero] at he
  exact ⟨v,hv,sine_phase_slope_signed b τ u v hb hτ i hArc he⟩

/-- Signed phase expansion on a convex parent lift. -/
theorem TerminalOverlapStage.oriented_expand {ι : Type*} [LinearOrder ι] [OrderBot ι] [Fintype ι]
    (b α τ : ℝ) (hb : 24 ≤ b) (hτ : τ∈initialTwistWindow)
    {level : ι→Set UnitAddCircle} {size horizon : ι→ℕ}
    {previous parent : Set UnitAddCircle} {split next : ℕ} (hsp : 0 < split) (hn : split < next)
    (hratio : (∑ i, ((size i+2:ℕ):ℝ)/((horizon i+1:ℕ):ℝ)) ≤ 1/30)
    (i : InitialArcLabel) {S : Set ℝ} (hconv : Convex ℝ S)
    (hJ : ∀ u∈S, (u:UnitAddCircle)∈parent)
    (hArc : ∀ u∈S, (u:UnitAddCircle)∈initialArc (initialBandRadius b) τ i)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    let g := firstStripGraphDifference α a id (fun _ => τ) x y next
    TerminalOverlapStage b p level size horizon previous parent split next →
    (∀ u∈closure S, ∀ x∈firstContracting b, ∀ y∈firstExpanding b,
      dist (firstForwardStripCurve α a id (fun _ => τ) x split u) 0 < 1/4 ∧
      dist (firstBackwardStripCurve α a id (fun _ => τ) y split u) 0 < 1/4) →
    ∀ u∈S, ∀ v∈S, u ≤ v →
      Real.pi/4*(v-u) ≤ orientedStripDifference i (g v)-orientedStripDifference i (g u) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let g := firstStripGraphDifference α a id (fun _ => τ) x y next
  let f (u : ℝ) := orientedStripDifference i (g u)
  intro hs hchart
  have hD (u : ℝ) (hu : u∈S) : ∃ v, HasDerivAt f v u ∧ Real.pi/4≤v := by
    obtain ⟨hF,hB⟩ := TerminalOverlapStage.curves_chart_on_closure b α τ hb hsp hn.le hJ
      hs hchart u (subset_closure hu) x hx y hy
    obtain ⟨v,hder,hv⟩ := TerminalOverlapStage.phase_transverse b α τ u hb hτ
      (hsp.trans hn) hratio i (hArc u hu) (hJ u hu) hx hy hs hF hB
    by_cases hi : i.2=true
    · exact ⟨v,by simpa only [f,orientedStripDifference,if_pos hi] using hder,
        by simpa only [if_pos hi] using hv⟩
    · have hh : v ≤ -Real.pi/4 := by simpa only [if_neg hi] using hv
      exact ⟨-v,by simpa only [f,orientedStripDifference,if_neg hi,Pi.neg_apply] using hder.neg,
        by linarith only [hh]⟩
  exact hconv.mul_sub_le_image_sub_of_le_deriv (f := f) (C := Real.pi/4)
    (fun u hu => (hD u hu).choose_spec.1.continuousAt.continuousWithinAt)
    (fun u hu => (hD u (interior_subset hu)).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun u hu => (hD u (interior_subset hu)).choose_spec.1.deriv.symm ▸
      (hD u (interior_subset hu)).choose_spec.2)

#print axioms TerminalOverlapStage.directional_difference
#print axioms TerminalOverlapStage.oriented_expand

end
end AutonomousStrange.BaseProjective
