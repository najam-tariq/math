import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveTerminalStageVelocity

namespace AutonomousStrange.BaseProjective

open Set Function
open scoped BigOperators
noncomputable section

/-- Comparison at a raw common fiber bounds the real graph
difference by the sum of the two strip diameters. The final inverse
band provides the chart for the common fiber itself. -/
theorem TerminalOverlapStage.difference_le_of_fiber_width {ι : Type*}
    [LinearOrder ι] [OrderBot ι] [Fintype ι]
    (b α τ u wF wB : ℝ) (hb : 24 ≤ b)
    {level : ι→Set UnitAddCircle} {size horizon : ι→ℕ}
    {previous parent : Set UnitAddCircle} {split next : ℕ} (hn : 0 < next)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    TerminalOverlapStage b p level size horizon previous parent split next →
    stripFiberWidthLE (criticalForwardStrip b p parent next) wF →
    stripFiberWidthLE (criticalBackwardStrip b p parent next) wB →
    dist (firstForwardStripCurve α a id (fun _ => τ) x next u) 0 < 1/4 →
    dist (firstBackwardStripCurve α a id (fun _ => τ) y next u) 0 < 1/4 →
    (u:UnitAddCircle)∈Prod.fst '' criticalOverlap b p parent next →
    |firstStripGraphDifference α a id (fun _ => τ) x y next u| ≤ wF+wB := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  let f := firstForwardStripCurve α a id (fun _ => τ) x next u
  let g := firstBackwardStripCurve α a id (fun _ => τ) y next u
  intro hs hWF hWB hf hg hu
  obtain ⟨z,hz,he⟩ := hu
  have huP : (u:UnitAddCircle)∈parent := he ▸ criticalOverlap_phase_mem b p _ next hz
  have hstrip := criticalStripCurves_in_strip b α τ a parent hn huP hx hy
  let w := baseReturn p z
  have hw : w∈criticalForwardStrip b p parent next ∩ criticalBackwardStrip b p parent next := by
    rw [criticalStrips_inter_eq_image_overlap b p parent hn]
    exact ⟨z,hz,rfl⟩
  have hphase : w.1=(u:UnitAddCircle)+(α:UnitAddCircle) := congrArg (· + (α:UnitAddCircle)) he
  have hfd := hWF _ hstrip.1 w hw.1 hphase.symm
  have hgd := hWB _ hstrip.2 w hw.2 hphase.symm
  obtain ⟨v,hv,hvw⟩ := hw.2
  have hBand : w.2∈firstExpanding b := by
    have ht := (hs.leg true v hv).terminalGood
    change (((baseReturn p).symm^[next]) v).2∈firstExpanding b at ht
    exact hvw ▸ ht
  have hw₀ : dist w.2 0 < 1/4 :=
    (firstExpanding_dist_zero b hb₀ hBand).trans_lt (firstStripAngleSize_lt_quarter hb)
  change |smallAngleLift f-smallAngleLift g| ≤ _
  rw [show smallAngleLift f-smallAngleLift g =
    (smallAngleLift f-smallAngleLift w.2)-(smallAngleLift g-smallAngleLift w.2) by ring]
  refine (abs_sub _ _).trans ?_
  rw [smallAngleLift_dist_eq hf hw₀,smallAngleLift_dist_eq hg hw₀]
  exact add_le_add hfd hgd

/-- On a convex parent lift, expansion and the common-fiber bound
give the next base diameter without any former nesting chain. -/
theorem TerminalOverlapStage.base_width_on_lift {ι : Type*}
    [LinearOrder ι] [OrderBot ι] [Fintype ι]
    (b α τ : ℝ) (hb : 24 ≤ b) (hτ : τ∈initialTwistWindow)
    {level : ι→Set UnitAddCircle} {size horizon : ι→ℕ}
    {previous parent : Set UnitAddCircle} {split next : ℕ} (hsp : 0 < split) (hn : split < next)
    (hratio : (∑ i, ((size i+2:ℕ):ℝ)/((horizon i+1:ℕ):ℝ)) ≤ 1/30)
    (i : InitialArcLabel) {S : Set ℝ} (hconv : Convex ℝ S)
    (hJ : ∀ u∈S, (u:UnitAddCircle)∈parent)
    (hArc : ∀ u∈S, (u:UnitAddCircle)∈initialArc (initialBandRadius b) τ i) :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    let P := Prod.fst '' criticalOverlap b p parent next
    TerminalOverlapStage b p level size horizon previous parent split next →
    stripFiberWidthLE (criticalForwardStrip b p parent next) ((b⁻¹)^(next/2)/2) →
    stripFiberWidthLE (criticalBackwardStrip b p parent next) ((b⁻¹)^(next/2)/2) →
    (∀ u∈closure S, ∀ x∈firstContracting b, ∀ y∈firstExpanding b,
      dist (firstForwardStripCurve α a id (fun _ => τ) x split u) 0 < 1/4 ∧
      dist (firstBackwardStripCurve α a id (fun _ => τ) y split u) 0 < 1/4) →
    ∀ u∈S, ∀ v∈S, (u:UnitAddCircle)∈P → (v:UnitAddCircle)∈P →
      dist (u:UnitAddCircle) (v:UnitAddCircle) ≤ (8/Real.pi)*(b⁻¹)^(next/2) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let w := (b⁻¹)^(next/2)
  let x : UnitAddCircle := ((1/2:ℝ):UnitAddCircle)
  let y : UnitAddCircle := 0
  let g := firstStripGraphDifference α a id (fun _ => τ) x y next
  have hx : x∈firstContracting b := interior_subset (firstContracting_half_interior b (by linarith))
  have hy : y∈firstExpanding b := interior_subset (firstExpanding_zero_interior b hb₀)
  intro hs hWF hWB hchart u hu v hv huP hvP
  have hdiff := TerminalOverlapStage.oriented_expand b α τ hb hτ hsp hn hratio i hconv hJ hArc hx hy hs hchart
  have hpair (s t : ℝ) (hs' : s∈S) (ht : t∈S) (hst : s≤t)
      (hPs : (s:UnitAddCircle)∈Prod.fst '' criticalOverlap b (α,a,τ) parent next)
      (hPt : (t:UnitAddCircle)∈Prod.fst '' criticalOverlap b (α,a,τ) parent next) :
      Real.pi/4*(t-s) ≤ 2*w := by
    have hgu (z : ℝ) (hz : z∈S) (hzP : (z:UnitAddCircle)∈Prod.fst '' criticalOverlap b (α,a,τ) parent next) :
        |g z|≤w := by
      obtain ⟨hF,hB⟩ := TerminalOverlapStage.curves_chart_on_closure b α τ hb hsp hn.le hJ hs hchart
        z (subset_closure hz) x hx y hy
      exact (TerminalOverlapStage.difference_le_of_fiber_width b α τ z (w/2) (w/2) hb
        (hsp.trans hn) hx hy hs hWF hWB hF hB hzP).trans_eq (by ring)
    have habs (z : ℝ) : |orientedStripDifference i z|=|z| := by
      unfold orientedStripDifference
      split
      · rfl
      · exact abs_neg _
    have h := hdiff s hs' t ht hst
    change Real.pi/4*(t-s) ≤ orientedStripDifference i (g t)-orientedStripDifference i (g s) at h
    refine h.trans ((le_abs_self _).trans ((abs_sub _ _).trans ?_))
    rw [habs,habs]
    exact (add_le_add (hgu t ht hPt) (hgu s hs' hPs)).trans_eq (by ring)
  have hAbs : Real.pi/4*|u-v| ≤ 2*w := by
    rcases le_total v u with huv | huv
    · rw [abs_of_nonneg (sub_nonneg.mpr huv)]
      exact hpair v u hv hu huv hvP huP
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr huv)]
      exact hpair u v hu hv huv huP hvP
  refine (circle_dist_le_lift_dist u v).trans ?_
  change |u-v| ≤ (8/Real.pi)*w
  rw [div_mul_eq_mul_div,le_div_iff₀ Real.pi_pos]
  linarith only [hAbs]

#print axioms TerminalOverlapStage.difference_le_of_fiber_width
#print axioms TerminalOverlapStage.base_width_on_lift

end
end AutonomousStrange.BaseProjective
