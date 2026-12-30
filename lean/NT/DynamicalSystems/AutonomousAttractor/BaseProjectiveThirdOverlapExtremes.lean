import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveThirdSplitInterior

namespace AutonomousStrange.BaseProjective

open Set Function Filter
open scoped Topology
noncomputable section

/-- Both long graphs stay in the common small-angle chart up to
each endpoint of the closed second lift. -/
theorem thirdCurves_small_on_parentClosure (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n L H : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n)
    (i : InitialArcLabel) {u : ℝ} :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    ThirdOverlapOrbitControl b p M m n L H → u∈closure (secondHigherArcLift b p M m i) →
    ∀ x∈firstContracting b, ∀ y∈firstExpanding b,
      dist (firstForwardStripCurve α a id (fun _ => τ) x n u) 0 < 1/4 ∧
      dist (firstBackwardStripCurve α a id (fun _ => τ) y n u) 0 < 1/4 := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  intro hc hu x hx y hy
  obtain ⟨hF,hB⟩ := secondStripCurves_factor α a τ (by omega : 0 < m) hn.le u x y
  obtain ⟨hx',hy'⟩ := thirdStrip_splitFibers_mem_on_closure b p (by linarith) hc i hu hx hy
  rw [hF,hB]
  exact secondCurves_small_on_parentClosure b α τ hb hτ hM hm i hx' hy' hc.earlier
    (closure_mono inter_subset_left hu)

/-- The actual graphs are increasing in the real seed coordinates
on the contracting and expanding seed intervals. -/
theorem strip_seed_lifts_strictMono (b α τ : ℝ) (a : Pos) (hb : 1 < b) {m : ℕ} (u : ℝ)
    (hsmall : ∀ x∈firstContracting b, ∀ y∈firstExpanding b,
      dist (firstForwardStripCurve α a id (fun _ => τ) x m u) 0 < 1/4 ∧
      dist (firstBackwardStripCurve α a id (fun _ => τ) y m u) 0 < 1/4) :
    StrictMonoOn
      (fun s : ℝ => smallAngleLift (firstForwardStripCurve α a id (fun _ => τ) (s:UnitAddCircle) m u))
      (contractingSeedLift b) ∧
    StrictMonoOn
      (fun s : ℝ => smallAngleLift (firstBackwardStripCurve α a id (fun _ => τ) (s:UnitAddCircle) m u))
      (expandingSeedLift b) := by
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,a,τ)
  let F (s : ℝ) := firstForwardStripCurve α a id (fun _ => τ) (s:UnitAddCircle) m u
  let B (s : ℝ) := firstBackwardStripCurve α a id (fun _ => τ) (s:UnitAddCircle) m u
  have harcs := firstScale_arc_realization b hb
  have hx : ((1/2:ℝ):UnitAddCircle)∈firstContracting b :=
    interior_subset (firstContracting_half_interior b hb)
  have hy : (0:UnitAddCircle)∈firstExpanding b :=
    interior_subset (firstExpanding_zero_interior b hb₀)
  have hF (s : ℝ) (hs : s∈contractingSeedLift b) :
      ∃ d>0, HasDerivAt (fun v => smallAngleLift (F v)) d s := by
    obtain ⟨d,hd,hD⟩ := forwardSeed_deriv_pos p
      ((u-((m-1:ℕ):ℝ)*α:ℝ):UnitAddCircle) m s
    change HasCircleDerivAt F d s at hD
    have hs' : (s:UnitAddCircle)∈firstContracting b := harcs.2 ▸ ⟨s,hs,rfl⟩
    exact ⟨d,hd,hD.smallAngleLift (hsmall _ hs' _ hy).1⟩
  have hB (s : ℝ) (hs : s∈expandingSeedLift b) :
      ∃ d>0, HasDerivAt (fun v => smallAngleLift (B v)) d s := by
    obtain ⟨d,hd,hD⟩ := backwardSeed_deriv_pos p
      ((u+((m+1:ℕ):ℝ)*α:ℝ):UnitAddCircle) m s
    change HasCircleDerivAt B d s at hD
    have hs' : (s:UnitAddCircle)∈firstExpanding b := harcs.1 ▸ ⟨s,hs,rfl⟩
    exact ⟨d,hd,hD.smallAngleLift (hsmall _ hx _ hs').2⟩
  constructor
  · exact strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs => (hF s hs).choose_spec.2.continuousAt.continuousWithinAt)
      (fun s hs => (hF s (interior_subset hs)).choose_spec.2.deriv.symm ▸
        (hF s (interior_subset hs)).choose_spec.1)
  · exact strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs => (hB s hs).choose_spec.2.continuousAt.continuousWithinAt)
      (fun s hs => (hB s (interior_subset hs)).choose_spec.2.deriv.symm ▸
        (hB s (interior_subset hs)).choose_spec.1)

/-- Every actual graph difference lies between the two graphs
formed by the extreme seed pairs. -/
theorem strip_difference_between_extremes (b α τ : ℝ) (a : Pos) (hb : 1 < b)
    {m : ℕ} {u : ℝ}
    (hsmall : ∀ x∈firstContracting b, ∀ y∈firstExpanding b,
      dist (firstForwardStripCurve α a id (fun _ => τ) x m u) 0 < 1/4 ∧
      dist (firstBackwardStripCurve α a id (fun _ => τ) y m u) 0 < 1/4)
    {x y : UnitAddCircle}
    (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    let g := firstStripGraphDifference α a id (fun _ => τ) x y m u
    firstStripLowerDiff b α a id (fun _ => τ) m u ≤ g ∧
      g ≤ firstStripUpperDiff b α a id (fun _ => τ) m u := by
  dsimp only
  have harr := firstScale_arc_realization b (by linarith)
  rw [harr.2] at hx
  rw [harr.1] at hy
  obtain ⟨s,hs,rfl⟩ := hx
  obtain ⟨t,ht,rfl⟩ := hy
  obtain ⟨hF,hB⟩ := strip_seed_lifts_strictMono b α τ a hb u hsmall
  have hcc := hs.1.trans hs.2
  have hee := ht.1.trans ht.2
  exact ⟨sub_le_sub (hF.monotoneOn (left_mem_Icc.mpr hcc) hs hs.1)
    (hB.monotoneOn ht (right_mem_Icc.mpr hee) ht.2),
    sub_le_sub (hF.monotoneOn hs (right_mem_Icc.mpr hcc) hs.2)
    (hB.monotoneOn (left_mem_Icc.mpr hee) ht ht.1)⟩

/-- A forward seed interior to the original contracting arc never
attains either of the two strip extrema, whatever its inverse seed. -/
theorem strip_difference_strict_of_forward_interior (b α τ : ℝ) (a : Pos) (hb : 1 < b)
    {m : ℕ} {u : ℝ}
    (hsmall : ∀ x∈firstContracting b, ∀ y∈firstExpanding b,
      dist (firstForwardStripCurve α a id (fun _ => τ) x m u) 0 < 1/4 ∧
      dist (firstBackwardStripCurve α a id (fun _ => τ) y m u) 0 < 1/4)
    {x y : UnitAddCircle} (hx : x∈interior (firstContracting b)) (hy : y∈firstExpanding b) :
    let g := firstStripGraphDifference α a id (fun _ => τ) x y m u
    firstStripLowerDiff b α a id (fun _ => τ) m u < g ∧
      g < firstStripUpperDiff b α a id (fun _ => τ) m u := by
  dsimp only
  let p : Parameter := (α,a,τ)
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective x
  let f (s : ℝ) := firstStripGraphDifference α a id (fun _ => τ) (s:UnitAddCircle) y m u
  have hopen : IsOpen (((↑) : ℝ→UnitAddCircle) ⁻¹' interior (firstContracting b)) :=
    isOpen_interior.preimage (AddCircle.continuous_mk' (1:ℝ))
  have hn₀ : ∀ᶠ (s : ℝ) in 𝓝 r, (s:UnitAddCircle)∈interior (firstContracting b) :=
    hopen.mem_nhds (show r∈((↑) : ℝ→UnitAddCircle) ⁻¹' interior (firstContracting b) from hx)
  have hn : ∀ᶠ (s : ℝ) in 𝓝 r, (s:UnitAddCircle)∈firstContracting b :=
    hn₀.mono (fun _ h => interior_subset h)
  have hl : ∀ᶠ s in 𝓝 r, firstStripLowerDiff b α a id (fun _ => τ) m u ≤ f s :=
    hn.mono (fun _ h => (strip_difference_between_extremes b α τ a hb hsmall h hy).1)
  have hh : ∀ᶠ s in 𝓝 r, f s ≤ firstStripUpperDiff b α a id (fun _ => τ) m u :=
    hn.mono (fun _ h => (strip_difference_between_extremes b α τ a hb hsmall h hy).2)
  obtain ⟨d,hd,hD⟩ := forwardSeed_deriv_pos p
    ((u-((m-1:ℕ):ℝ)*α:ℝ):UnitAddCircle) m r
  have hD' : HasDerivAt f d r := by
    let F (s : ℝ) := firstForwardStripCurve α a id (fun _ => τ) (s:UnitAddCircle) m u
    change HasCircleDerivAt F d r at hD
    exact (hD.smallAngleLift (hsmall _ (interior_subset hx) _ hy).1).sub_const _
  constructor
  · apply lt_of_le_of_ne hl.self_of_nhds
    intro he
    have hmin : IsLocalMin f r := by rwa [he] at hl
    exact hd.ne' (hmin.hasDerivAt_eq_zero hD')
  · apply lt_of_le_of_ne hh.self_of_nhds
    intro he
    have hmax : IsLocalMax f r := by rwa [←he] at hh
    exact hd.ne' (hmax.hasDerivAt_eq_zero hD')

/-- Every third graph difference lies strictly between the second
extreme graphs, including both closed parent endpoints. -/
theorem thirdStrip_diff_strictly_inside_short_extremes (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n L H : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n)
    (hL : 7*(M+2) ≤ L) (hH : 2*m+2*M+2 ≤ H) (i : InitialArcLabel)
    {u : ℝ} {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    let g := firstStripGraphDifference α a id (fun _ => τ) x y n u
    ThirdOverlapOrbitControl b p M m n L H → u∈closure (secondHigherArcLift b p M m i) →
    firstStripLowerDiff b α a id (fun _ => τ) m u < g ∧
      g < firstStripUpperDiff b α a id (fun _ => τ) m u := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  intro hc hu
  have hx' := thirdForwardSplit_mem_interior_on_parentClosure b α τ hb hτ hM hm hn hL hH i hx hc hu
  have hy' := (thirdStrip_splitFibers_mem_on_closure b p (by linarith) hc i hu hx hy).2
  obtain ⟨hF,hB⟩ := secondStripCurves_factor α a τ (by omega : 0 < m) hn.le u x y
  unfold firstStripGraphDifference
  rw [hF,hB]
  exact strip_difference_strict_of_forward_interior b α τ a (by linarith)
    (fun _ hs _ ht => secondCurves_small_on_parentClosure b α τ hb hτ hM hm i hs ht hc.earlier
      (closure_mono inter_subset_left hu)) hx' hy'

#print axioms thirdCurves_small_on_parentClosure
#print axioms strip_seed_lifts_strictMono
#print axioms strip_difference_between_extremes
#print axioms strip_difference_strict_of_forward_interior
#print axioms thirdStrip_diff_strictly_inside_short_extremes

end
end AutonomousStrange.BaseProjective
