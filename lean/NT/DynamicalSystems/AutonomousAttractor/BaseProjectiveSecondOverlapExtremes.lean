import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveSecondBaseWidth
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace AutonomousStrange.BaseProjective

open Set Function Filter
open scoped Topology
noncomputable section

theorem secondCurves_small_on_parentClosure (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m L : ℕ} (hM : 0 < M) (hm : M < m)
    (i : InitialArcLabel) {u : ℝ} {x y : UnitAddCircle}
    (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    SecondOverlapOrbitControl b p M m L → u∈closure (firstHigherArcLift b p M i) →
    dist (firstForwardStripCurve α a id (fun _ => τ) x m u) 0 < 1/4 ∧
    dist (firstBackwardStripCurve α a id (fun _ => τ) y m u) 0 < 1/4 := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  intro hc hu
  have ha := firstHigherArcLift_closure_subset b α τ hb hτ hM hc.initial i hu
  have hC : (u:UnitAddCircle)∈firstCritical b τ := by
    rw [firstCritical_four_arcs b τ hb hτ]
    exact mem_iUnion.mpr ⟨i,u,ha,rfl⟩
  obtain ⟨hx',hy'⟩ := secondStrip_splitFibers_mem_on_closure b p (by linarith) hm hM hc i hu hx hy
  obtain ⟨hF,hB⟩ := secondStripCurves_factor α a τ hM hm.le u x y
  rw [hF,hB]
  exact ⟨firstForwardStripCurve_dist_zero_lt b hb hb₀ α id (fun _ => τ) hx' hM hτ hC hc.initial,
    firstBackwardStripCurve_dist_zero_lt b hb hb₀ α id (fun _ => τ) hy' M hC hc.initial⟩

/-- A full ordinary forward step before the split makes its band
membership strict, even at an endpoint of the parent interval. -/
theorem forwardSplitFiber_mem_interior_on_parentClosure (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m L : ℕ} (hM : 0 < M) (hm : M < m)
    (hL : 2*M+1 ≤ L) (i : InitialArcLabel) {u : ℝ}
    {x : UnitAddCircle} (hx : x∈firstContracting b) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    SecondOverlapOrbitControl b p M m L → u∈closure (firstHigherArcLift b p M i) →
    forwardSplitFiber p M m (u:UnitAddCircle) x∈interior (firstContracting b) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let F := baseReturn p
  let k := m-M-1
  let S := firstHigherArcLift b p M i
  let Z (s : ℝ) := forwardPhaseSeed p m (s:UnitAddCircle) x
  intro hc hu
  have hk : k < m-1 := by dsimp only [k]; omega
  have ha := firstHigherArcLift_closure_subset b α τ hb hτ hM hc.initial i hu
  have hC : (u:UnitAddCircle)∈firstCritical b τ := by
    rw [firstCritical_four_arcs b τ hb hτ]
    exact mem_iUnion.mpr ⟨i,u,ha,rfl⟩
  have hSeedPhase (s : ℝ) : phaseOrbit p (Z s).1 (m-1)=(s:UnitAddCircle) := by
    simp only [Z,forwardPhaseSeed,phaseOrbit,backPhaseOrbit,sub_add_cancel]
  have hOrd : ¬forwardMark b p (Z u) k := by
    intro h
    have hlast : forwardMark b p (Z u) (m-1) := by
      change phaseOrbit p (Z u).1 (m-1)∈firstCritical b τ
      rwa [hSeedPhase]
    have hgap := forwardMark_spaced b p (Z u) hc.initialLong hk h hlast
    dsimp only [k] at hgap
    omega
  let G (s : ℝ) := ((F^[k]) (Z s)).2
  have hgC : Continuous G :=
    continuous_snd.comp ((F.continuous.iterate _).comp
      (((AddCircle.continuous_mk' (1:ℝ)).sub continuous_const).prodMk continuous_const))
  have hSub : S ⊆ G ⁻¹' firstContracting b := by
    intro s hs
    have hseed := forwardPhaseSeed_mem b p _ m hs.2 hx
    have hlast : forwardMark b p (Z s) (m-1) := by
      change phaseOrbit p (Z s).1 (m-1)∈firstCritical b τ
      rw [hSeedPhase]
      exact firstHigherCritical_subset_initial b p M hs.2
    exact hc.forward_recovered (Z s) hseed k hk.le (fun j hj hjm => by
      have hgap := forwardMark_spaced b p (Z s) hc.initialLong (hj.trans hk) hjm hlast
      dsimp only [k] at hj ⊢
      omega)
  have hpre : G u∈firstContracting b :=
    closure_minimal hSub ((firstScale_closed_regions b (by linarith)).2.1.preimage hgC) hu
  have hpost := firstScale_trapping_interior b hb₀ (by linarith) α τ
    (phaseOrbit p (Z u).1 k) (G u) hOrd
    (firstContracting_subset_not_expanding (by linarith) hpre)
  change (((baseReturn p)^[m-M]) (Z u)).2∈interior (firstContracting b)
  rw [show m-M=k+1 by dsimp only [k]; omega]
  have hstep := baseReturn_succ_fiber p (Z u).1 (Z u).2 k
  rw [Prod.mk.eta] at hstep
  rw [hstep]
  exact hpost

/-- The actual m-step graphs are increasing in the real seed coordinates
on the old contracting and expanding seed intervals. -/
theorem secondStrip_seed_lifts_strictMono (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m L : ℕ} (hM : 0 < M) (hm : M < m)
    (i : InitialArcLabel) {u : ℝ} :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    SecondOverlapOrbitControl b p M m L → u∈closure (firstHigherArcLift b p M i) →
    StrictMonoOn
      (fun s : ℝ => smallAngleLift (firstForwardStripCurve α a id (fun _ => τ) (s:UnitAddCircle) m u))
      (contractingSeedLift b) ∧
    StrictMonoOn
      (fun s : ℝ => smallAngleLift (firstBackwardStripCurve α a id (fun _ => τ) (s:UnitAddCircle) m u))
      (expandingSeedLift b) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  have hb₁ : 1 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  let F (s : ℝ) := firstForwardStripCurve α a id (fun _ => τ) (s:UnitAddCircle) m u
  let B (s : ℝ) := firstBackwardStripCurve α a id (fun _ => τ) (s:UnitAddCircle) m u
  intro hc hu
  have harcs := firstScale_arc_realization b hb₁
  have hx : ((1/2:ℝ):UnitAddCircle)∈firstContracting b :=
    interior_subset (firstContracting_half_interior b hb₁)
  have hy : (0:UnitAddCircle)∈firstExpanding b :=
    interior_subset (firstExpanding_zero_interior b hb₀)
  have hF (s : ℝ) (hs : s∈contractingSeedLift b) :
      ∃ d>0, HasDerivAt (fun v => smallAngleLift (F v)) d s := by
    obtain ⟨d,hd,hD⟩ := forwardSeed_deriv_pos p
      ((u-((m-1:ℕ):ℝ)*α:ℝ):UnitAddCircle) m s
    change HasCircleDerivAt F d s at hD
    have hs' : (s:UnitAddCircle)∈firstContracting b := harcs.2 ▸ ⟨s,hs,rfl⟩
    exact ⟨d,hd,hD.smallAngleLift (secondCurves_small_on_parentClosure b α τ hb hτ hM hm i hs' hy hc hu).1⟩
  have hB (s : ℝ) (hs : s∈expandingSeedLift b) :
      ∃ d>0, HasDerivAt (fun v => smallAngleLift (B v)) d s := by
    obtain ⟨d,hd,hD⟩ := backwardSeed_deriv_pos p
      ((u+((m+1:ℕ):ℝ)*α:ℝ):UnitAddCircle) m s
    change HasCircleDerivAt B d s at hD
    have hs' : (s:UnitAddCircle)∈firstExpanding b := harcs.1 ▸ ⟨s,hs,rfl⟩
    exact ⟨d,hd,hD.smallAngleLift (secondCurves_small_on_parentClosure b α τ hb hτ hM hm i hx hs' hc hu).2⟩
  constructor
  · exact strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs => (hF s hs).choose_spec.2.continuousAt.continuousWithinAt)
      (fun s hs => (hF s (interior_subset hs)).choose_spec.2.deriv.symm ▸
        (hF s (interior_subset hs)).choose_spec.1)
  · exact strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs => (hB s hs).choose_spec.2.continuousAt.continuousWithinAt)
      (fun s hs => (hB s (interior_subset hs)).choose_spec.2.deriv.symm ▸
        (hB s (interior_subset hs)).choose_spec.1)

/-- Every actual second graph difference lies between the two graphs
formed by the extreme seed pairs. -/
theorem secondStrip_difference_between_extremes (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m L : ℕ} (hM : 0 < M) (hm : M < m)
    (i : InitialArcLabel) {u : ℝ} {x y : UnitAddCircle}
    (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    let g := firstStripGraphDifference α a id (fun _ => τ) x y m u
    SecondOverlapOrbitControl b p M m L → u∈closure (firstHigherArcLift b p M i) →
    firstStripLowerDiff b α a id (fun _ => τ) m u ≤ g ∧
      g ≤ firstStripUpperDiff b α a id (fun _ => τ) m u := by
  dsimp only
  intro hc hu
  have harr := firstScale_arc_realization b (by linarith)
  rw [harr.2] at hx
  rw [harr.1] at hy
  obtain ⟨s,hs,rfl⟩ := hx
  obtain ⟨t,ht,rfl⟩ := hy
  obtain ⟨hF,hB⟩ := secondStrip_seed_lifts_strictMono b α τ hb hτ hM hm i hc hu
  have hcc := hs.1.trans hs.2
  have hee := ht.1.trans ht.2
  exact ⟨sub_le_sub (hF.monotoneOn (left_mem_Icc.mpr hcc) hs hs.1)
    (hB.monotoneOn ht (right_mem_Icc.mpr hee) ht.2),
    sub_le_sub (hF.monotoneOn hs (right_mem_Icc.mpr hcc) hs.2)
    (hB.monotoneOn (left_mem_Icc.mpr hee) ht ht.1)⟩

/-- Interior membership of the split forward seed upgrades the old
weak bracket to a strict bracket, for every long seed pair. -/
theorem secondStrip_diff_strictly_inside_short_extremes (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m L : ℕ} (hM : 0 < M) (hm : M < m)
    (hL : 2*M+1 ≤ L) (i : InitialArcLabel) {u : ℝ} {x y : UnitAddCircle}
    (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    let g := firstStripGraphDifference α a id (fun _ => τ) x y m u
    SecondOverlapOrbitControl b p M m L → u∈closure (firstHigherArcLift b p M i) →
    firstStripLowerDiff b α a id (fun _ => τ) M u < g ∧
      g < firstStripUpperDiff b α a id (fun _ => τ) M u := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  let x' := forwardSplitFiber p M m (u:UnitAddCircle) x
  let y' := backwardSplitFiber p M m (u:UnitAddCircle) y
  intro hc hu
  have hxi : x'∈interior (firstContracting b) :=
    forwardSplitFiber_mem_interior_on_parentClosure b α τ hb hτ hM hm hL i hx hc hu
  have hy' : y'∈firstExpanding b :=
    (secondStrip_splitFibers_mem_on_closure b p (by linarith) hm hM hc i hu hx hy).2
  have hC : (u:UnitAddCircle)∈firstCritical b τ := by
    have ha := firstHigherArcLift_closure_subset b α τ hb hτ hM hc.initial i hu
    rw [firstCritical_four_arcs b τ hb hτ]
    exact mem_iUnion.mpr ⟨i,u,ha,rfl⟩
  obtain ⟨r,hr⟩ := QuotientAddGroup.mk_surjective x'
  let f (s : ℝ) := firstStripGraphDifference α a id (fun _ => τ) (s:UnitAddCircle) y' M u
  have hopen : IsOpen (((↑) : ℝ→UnitAddCircle) ⁻¹' interior (firstContracting b)) :=
    isOpen_interior.preimage (AddCircle.continuous_mk' (1:ℝ))
  have hr' : (r:UnitAddCircle)∈interior (firstContracting b) := hr.symm ▸ hxi
  have hn0 : ∀ᶠ (s : ℝ) in 𝓝 r, (s:UnitAddCircle)∈interior (firstContracting b) :=
    hopen.mem_nhds (show r∈((↑) : ℝ→UnitAddCircle) ⁻¹' interior (firstContracting b) from hr')
  have hn : ∀ᶠ (s : ℝ) in 𝓝 r, (s:UnitAddCircle)∈firstContracting b :=
    hn0.mono (fun _ h => interior_subset h)
  have hl : ∀ᶠ s in 𝓝 r, firstStripLowerDiff b α a id (fun _ => τ) M u ≤ f s :=
    hn.mono (fun _ h => (firstStrip_difference_between_extremes b α τ hb hτ hM hc.initial hC h hy').1)
  have hh : ∀ᶠ s in 𝓝 r, f s ≤ firstStripUpperDiff b α a id (fun _ => τ) M u :=
    hn.mono (fun _ h => (firstStrip_difference_between_extremes b α τ hb hτ hM hc.initial hC h hy').2)
  obtain ⟨d,hd,hD⟩ := forwardSeed_deriv_pos p
    ((u-((M-1:ℕ):ℝ)*α:ℝ):UnitAddCircle) M r
  have hD' : HasDerivAt f d r := by
    let F (s : ℝ) := firstForwardStripCurve α a id (fun _ => τ) (s:UnitAddCircle) M u
    change HasCircleDerivAt F d r at hD
    have hs := firstForwardStripCurve_dist_zero_lt b hb hb₀ α id (fun _ => τ)
      (interior_subset hr') hM hτ hC hc.initial
    exact (hD.smallAngleLift hs).sub_const _
  have hlo : firstStripLowerDiff b α a id (fun _ => τ) M u < f r := by
    apply lt_of_le_of_ne hl.self_of_nhds
    intro he
    have hmin : IsLocalMin f r := by rwa [he] at hl
    exact hd.ne' (hmin.hasDerivAt_eq_zero hD')
  have hhi : f r < firstStripUpperDiff b α a id (fun _ => τ) M u := by
    apply lt_of_le_of_ne hh.self_of_nhds
    intro he
    have hmax : IsLocalMax f r := by rwa [←he] at hh
    exact hd.ne' (hmax.hasDerivAt_eq_zero hD')
  have hf : f r=firstStripGraphDifference α a id (fun _ => τ) x y m u := by
    obtain ⟨hF,hB⟩ := secondStripCurves_factor α a τ hM hm.le u x y
    change firstStripGraphDifference α a id (fun _ => τ) (r:UnitAddCircle) y' M u=_
    unfold firstStripGraphDifference
    rw [hr,hF,hB]
  exact ⟨hlo.trans_eq hf,hf.symm.trans_lt hhi⟩

#print axioms forwardSplitFiber_mem_interior_on_parentClosure
#print axioms secondStrip_seed_lifts_strictMono
#print axioms secondStrip_difference_between_extremes
#print axioms secondStrip_diff_strictly_inside_short_extremes

end
end AutonomousStrange.BaseProjective
