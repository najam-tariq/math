import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveScheduledCleanProbes

namespace AutonomousStrange.BaseProjective

open Set Filter Function MeasureTheory TopologicalSpace
open scoped Topology ENNReal
noncomputable section

/-- Ergodicity makes a positive measurable target recur arbitrarily
late from almost every starting point. The set of points with
some future hit is backwards-invariant up to inclusion. -/
theorem ae_frequently_visits_of_ergodic {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] {F : Y→Y} (hF : Ergodic F μ)
    {T : Set Y} (hT : MeasurableSet T) (hpos : 0<μ T) :
    ∀ᵐ y ∂μ, ∃ᶠ n : ℕ in atTop, (F^[n]) y∈T := by
  let S : Set Y := ⋃ n : ℕ, (F^[n]) ⁻¹' T
  have hs : MeasurableSet S :=
    MeasurableSet.iUnion fun n => hT.preimage (hF.measurable.iterate n)
  have hs' : F ⁻¹' S⊆S := by
    intro y hy
    obtain ⟨n,hn⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨n+1,by simpa only [mem_preimage,iterate_succ_apply] using hn⟩
  have hHit : ∀ᵐ y ∂μ, y∈S := by
    rcases hF.ae_empty_or_univ_of_preimage_ae_le hs.nullMeasurableSet (Eventually.of_forall hs') with he | he
    · have hZero : μ S=0 := (measure_congr he).trans measure_empty
      have hSub : T⊆S := fun y hy => mem_iUnion.mpr ⟨0,hy⟩
      exact (hpos.ne' (measure_mono_null hSub hZero)).elim
    · exact he.mono fun y hy => (Iff.of_eq hy).mpr (mem_univ y)
  have hAll : ∀ᵐ y ∂μ, ∀ m : ℕ, (F^[m]) y∈S :=
    ae_all_iff.2 fun m => (hF.toMeasurePreserving.iterate m).quasiMeasurePreserving.ae hHit
  filter_upwards [hAll] with y hy
  apply frequently_atTop.2
  intro m
  obtain ⟨n,hn⟩ := mem_iUnion.mp (hy m)
  exact ⟨n+m,by omega,by simpa only [mem_preimage,iterate_add_apply] using hn⟩

/-- A single conull set of starting phases visits all positive
open probes avoiding a member of a countable family of measurable
exclusions. Countably many basis elements suffice even though the
probes themselves range over all open sets. -/
theorem ae_frequently_visits_open_sdiff_of_ergodic {Y : Type*}
    [MeasurableSpace Y] [TopologicalSpace Y] [SecondCountableTopology Y] [OpensMeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] {F : Y→Y} (hF : Ergodic F μ)
    (Z : ℕ→Set Y) (hZ : ∀ j, MeasurableSet (Z j)) :
    ∀ᵐ y ∂μ, ∀ j : ℕ, ∀ O : Set Y, IsOpen O → 0<μ (O\Z j) →
      ∃ᶠ n : ℕ in atTop, (F^[n]) y∈O\Z j := by
  classical
  let B := countableBasis Y
  letI : Countable B := (countable_countableBasis Y).to_subtype
  have hAll : ∀ᵐ y ∂μ, ∀ j : ℕ, ∀ V : B, 0<μ ((V:Set Y)\Z j) →
      ∃ᶠ n : ℕ in atTop, (F^[n]) y∈(V:Set Y)\Z j := by
    apply ae_all_iff.2
    intro j
    apply ae_all_iff.2
    intro V
    by_cases h : 0<μ ((V:Set Y)\Z j)
    · exact (ae_frequently_visits_of_ergodic μ hF
        ((isOpen_of_mem_countableBasis V.property).measurableSet.diff (hZ j)) h).mono
        (fun _ hy _ => hy)
    · exact Eventually.of_forall fun _ hp => (h hp).elim
  filter_upwards [hAll] with y hy j O hO hOpos
  let subV (V : B) : Set Y := if (V:Set Y)⊆O then (V:Set Y)\Z j else ∅
  have hSub : O\Z j⊆⋃ V,subV V := by
    intro x hx
    obtain ⟨V,hV,hxV,hVO⟩ := (isBasis_countableBasis Y).exists_subset_of_mem_open hx.1 hO
    exact mem_iUnion.mpr ⟨⟨V,hV⟩,by simp only [subV,if_pos hVO]; exact ⟨hxV,hx.2⟩⟩
  have hSome : ∃ V : B, (V:Set Y)⊆O ∧ 0<μ ((V:Set Y)\Z j) := by
    by_contra h
    have hNull : μ (⋃ V,subV V)=0 := by
      apply measure_iUnion_null_iff.2
      intro V
      by_cases hV : (V:Set Y)⊆O
      · have hn : μ ((V:Set Y)\Z j)=0 :=
          nonpos_iff_eq_zero.mp (not_lt.mp (fun hp => h ⟨V,hV,hp⟩))
        simp only [subV,if_pos hV,hn]
      · simp only [subV,if_neg hV,measure_empty]
    exact hOpos.ne' (measure_mono_null hSub hNull)
  obtain ⟨V,hVO,hV⟩ := hSome
  exact (hy j V hV).mono fun _ hn => ⟨hVO hn.1,hn.2⟩

set_option maxHeartbeats 750000 in
/-- The concrete branch supplies quantitative clean probes in
every sufficiently late component. From a conull set of base
phases, every such translated subinterval is visited arbitrarily
late without touching any later closed window. This theorem
asserts only base visits, before any fiber trapping argument. -/
theorem ScheduledLayer.path_late_clean_base_visits {b α σ : ℝ} {hb : 0 < b} {c : ℝ}
    {A S M L : ℕ} (P : ScheduleParameters b α σ c A S)
    (X : ScheduledLayer b α hb c A M L 0) {τ : ℝ}
    (path : (j : ℕ)→Fin (X.run P j).count)
    (hPath : ∀ j, τ∈((X.run P j).interval (path j)).carrier)
    (hNext : ∀ j, ((X.run P j).interval (path j)).state.IsChild
      ((X.run P (j+1)).interval (path (j+1))).state) :
    let D (j : ℕ) := ((X.run P j).interval (path j)).state
    let p : Parameter := (α,scaleAnisotropy b hb,τ)
    ∀ᵐ ξ ∂(volume : Measure UnitAddCircle), ∀ᶠ j in atTop, ∀ i : InitialArcLabel,
      let e := criticalProbeLength b (D j).next
      let l := (D j).history.motion.arcs.left i τ
      let r := (D j).history.motion.arcs.right i τ
      0<e ∧ 4*e≤r-l ∧ ∀ u v, Ioo u v⊆Ioo l r → e≤v-u → ∀ ω : UnitAddCircle,
        ∃ᶠ k : ℕ in atTop,
          phaseOrbit p ξ k∈((fun θ : UnitAddCircle => θ+ω) ⁻¹'
            (((↑) : ℝ→UnitAddCircle) '' Ioo u v))\X.closedFutureExclusions P path τ (j+1) := by
  dsimp only
  let D (j : ℕ) := ((X.run P j).interval (path j)).state
  let p : Parameter := (α,scaleAnisotropy b hb,τ)
  let Z (j : ℕ) := X.closedFutureExclusions P path τ (j+1)
  have hα : Irrational α := BaseDiophantine.irrational_of_mem_good P.diophantine P.frequency
  have hBase := ae_frequently_visits_open_sdiff_of_ergodic volume (basePhaseShift_ergodic p hα)
    Z (fun j => X.closedFutureExclusions_measurable P τ path (j+1))
  filter_upwards [hBase] with ξ hξ
  filter_upwards [X.path_futureExclusions_lt_probe P path hPath hNext] with j hj i
  let e := criticalProbeLength b (D j).next
  let l := (D j).history.motion.arcs.left i τ
  let r := (D j).history.motion.arcs.right i τ
  have hb₁ : 1<b := by have := P.base; linarith
  have hn : 0<(D j).next := by
    have hTime := (squareHorizon_return_lower A j P.horizon).trans (D j).time.1
    have hH : 0<squareHorizon A j := by unfold squareHorizon; have := P.horizon; positivity
    omega
  have hWidth : criticalBaseLowerWidth b (D j).next≤r-l :=
    (D j).history.critical_lift_lower_width P.base hn
      ((D j).ratios.trans (scheduledRatioBudget_le j)) (hPath j) i
  have he : 0<e := criticalProbeLength_pos b hb₁ _
  have hew : 4*e≤r-l := by
    have hh := criticalProbeLength_le_quarter b hb₁ (D j).next
    change e≤criticalBaseLowerWidth b (D j).next/4 at hh
    linarith only [hWidth,hh]
  refine ⟨he,hew,?_⟩
  intro u v huv hLen ω
  let O := (fun θ : UnitAddCircle => θ+ω) ⁻¹' (((↑) : ℝ→UnitAddCircle) '' Ioo u v)
  have ho : IsOpen O :=
    (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).preimage (continuous_id.add continuous_const)
  have hp : 0<volume (O\Z j) := clean_projected_probe_pos
    (huv.trans ((D j).history.motion.fundamental_open_lift (hPath j) i)) hLen hj ω
  have h := hξ j O ho hp
  simpa only [basePhaseShift_iterate] using h

#print axioms ae_frequently_visits_of_ergodic
#print axioms ae_frequently_visits_open_sdiff_of_ergodic
#print axioms ScheduledLayer.path_late_clean_base_visits

end
end AutonomousStrange.BaseProjective
