import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveBandLimitClearance
import Mathlib.Topology.Connected.Clopen

namespace AutonomousStrange.BaseProjective

open Set Filter Function MeasureTheory
open scoped BigOperators Topology ENNReal
noncomputable section

private theorem expanding_band_boundary (b : ℝ) (hb : 1<b) :
    ∃ e∈firstExpanding b, e∈closure (firstExpanding b)ᶜ := by
  obtain ⟨hC,_,hN,hK,hD⟩ := firstScale_closed_regions b hb
  have hn : firstExpanding b≠univ := by
    intro he
    obtain ⟨x,hx⟩ := hK
    exact disjoint_left.mp hD (he.symm ▸ mem_univ x) hx
  obtain ⟨e,he⟩ := nonempty_frontier_iff.2 ⟨hN,hn⟩
  rw [frontier_eq_closure_inter_closure,hC.closure_eq] at he
  exact ⟨e,he.1,he.2⟩

set_option maxHeartbeats 1400000 in
/-- At the actual band-limit phase the missing arc is mapped
into the contracting band in one step. Its images shrink at
first hits of the deeper closed regions. Lead clearance at the
limiting phase, not typicality of that phase, is used here. -/
theorem ScheduledLayer.path_band_limit_missing_arc_shrinks {b α σ : ℝ} {hb : 0 < b} {c : ℝ}
    {A S M L : ℕ} (P : ScheduleParameters b α σ c A S)
    (X : ScheduledLayer b α hb c A M L 0) {τ : ℝ}
    (path : (j : ℕ)→Fin (X.run P j).count)
    (hPath : ∀ j, τ∈((X.run P j).interval (path j)).carrier)
    (hNext : ∀ j, ((X.run P j).interval (path j)).state.IsChild
      ((X.run P (j+1)).interval (path (j+1))).state)
    {ζ : UnitAddCircle} {s : ℕ→ℕ} (hs : StrictMono s)
    (hLim : Tendsto (X.pathBandCenter P path τ ∘ s) atTop (𝓝 ζ)) :
    let p : Parameter := (α,scaleAnisotropy b hb,τ)
    ∃ (e : UnitAddCircle) (time : ℕ→ℕ) (ε : ℕ→ℝ), e∈firstExpanding b ∧
      Tendsto ε atTop (𝓝 0) ∧ (∀ j, 0 ≤ ε j) ∧
      ∀ j, ∀ v∉firstExpanding b, dist (((baseReturn p)^[time j]) (ζ,v)).2
        (((baseReturn p)^[time j]) (ζ,e)).2 ≤ ε j := by
  classical
  dsimp only
  let D (j : ℕ) := ((X.run P j).interval (path j)).state
  let p : Parameter := (α,scaleAnisotropy b hb,τ)
  let F := baseReturn p
  let ω := (α:UnitAddCircle)
  let ξ := ζ+ω
  have hb₁ : 1<b := by have := P.base; linarith
  have hα : Irrational p.1 := BaseDiophantine.irrational_of_mem_good P.diophantine P.frequency
  obtain ⟨hζ,hLead⟩ := X.path_band_limit_clearance P path hPath hNext hs hLim
  obtain ⟨e,he,hecl⟩ := expanding_band_boundary b hb₁
  have hImage : closure (firstExpanding b)ᶜ ⊆ (fun x : UnitAddCircle => (F (ζ,x)).2) ⁻¹' firstContracting b := by
    apply closure_minimal _ ((firstScale_closed_regions b hb₁).2.1.preimage
      ((F.continuous.comp (continuous_const.prodMk continuous_id)).snd))
    intro x hx
    change (F (ζ,x)).2∈firstContracting b
    exact interior_subset (firstScale_trapping_interior b hb (by have := P.base; linarith) α τ ζ x hζ hx)
  have hExists (j : ℕ) : ∃ k : ℕ, phaseOrbit p ξ k∈closure ((D (j+1)).parent τ) := by
    let z : UnitAddCircle := (X.pathBandMidpoint P path τ j:UnitAddCircle)
    have hz : z∈(D j).current τ := X.pathBandMidpoint_mem_current P path j (hPath j)
    have hOpen := (D j).history.motion.open_region τ (hPath j)
    have hR := Metric.mem_nhds_iff.1 (hOpen.mem_nhds hz)
    obtain ⟨r,hr,hSub⟩ := hR
    obtain ⟨u,⟨k,rfl⟩,hk⟩ := Metric.mem_closure_iff.1 (denseRange_forward_base p hα ξ z) r hr
    refine ⟨k,subset_closure ?_⟩
    have hh : (D j).IsChild (D (j+1)) := hNext j
    rw [hh.parent_eq]
    exact hSub (by rwa [Metric.mem_ball,dist_comm])
  let t (j : ℕ) := Nat.find (hExists j)
  have hHit (j : ℕ) : phaseOrbit p ξ (t j)∈closure ((D (j+1)).parent τ) := Nat.find_spec (hExists j)
  have hNoHit (j i : ℕ) (hi : i<t j) :
      phaseOrbit p ξ i∉closure ((D (j+1)).parent τ) := Nat.find_min (hExists j) hi
  have hLong (j : ℕ) : (D (j+1)).next-1 ≤ t j := by
    by_contra! hn
    let i : Fin (3+(j+2)+1) := Fin.last (3+(j+1)+1)
    have hh : (D (j+1)).IsChild (D (j+2)) := hNext (j+1)
    have hS : (D (j+2)).size i=(D (j+1)).next := by
      rw [hh.size_eq]
      exact Fin.snoc_last _ _
    have hL : (D (j+2)).level τ i=closure ((D (j+1)).parent τ) := by
      rw [hh.level_eq]
      exact Fin.snoc_last _ _
    have hn' : t j<(D (j+2)).size i-1 := by rwa [hS]
    have hNo := hLead (j+2) i (t j) hn'
    rw [hL] at hNo
    exact hNo (hHit j)
  have hBudget (j : ℕ) : 60*(∑ i, ((D (j+1)).size i+2)) ≤ t j := by
    have hh : (D j).IsChild (D (j+1)) := hNext j
    rw [hh.size_eq,Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc]
    have hEq : Fin.last (3+(j+1))=Fin.last (3+j+1) := rfl
    rw [hEq,Fin.snoc_last]
    have h := scheduled_mark_budget P.horizon (D j).time (D j).total
    have hN := (squareHorizon_return_lower A (j+1) P.horizon).trans (D (j+1)).time.1
    have hOne := (by have := P.horizon; omega : 1 ≤ A).trans
      (squareHorizon_base_le A (j+1) (by have := P.horizon; omega))
    exact h.trans (show squareHorizon A (j+1) ≤ t j by have := hLong j; omega)
  have hTend : Tendsto (fun j => t j/2) atTop atTop := by
    let n (j : ℕ) := (D j).next
    have hn : Tendsto n atTop atTop := (X.path_limit_overlap P path hPath hNext).1
    have hShift : Tendsto (fun j : ℕ => j+1) atTop atTop :=
      tendsto_atTop_mono (f := id) (fun j => by change j ≤ j+1; omega) tendsto_id
    apply tendsto_atTop.2
    intro a
    filter_upwards [(tendsto_atTop.1 (hn.comp hShift)) (2*a+1)] with j hj
    change 2*a+1 ≤ n (j+1) at hj
    have h := hLong j
    change n (j+1)-1 ≤ t j at h
    omega
  let ε (j : ℕ) := (b⁻¹)^(t j/2)/2
  have hε : Tendsto ε atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hb.le) ((inv_lt_one₀ hb).2 hb₁)
    simpa only [ε,Function.comp_apply,zero_div] using (hp.comp hTend).div_const (2:ℝ)
  refine ⟨e,fun j => t j+1,ε,he,hε,fun _ => by dsimp [ε]; positivity,?_⟩
  intro j v hv
  let x := (F (ζ,v)).2
  let y := (F (ζ,e)).2
  have hx : x∈firstContracting b := hImage (subset_closure hv)
  have hy : y∈firstContracting b := hImage hecl
  have hX : (ξ,x)=F (ζ,v) := Prod.ext rfl rfl
  have hY : (ξ,y)=F (ζ,e) := Prod.ext rfl rfl
  have hD := TerminalSeedScheme.forward_dist_of_clean_leads b α τ P.base hb ξ (t j)
    ((D (j+1)).ratios.trans (scheduledRatioBudget_le _)) (hBudget j)
    ((D (j+1)).history.stage τ (hPath (j+1))).scheme (hLead (j+1)) (hNoHit j) x hx y hy
  rw [hX,hY] at hD
  simpa only [iterate_succ_apply] using hD

set_option maxHeartbeats 950000 in
/-- Almost every clean starting base phase gives a dense forward
orbit for every initially contracting fiber. Over the large base
set clean at two consecutive phases, this also holds for every
initial fiber outside the expanding band. -/
theorem ScheduledLayer.path_forward_dense_clean_contracting {b α σ : ℝ} {hb : 0 < b} {c : ℝ}
    {A S M L : ℕ} (P : ScheduleParameters b α σ c A S)
    (X : ScheduledLayer b α hb c A M L 0) {τ : ℝ}
    (path : (j : ℕ)→Fin (X.run P j).count)
    (hPath : ∀ j, τ∈((X.run P j).interval (path j)).carrier)
    (hNext : ∀ j, ((X.run P j).interval (path j)).state.IsChild
      ((X.run P (j+1)).interval (path (j+1))).state) :
    let p : Parameter := (α,scaleAnisotropy b hb,τ)
    ∀ᵐ ξ ∂(volume : Measure UnitAddCircle), ξ∉X.allBaseExclusions P path τ →
      ∀ x∈firstContracting b, DenseRange (fun k : ℕ => ((baseReturn p)^[k]) (ξ,x)) := by
  dsimp only
  let p : Parameter := (α,scaleAnisotropy b hb,τ)
  let F := baseReturn p
  have hα : Irrational p.1 := BaseDiophantine.irrational_of_mem_good P.diophantine P.frequency
  filter_upwards [X.path_vertical_band_with_cluster P path hPath hNext] with ξ hξ hz x hx
  obtain ⟨ζ,s,hs,hLim,hBand⟩ := hξ hz x hx
  obtain ⟨e,time,ε,he,hε,hPos,hGap⟩ :=
    X.path_band_limit_missing_arc_shrinks P path hPath hNext hs hLim
  let K := closure (range fun k : ℕ => (F^[k]) (ξ,x))
  have hK := ClockMinimalSet.closure_range_iterate (F : Torus→Torus) F.continuous (ξ,x)
  have Kall : K=univ := closed_invariant_eq_univ_of_shrinking_complement p hα hK.2.1 hK.2.2
    ζ (firstExpanding b) he hBand time ε hε hPos hGap
  intro z
  change z∈K
  rw [Kall]
  exact mem_univ _

set_option maxHeartbeats 1000000 in
/-- On every retained concrete twist a measurable set of base
phases of measure at least 63/64 admits dense forward orbits
from all fibers outside the expanding band. The exponent
bound holds on this same twist set and branch. -/
theorem concrete_large_dense_base (σ : ℝ) (hσ : 0<σ) (M L : ℕ)
    (hM : 0<M) (hL : 512*(M+2)≤L+1) :
    ∃ B : ℝ, 256≤B ∧ ∀ b≥B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb₀ : 0<b) (T : Set ℝ), MeasurableSet T ∧ 0<volume T ∧ T⊆initialTwistWindow ∧
        ∀ τ∈T, let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
          Real.log b/4≤averagedPlaneExponent p ∧
          ∃ G : Set UnitAddCircle, MeasurableSet G ∧ ENNReal.ofReal (63/64:ℝ)≤volume G ∧
            ∀ θ∈G, ∀ x∉firstExpanding b,
              DenseRange (fun k : ℕ => ((baseReturn p)^[k]) (θ,x)) := by
  obtain ⟨B,hB,h⟩ := concrete_large_clean_base σ hσ M L hM hL
  refine ⟨B,hB,?_⟩
  intro b hb α hα
  obtain ⟨hb₀,P,I,hMeas,hPos,hWin,hPath⟩ := h b hb α hα
  let X := ScheduledLayer.single I
  refine ⟨hb₀,⋂ j,(X.run P j).carrier,hMeas,hPos,hWin,?_⟩
  intro τ hτ
  obtain ⟨path,hCells,hNext,hCleanMeas,hCleanVol⟩ := hPath τ hτ
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let F := baseReturn p
  let E := X.allBaseExclusions P path τ
  let φ (θ : UnitAddCircle) := θ+(α:UnitAddCircle)
  let Clean := (E∪φ ⁻¹' E)ᶜ
  have hMu : MeasurePreserving φ (volume : Measure UnitAddCircle) volume := measurePreserving_add_right volume _
  have hDense := X.path_forward_dense_clean_contracting P path hCells hNext
  have hBoth : ∀ᵐ θ ∂(volume : Measure UnitAddCircle), θ∈Clean →
      ∀ x∉firstExpanding b, DenseRange (fun k : ℕ => (F^[k]) (θ,x)) := by
    filter_upwards [hMu.quasiMeasurePreserving.ae hDense] with θ hθ hC x hx
    have hE₀ : θ∉E := fun hh => hC (Or.inl hh)
    have hE₁ : φ θ∉E := fun hh => hC (Or.inr hh)
    have hCrit : θ∉firstCritical b τ := by
      intro hh
      apply hE₀
      let D := ((X.run P 0).interval (path 0)).state
      have he : D.level τ 0=firstCritical b τ := (D.history.stage τ (hCells 0)).scheme.initial
      refine Or.inl (mem_iUnion.mpr ⟨(0:Fin 4),?_⟩)
      apply mem_twoSidedBaseWindow_of_shift (d := 0) (by omega) (by omega)
      change θ+(0:ℤ) • (α:UnitAddCircle)∈D.level τ 0
      rw [he,zero_zsmul,add_zero]
      exact hh
    let y := (F (θ,x)).2
    have hy : y∈firstContracting b := interior_subset (firstScale_trapping_interior b hb₀
      (by have := P.base; linarith) α τ θ x hCrit hx)
    have hDense' := hθ hE₁ y hy
    have hEq : (φ θ,y)=F (θ,x) := rfl
    rw [hEq] at hDense'
    apply hDense'.mono
    rintro _ ⟨k,rfl⟩
    exact ⟨k+1,iterate_succ_apply F k _⟩
  let Bad : Set UnitAddCircle := {θ | ¬(θ∈Clean →
    ∀ x∉firstExpanding b, DenseRange (fun k : ℕ => (F^[k]) (θ,x)))}
  have hNull : volume Bad=0 := ae_iff.mp hBoth
  obtain ⟨Z,hBZ,hZm,hZ⟩ := exists_measurable_superset_of_null hNull
  let G := Clean\Z
  refine ⟨X.path_positive_exponent P path hCells hNext,G,hCleanMeas.diff hZm,?_,?_⟩
  · rw [measure_congr (diff_null_ae_eq_self hZ)]
    exact hCleanVol
  · intro θ hθ x hx
    have hGood : θ∈Clean → ∀ y∉firstExpanding b, DenseRange (fun k : ℕ => (F^[k]) (θ,y)) :=
      not_not.mp (show θ∉Bad from fun h => hθ.2 (hBZ h))
    exact hGood hθ.1 x hx

#print axioms ScheduledLayer.path_band_limit_missing_arc_shrinks
#print axioms ScheduledLayer.path_forward_dense_clean_contracting
#print axioms concrete_large_dense_base

end
end AutonomousStrange.BaseProjective
