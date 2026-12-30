import NT.DynamicalSystems.BasinCrisis.WeakVaryingCharts

namespace BasinCrisis

open Set Function Filter Real MeasureTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction BasinCrisis

noncomputable section

private theorem continuous_chart_eval_at {X : Type*} [PseudoMetricSpace X] (i : ℕ) (t : PlaqueInterval) :
    Continuous (fun u : HistoryCharts X × PlaqueInterval => (u.1 i).1 t) :=
  (continuous_eval_const t).comp
    (continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst))

set_option maxHeartbeats 850000 in
/-- The consistency and backward-width relations survive a weak
limit of chart laws even when the map varies in the compact-open
topology. A countable dense set of parameters suffices for the
map equation, by continuity on each entire chart. -/
theorem weak_moving_chart_goodAt {X I : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {l : Filter I} [NeBot l]
    {Fs : I→C(X,X)} {F : C(X,X)} (hF : Tendsto Fs l (𝓝 F))
    {ζs : I→ProbabilityMeasure (HistoryCharts X × PlaqueInterval)}
    {ζ : ProbabilityMeasure (HistoryCharts X × PlaqueInterval)} (hζ : Tendsto ζs l (𝓝 ζ))
    (Λ : ℝ) (i : ℕ)
    (h : ∀ᶠ j in l, (ζs j : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' chartGoodAt (Fs j) Λ i)ᶜ)=0) :
    (ζ : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' chartGoodAt F Λ i)ᶜ)=0 := by
  let J := HistoryCharts X × PlaqueInterval
  letI : MetricSpace (HistoryCharts X) := TopologicalSpace.metrizableSpaceMetric _
  have hA : ∀ᶠ j in l, ∀ᵐ u ∂(ζs j : Measure J), u.1∈chartGoodAt (Fs j) Λ i :=
    h.mono (fun _ hj => ae_iff.mpr hj)
  have hEq (t : PlaqueInterval) : ∀ᵐ u ∂(ζ : Measure J),
      F ((u.1 (i+1)).1 t)=((u.1 i).1 t) := by
    let G (p : C(X,X)×J) := dist (p.1 ((p.2.1 (i+1)).1 t)) ((p.2.1 i).1 t)
    have hCG : Continuous G :=
      (continuous_fst.eval ((continuous_chart_eval_at (i+1) t).comp continuous_snd)).dist
        ((continuous_chart_eval_at i t).comp continuous_snd)
    let e (f : C(X,X)) : C(J,ℝ) :=
      ⟨fun u => G (f,u),hCG.comp (continuous_const.prodMk continuous_id)⟩
    have he : Continuous e := ContinuousMap.continuous_of_continuous_uncurry _ hCG
    have hLim := integral_continuousMap_weak_tendsto (he.continuousAt.tendsto.comp hF) hζ
    have h0 : ∀ᶠ j in l, (∫ u, e (Fs j) u ∂(ζs j : Measure J))=0 := by
      filter_upwards [hA] with j hj
      apply integral_eq_zero_of_ae
      exact hj.mono fun {u} hu => by
        change dist ((Fs j) ((u.1 (i+1)).1 t)) ((u.1 i).1 t)=0
        rw [hu.1 t,dist_self]
    have hZero : (∫ u, e F u ∂(ζ : Measure J))=0 :=
      tendsto_nhds_unique hLim (tendsto_const_nhds.congr' (h0.mono fun _ h => h.symm))
    have hInt : Integrable (e F) (ζ : Measure J) :=
      integrableOn_univ.mp ((e F).continuous.continuousOn.integrableOn_compact isCompact_univ)
    have hAE := (integral_eq_zero_iff_of_nonneg (fun _ => dist_nonneg) hInt).mp hZero
    exact hAE.mono fun {u} hu => dist_eq_zero.mp hu
  obtain ⟨ts,hDense⟩ := TopologicalSpace.exists_dense_seq PlaqueInterval
  have hAll : ∀ᵐ u ∂(ζ : Measure J), ∀ t, F ((u.1 (i+1)).1 t)=((u.1 i).1 t) := by
    filter_upwards [ae_all_iff.mpr (fun j => hEq (ts j))] with u hu
    let K : Set PlaqueInterval := {t | F ((u.1 (i+1)).1 t)=((u.1 i).1 t)}
    have hK : IsClosed K := isClosed_eq (F.continuous.comp ((u.1 (i+1)).1.continuous)) ((u.1 i).1.continuous)
    have hInc : range ts⊆K := by rintro _ ⟨j,rfl⟩; exact hu j
    have heq : K=univ := by rw [←hK.closure_eq,(hDense.mono hInc).closure_eq]
    intro t
    exact show t∈K from heq ▸ mem_univ t
  let B : Set J := {u | ∀ s t : PlaqueInterval, dist ((u.1 i).1 s) ((u.1 i).1 t)≤(Λ⁻¹)^i*dist s t}
  have hB : IsClosed B := by
    rw [show B=⋂ s : PlaqueInterval, ⋂ t : PlaqueInterval,
      {u : J | dist ((u.1 i).1 s) ((u.1 i).1 t)≤(Λ⁻¹)^i*dist s t} by
      ext u; simp only [B,mem_setOf_eq,mem_iInter]]
    exact isClosed_iInter fun s => isClosed_iInter fun t =>
      isClosed_le ((continuous_chart_eval_at i s).dist (continuous_chart_eval_at i t)) continuous_const
  have hRate : (ζ : Measure J) Bᶜ=0 := weak_full_closed hζ hB
    (hA.mono fun j hj => ae_iff.mp (hj.mono fun {u} hu => hu.2))
  exact ae_iff.mp (hAll.and (ae_iff.mpr hRate))

#print axioms weak_moving_chart_goodAt

end
end BasinCrisis
