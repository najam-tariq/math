import NT.DynamicalSystems.BasinCrisis.ForwardPlaqueGenericity

namespace BasinCrisis

open Real Set Function Filter MeasureTheory Topology TopologicalSpace
open scoped Topology ENNReal BoundedContinuousFunction BasinCrisis

noncomputable section

section
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The physical basin is the set of points with the stated
weak limit of forward empirical probabilities. -/
def forwardBasin (G : X→X) (m : ProbabilityMeasure X) : Set X :=
  {x | Tendsto (orbitEmpirical G x) atTop (𝓝 m)}

theorem forwardBasin_measurable {G : X→X} (hG : Measurable G) (m : ProbabilityMeasure X) :
    MeasurableSet (forwardBasin G m) := by
  obtain ⟨f,hTest⟩ := exists_countable_probability_tests (X:=X)
  let moments (p : ProbabilityMeasure X) (j : ℕ) := ∫ x, f j x ∂(p : Measure X)
  have hmC : Continuous moments := continuous_pi fun j =>
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction (f j)
  have hmE : IsClosedEmbedding moments := hmC.isClosedEmbedding hTest
  rw [show forwardBasin G m = ⋂ j : ℕ, {x | Tendsto (fun n : ℕ =>
      birkhoffAverage ℝ G (f j) (n+1) x) atTop (𝓝 (moments m j))} by
    ext x
    simp only [forwardBasin,mem_setOf_eq,mem_iInter,hmE.tendsto_nhds_iff,tendsto_pi_nhds,
      Function.comp_def,moments,orbitEmpirical_test]]
  exact MeasurableSet.iInter fun j => measurableSet_tendsto _
    (fun n => measurable_real_birkhoffAverage hG (f j).continuous.measurable (n+1))

end

private theorem unitPlaqueLength_interior :
    ∀ᵐ t : PlaqueInterval ∂(unitPlaqueLength : Measure PlaqueInterval), t.val∈Ioo (0:ℝ) 1 := by
  apply ae_iff.mpr
  change (volume : Measure ℝ).comap Subtype.val ((Subtype.val ⁻¹' Ioo (0:ℝ) 1)ᶜ : Set PlaqueInterval)=0
  rw [comap_subtype_coe_apply measurableSet_Icc]
  have h : Subtype.val '' ((Subtype.val ⁻¹' Ioo (0:ℝ) 1)ᶜ : Set PlaqueInterval) ⊆
      ({0,1}:Set ℝ) := by
    rintro a ⟨t,ht,rfl⟩
    have hi : ¬ ((0:ℝ)<t.val ∧ t.val<1) := ht
    rcases t.property.1.eq_or_lt with hz|hz
    · rw [←hz]; exact mem_insert _ _
    · exact mem_insert_of_mem _ (mem_singleton_iff.mpr (le_antisymm t.property.2 (le_of_not_gt
        (fun h => hi ⟨hz,h⟩))))
  apply measure_mono_null h
  rw [show ({0,1}:Set ℝ)=({0}:Set ℝ)∪{1} by ext x; simp [or_comm],
    measure_union_null_iff]
  exact ⟨Real.volume_singleton,Real.volume_singleton⟩

theorem RealizedBandCenterLaw.exists_compact_plaque_subset {L : LiftState→LiftState}
    {F : State→State} {lo hi : ℝ}
    {hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi)}
    (D : RealizedBandCenterLaw L F lo hi hIn) (S : ℕ→Set (BandState lo hi))
    (hS : ∀ N, MeasurableSet (S N))
    (hFull : ∀ᵐ x ∂(D.law : Measure (BandState lo hi)), ∃ N, x∈S N) :
    ∃ (Γ : HistoryCharts (BandState lo hi)) (K : Set PlaqueInterval) (N : ℕ),
      Γ∈chartWrapSet (bandHorizontal lo hi) ∧
      (∀ j, Γ∈chartGoodAt (bandDynamics F lo hi hIn) D.backward_expansion j) ∧
      (∀ j, Γ∈D.source.tail j) ∧
      IsCompact K ∧ 0 < (unitPlaqueLength : Measure PlaqueInterval) K ∧
      ∀ t : PlaqueInterval, t∈K → t.val∈Ioo (0:ℝ) 1 ∧ ((Γ 0).1 t)∈S N := by
  let X := BandState lo hi
  letI : IsProbabilityMeasure ((D.charts : Measure (HistoryCharts X × PlaqueInterval)).map Prod.fst) :=
    Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  obtain ⟨Γ,hW,hH,hT,hΓ⟩ := (D.ae_on_plaque hFull).exists
  let z := (Γ 0).1
  let B (N : ℕ) : Set PlaqueInterval :=
    ((Subtype.val : PlaqueInterval→ℝ) ⁻¹' Ioo (0:ℝ) 1) ∩ (z ⁻¹' S N)
  have hB (N : ℕ) : MeasurableSet (B N) :=
    (measurableSet_Ioo.preimage continuous_subtype_val.measurable).inter
      ((hS N).preimage z.continuous.measurable)
  let m : Measure PlaqueInterval := unitPlaqueLength
  have hInner : ∀ᵐ t ∂m, t∈⋃ N, B N := by
    filter_upwards [hΓ,unitPlaqueLength_interior] with t ht ht'
    obtain ⟨N,hN⟩ := ht
    exact mem_iUnion.mpr ⟨N,ht',hN⟩
  have hPos : ∃ N : ℕ, 0 < m (B N) := by
    by_contra! hNull
    have hz : m (⋃ N, B N)=0 := measure_iUnion_null fun n => nonpos_iff_eq_zero.mp (hNull n)
    have hMass := (ae_iff.mp hInner : m (⋃ N, B N)ᶜ=0)
    change m ((⋃ N, B N)ᶜ) = 0 at hMass
    have hu : m univ=1 := measure_univ
    rw [←union_compl_self (⋃ N, B N), measure_union disjoint_compl_right
      (MeasurableSet.iUnion hB).compl, hz,hMass,add_zero] at hu
    exact zero_ne_one hu
  obtain ⟨N,hN⟩ := hPos
  obtain ⟨K,hKB,hKc,hKm⟩ := (hB N).exists_lt_isCompact_of_ne_top (measure_ne_top m _) hN
  exact ⟨Γ,K,N,hW,hH,hT,hKc,hKm,fun t ht => hKB ht⟩

private theorem eventually_center_norm_exp {u : ℕ→ℝ} {rate gamma : ℝ}
    (hr : rate < -gamma) (h : Tendsto (fun n => log (u n)/(n:ℝ)) atTop (𝓝 rate))
    (hu : ∀ n, 0≤u n) :
    ∀ᶠ n in atTop, u n≤exp (-gamma*(n:ℝ)) := by
  filter_upwards [h.eventually (gt_mem_nhds hr),eventually_gt_atTop 0] with n hn hN
  rcases (hu n).eq_or_lt with hz|hp
  · rw [←hz]
    exact (exp_pos _).le
  · have hn' : log (u n)/(n:ℝ) < -gamma := hn
    exact ((log_lt_iff_lt_exp hp).mp ((div_lt_iff₀ (Nat.cast_pos.mpr hN)).mp hn')).le

def CompactPlaqueCenterSeed (L : LiftState→LiftState) (F : State→State)
    (hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop))
    (δ ε η : ℝ) : Prop :=
    ∃ (D : RealizedBandCenterLaw L F 0 highTop hIn) (Γ : HistoryCharts UpperBandState)
      (K : Set PlaqueInterval) (N : ℕ),
      Γ∈chartWrapSet (bandHorizontal 0 highTop) ∧
      (∀ j, Γ∈chartGoodAt (bandDynamics F 0 highTop hIn) D.backward_expansion j) ∧
      0 < min (δ^2/16) (ε^2*η)/2 ∧ IsCompact K ∧ 0<(unitPlaqueLength : Measure PlaqueInterval) K ∧
      ∀ t : PlaqueInterval, t∈K → t.val∈Ioo (0:ℝ) 1 ∧
        ((Γ 0).1 t)∈forwardBasin (bandDynamics F 0 highTop hIn) D.law ∧
        ∀ n≥N, ∀ (p : LiftState) (hp : p.2.2∈Icc 0 highTop),
          liftProjection p=((Γ 0).1 t).val →
          ‖D.liftOperator p hp n‖ ≤ exp (-(min (δ^2/16) (ε^2*η))/2*(n:ℝ))

set_option maxHeartbeats 1200000 in
/-- The same law with negative center rate has a complete chart
with compact positive-length interior subsets of generic points
on which one eventual exponential center bound is uniform.
No nonlinear stable disk or ambient volume claim is used. -/
theorem NegativeRealizedCenter.exists_compact_plaque_seed {L : LiftState→LiftState}
    {F : State→State} (hF : Continuous F)
    {hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop)}
    {δ ε η : ℝ} (hδ : 0<δ) (hε : 0<ε) (hη : 0<η)
    (h : NegativeRealizedCenter L F hIn δ ε η) :
    CompactPlaqueCenterSeed L F hIn δ ε η := by
  obtain ⟨D,rate,hr,hRate⟩ := h
  let X := UpperBandState
  letI : CompactSpace X := isCompact_iff_compactSpace.mp (show IsCompact (physicalWindow 0 highTop)
    from slab_compact 0 highTop)
  let G : C(X,X) := ⟨bandDynamics F 0 highTop hIn,bandDynamics_cont F hF 0 highTop hIn⟩
  let gamma := min (δ^2/16) (ε^2*η)/2
  let T n := centerBlockProduct G D.field n
  have hT (n : ℕ) : Continuous (T n) :=
    (centerBlockProduct_continuous (X:=X) (Z:=CenterVector) n).comp ((continuous_const (y:=(G,D.field))).prodMk continuous_id)
  have hBound : ∀ᵐ x ∂(D.law : Measure X), ∃ N : ℕ, ∀ n≥N, ‖T n x‖ ≤ exp (-gamma*(n:ℝ)) := by
    filter_upwards [hRate] with x hx
    have hr' : rate < -gamma := by simpa only [gamma,neg_div] using hr
    exact eventually_atTop.mp (eventually_center_norm_exp hr' hx fun _ => norm_nonneg _)
  let S (N : ℕ) : Set X := forwardBasin G D.law ∩
    ⋂ n : ℕ, ⋂ (_hn : N≤n), {x | ‖T n x‖≤exp (-gamma*(n:ℝ))}
  have hS (N : ℕ) : MeasurableSet (S N) := by
    refine (forwardBasin_measurable G.continuous.measurable D.law).inter ?_
    exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      measurableSet_le (hT n).norm.measurable measurable_const
  have hFull : ∀ᵐ x ∂(D.law : Measure X), ∃ N, x∈S N := by
    filter_upwards [forward_orbit_empirical_ae D.ergodic,hBound] with x hx hb
    obtain ⟨N,hN⟩ := hb
    exact ⟨N,hx,mem_iInter.mpr fun n => mem_iInter.mpr (hN n)⟩
  obtain ⟨Γ,K,N,hW,hH,_,hKc,hKm,hK⟩ := D.exists_compact_plaque_subset S hS hFull
  refine ⟨D,Γ,K,N,hW,hH,(by positivity),hKc,hKm,fun t ht => ?_⟩
  obtain ⟨hi,hh⟩ := hK t ht
  refine ⟨hi,hh.1,fun n hn p hp hp' => ?_⟩
  rw [realized_center_operator_norm]
  have he : (⟨liftProjection p,hp⟩ : X)=((Γ 0).1 t) := Subtype.ext hp'
  have hBoundT := mem_iInter.mp (mem_iInter.mp hh.2 n) hn
  rw [he]
  simpa only [T,G,ContinuousMap.coe_mk,gamma,neg_div,mem_setOf_eq] using hBoundT

#print axioms forwardBasin_measurable
#print axioms RealizedBandCenterLaw.exists_compact_plaque_subset
#print axioms NegativeRealizedCenter.exists_compact_plaque_seed

end
end BasinCrisis
