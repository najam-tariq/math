import NT.DynamicalSystems.BasinCrisis.FullBasinFromPlaqueFractions

namespace BasinCrisis

open Real Set Filter Function MeasureTheory Finset TopologicalSpace
open scoped Topology ENNReal BigOperators BasinCrisis

noncomputable section

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

def forwardClusterSet (T : X→X) (x : X) : Set X :=
  {y | MapClusterPt y atTop (fun n : ℕ => (T^[n]) x)}

/-- A Borel form of the basin with a common forward support.
Empirical convergence supplies visits near every support
point; convergence in distance rules out extra limit points. -/
def supportedForwardBasin (T : X→X) (m : ProbabilityMeasure X) : Set X :=
  {x | x∈forwardBasin T m ∧
    Tendsto (fun n : ℕ => Metric.infDist ((T^[n]) x) (m : Measure X).support) atTop (𝓝 0)}

theorem supportedForwardBasin_measurable [SeparableSpace X]
    {T : X→X} (hT : Continuous T) (m : ProbabilityMeasure X) :
    MeasurableSet (supportedForwardBasin T m) := by
  change MeasurableSet (forwardBasin T m ∩ {x | Tendsto
    (fun n : ℕ => Metric.infDist ((T^[n]) x) (m : Measure X).support) atTop (𝓝 0)})
  exact (forwardBasin_measurable_of_continuous hT m).inter
    (measurableSet_tendsto _ (fun n => ((Metric.continuous_infDist_pt _).comp (hT.iterate n)).measurable))

theorem supportedForwardBasin_shift_iff (T : X→X) (m : ProbabilityMeasure X) (x : X) :
    T x∈supportedForwardBasin T m ↔ x∈supportedForwardBasin T m := by
  change (_ ∈forwardBasin T m ∧ Tendsto (fun n : ℕ =>
      Metric.infDist ((T^[n]) (T x)) (m : Measure X).support) atTop (𝓝 0)) ↔
    (_∈forwardBasin T m ∧ Tendsto (fun n : ℕ =>
      Metric.infDist ((T^[n]) x) (m : Measure X).support) atTop (𝓝 0))
  simp only [forwardBasin_shift_iff,←iterate_succ_apply]
  exact and_congr Iff.rfl (tendsto_add_atTop_iff_nat
    (f:=fun n => Metric.infDist ((T^[n]) x) (m : Measure X).support) 1)

theorem supportedForwardBasin_iterate_iff (T : X→X) (m : ProbabilityMeasure X) (x : X) (n : ℕ) :
    (T^[n]) x∈supportedForwardBasin T m ↔ x∈supportedForwardBasin T m := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply',supportedForwardBasin_shift_iff,ih]

private theorem empirical_measure_open_frequently {T : X→X} {m : ProbabilityMeasure X} {x : X}
    (h : x∈forwardBasin T m) {U : Set X} (hU : IsOpen U) (hPos : 0<(m : Measure X) U) :
    ∃ᶠ n : ℕ in atTop, (T^[n]) x∈U := by
  classical
  by_contra hNo
  let u (j : ℕ) : ℝ := if (T^[j]) x∈U then 1 else 0
  have hU₀ : ∀ j, 0≤u j := by intro j; dsimp [u]; split <;> norm_num
  have ht : Tendsto u atTop (𝓝 0) := tendsto_const_nhds.congr' ((not_frequently.mp hNo).mono
    (fun j hj => (if_neg hj).symm))
  have hAvg := ht.cesaro.comp (tendsto_add_atTop_nat 1)
  have hEq (n : ℕ) : (orbitEmpirical T x n : Measure X) U =
      ENNReal.ofReal (((n+1:ℕ):ℝ)⁻¹ * ∑ j ∈ range (n+1), u j) := by
    rw [orbitEmpirical,plaqueAverage_apply,ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _)),ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun j _ => hU₀ j)]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    change (Measure.dirac ((T^[j]) x)) U = _
    rw [Measure.dirac_apply' _ hU.measurableSet]
    by_cases hj : (T^[j]) x∈U <;> simp [u,hj]
  have hTrend : Tendsto (fun n => (orbitEmpirical T x n : Measure X) U) atTop (𝓝 0) := by
    have he := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hAvg
    simpa only [Function.comp_def,ENNReal.ofReal_zero,←hEq] using he
  have hL := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hU
  rw [hTrend.liminf_eq] at hL
  exact hPos.not_ge hL

theorem support_subset_forwardClusterSet_of_basin {T : X→X} {m : ProbabilityMeasure X} {x : X}
    (hx : x∈forwardBasin T m) :
    (m : Measure X).support⊆forwardClusterSet T x := by
  intro y hy
  change MapClusterPt y atTop (fun n : ℕ => (T^[n]) x)
  rw [Metric.nhds_basis_ball.mapClusterPt_iff_frequently]
  intro r hr
  rw [Measure.support_eq_forall_isOpen] at hy
  exact empirical_measure_open_frequently hx Metric.isOpen_ball
    (hy _ (Metric.mem_ball_self hr) Metric.isOpen_ball)

theorem forwardClusterSet_eq_support [SeparableSpace X] {T : X→X}
    {m : ProbabilityMeasure X} {x : X} (hx : x∈supportedForwardBasin T m) :
    forwardClusterSet T x=(m : Measure X).support := by
  refine subset_antisymm ?_ (support_subset_forwardClusterSet_of_basin hx.1)
  intro y hy
  let S := (m : Measure X).support
  have hS : S.Nonempty := Measure.nonempty_support (IsProbabilityMeasure.ne_zero _)
  apply ((m : Measure X).isClosed_support.mem_iff_infDist_zero hS).mpr
  by_contra hz
  have hr : 0<Metric.infDist y S/2 := half_pos (lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hz))
  have hFreq := (Metric.nhds_basis_ball.mapClusterPt_iff_frequently).mp hy _ hr
  have hSmall := hx.2.eventually (gt_mem_nhds hr)
  obtain ⟨n,hn,hnear⟩ := (hFreq.and_eventually hSmall).exists
  have hn' : dist ((T^[n]) x) y<Metric.infDist y S/2 := hn
  have hInf := Metric.infDist_le_infDist_add_dist (x:=y) (y:=(T^[n]) x) (s:=S)
  rw [dist_comm] at hInf
  linarith only [hInf,hn',hnear]

theorem supportedForwardBasin_ae_of_preserving [SeparableSpace X] {T : X→X}
    {m : ProbabilityMeasure X} (hT : MeasurePreserving T (m : Measure X) (m : Measure X))
    (hGen : ∀ᵐ x ∂(m : Measure X), x∈forwardBasin T m) :
    ∀ᵐ x ∂(m : Measure X), x∈supportedForwardBasin T m := by
  have hEach (n : ℕ) : ∀ᵐ x ∂(m : Measure X), (T^[n]) x∈(m : Measure X).support := by
    have hm := hT.iterate n
    have hs : ∀ᵐ x ∂(m : Measure X), x∈(m : Measure X).support := Measure.support_mem_ae
    have hh : ∀ᵐ x ∂((m : Measure X).map (T^[n])), x∈(m : Measure X).support := by
      rw [hm.map_eq]
      exact hs
    exact (Measure.tendsto_ae_map hm.measurable.aemeasurable).eventually hh
  filter_upwards [hGen,ae_all_iff.mpr hEach] with x hx hSup
  refine ⟨hx,(tendsto_const_nhds (x:=(0:ℝ))).congr fun n => ?_⟩
  exact (Metric.infDist_zero_of_mem (hSup n)).symm

/-- If long plaques carry a uniform fraction of points already in
the supported basin, the same support is the omega limit for
almost every point of the upper band. -/
theorem full_volume_common_limit_of_plaque_fractions
    (F : State→State) (L : LiftState→LiftState)
    (hF : Continuous F) (hL : ContDiff ℝ 2 L) (hLift : Semiconj liftProjection L F)
    {lo hi : ℝ} (hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi))
    {Λ A B H : ℝ} (hCone : HorizontalConeJetBounds L (liftProjection ⁻¹' physicalWindow lo hi) Λ A B H)
    (m : ProbabilityMeasure State) {W c : ℝ} (hW : 0<W) (hc : 0<c) (hc₁ : c≤1)
    (N : ℕ)
    (hHits : ∀ (z : CenterVector), z.2∈Icc lo hi → ∀ n≥N, ∀ t : ℝ,
      ∃ U : Set ℝ, MeasurableSet U ∧ U⊆Icc t (t+W) ∧ ENNReal.ofReal (c*W)≤volume U ∧
        ∀ a : ℝ, (((L^[n]) (a,z))).1∈U →
          liftProjection ((L^[n]) (a,z))∈supportedForwardBasin F m) :
    ∀ᵐ p ∂((volume : Measure State).restrict (physicalWindow lo hi)),
      p∈forwardBasin F m ∧ forwardClusterSet F p=(m : Measure State).support := by
  have h := full_volume_of_invariant_plaque_fractions F L hL hLift hIn hCone
    (supportedForwardBasin F m) (supportedForwardBasin_measurable hF m)
    (fun n p => (supportedForwardBasin_iterate_iff F m p n).mp) hW hc hc₁ N hHits
  exact h.mono fun {p} hp => ⟨hp.1,forwardClusterSet_eq_support hp⟩

#print axioms supportedForwardBasin_measurable
#print axioms support_subset_forwardClusterSet_of_basin
#print axioms forwardClusterSet_eq_support
#print axioms supportedForwardBasin_ae_of_preserving
#print axioms full_volume_common_limit_of_plaque_fractions

end
end BasinCrisis
