import NT.MultilinearAlgebra.RealEigenvectors.ChartStability

open Filter Set
open scoped Topology

namespace Qi.RealConstruction

private noncomputable def inverseAxisCoord (i : Fin 3) (x : R3) : ℝ :=
  homogeneousUntwist archivedAngle.eval x i

private def chartNeighborhood (i : Fin 3) (r : ℝ) : Set R3 :=
  {x | inverseAxisCoord i x ≠ 0 ∧ ‖transportChartInv i x‖ < r}

private theorem inverseAxisCoord_ne_zero_input {i : Fin 3} {x : R3}
    (hx : inverseAxisCoord i x ≠ 0) : x ≠ 0 := by
  intro e
  have h0 : homogeneousUntwist archivedAngle.eval 0=0 := by
    by_contra hn
    have hpos := dot_self_pos hn
    rw [homogeneous_untwist_norm] at hpos
    simp [dot] at hpos
  exact hx (by rw [inverseAxisCoord,e,h0]; rfl)

private theorem chartNeighborhood_open (i : Fin 3) (r : ℝ) :
    IsOpen (chartNeighborhood i r) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have hxi : inverseAxisCoord i x ≠ 0 := hx.1
  have hxr : ‖transportChartInv i x‖ < r := hx.2
  have hU := (smooth_homogeneousUntwist _ archivedAngle_smooth
    (inverseAxisCoord_ne_zero_input hxi)).continuousAt
  have hcoord : ContinuousAt (inverseAxisCoord i) x := (continuous_apply i).continuousAt.comp hU
  have hnorm : ContinuousAt (fun y => ‖transportChartInv i y‖) x :=
    (smooth_transportChartInv i hxi).continuousAt.norm
  exact inter_mem (hcoord.eventually_ne hxi) (hnorm.eventually_lt continuousAt_const hxr)

private theorem chartNeighborhood_contains_ray (i : Fin 3) {r c : ℝ}
    (hr : 0 < r) (hc : c ≠ 0) : c • planePoint i ∈ chartNeighborhood i r := by
  have he : homogeneousUntwist archivedAngle.eval (c • planePoint i)=c • coordinate i := by
    rw [← homogeneous_twist_points i,← homogeneous_twist_scale _ _ hc,homogeneous_inverse]
  constructor
  · rw [inverseAxisCoord,he]
    simpa [coordinate] using hc
  · have hs : transportChartInv i (c • planePoint i)=0 := by
      funext j
      simp only [transportChartInv,he,Pi.smul_apply,smul_eq_mul,coordinate,
        if_neg j.property,mul_zero,zero_div,Pi.zero_apply]
    simpa [hs] using hr

private theorem reference_gradient_lower_away {r : Fin 3 → ℝ} (hr : ∀ i, 0 < r i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ (unitBoundary \ ⋃ i, chartNeighborhood i (r i)),
      δ ≤ ‖fderiv ℝ transportedScore x‖ := by
  let K := unitBoundary \ ⋃ i, chartNeighborhood i (r i)
  have hK : IsCompact K :=
    unitBoundary_compact.inter_right (isOpen_iUnion fun i => chartNeighborhood_open i (r i)).isClosed_compl
  have hne (x : R3) (hx : x ∈ K) : fderiv ℝ transportedScore x ≠ 0 := by
    intro h
    obtain ⟨i,c,hc,rfl⟩ := (transportedScore_critical (unitBoundary_ne_zero hx.1)).mp h
    exact hx.2 (mem_iUnion.mpr ⟨i,chartNeighborhood_contains_ray i (hr i) hc⟩)
  by_cases hn : K.Nonempty
  · have hs : ContinuousOn (fun x => ‖fderiv ℝ transportedScore x‖) K := fun x hx =>
      ((smooth_transportedScore (unitBoundary_ne_zero hx.1)).continuousAt_fderiv (by simp)).norm.continuousWithinAt
    obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn hn hs
    exact ⟨_,norm_pos_iff.mpr (hne x hx),fun y hy => hmin hy⟩
  · have h0 := not_nonempty_iff_eq_empty.mp hn
    refine ⟨1,zero_lt_one,?_⟩
    intro x hx
    change x ∈ K at hx
    simp [h0] at hx

private theorem normalize_mem_unitBoundary {x : R3} (hx : x ≠ 0) :
    ‖x‖⁻¹ • x ∈ unitBoundary := by
  have hp := norm_pos_iff.mpr hx
  change ‖‖x‖⁻¹ • x‖=1
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']

private theorem correctedQuotient_stationary_right_scale {m : ℕ} (hm : Even m)
    (hhom : (correctedNumerator m).IsHomogeneous m) {x : R3} (hx : x ≠ 0)
    {r : ℝ} (hr : r ≠ 0) :
    fderiv ℝ (correctedQuotient m) (r • x)=0 ↔ fderiv ℝ (correctedQuotient m) x=0 :=
  degreeZero_stationarity_scale (fun y _ ht => correctedQuotient_scale hhom y ht) hr
    ((correctedQuotient_smooth hm (smul_ne_zero hr hx)).differentiableAt (by norm_num))

/-- For all large even orders the corrected quotient has exactly the
three archived stationary lines and no other stationary point off zero. -/
theorem correctedQuotient_critical_iff :
    ∀ᶠ m in evenOrders, ∀ x : R3, x ≠ 0 →
      (fderiv ℝ (correctedQuotient m) x=0 ↔
        ∃ i : Fin 3, ∃ c : ℝ, c ≠ 0 ∧ x=c • planePoint i) := by
  classical
  choose r hr hI using correctedQuotient_chart_injective_near_center
  obtain ⟨δ,hδ,hout⟩ := reference_gradient_lower_away hr
  have hEven : ∀ᶠ m in evenOrders, Even m := eventually_evenOrders.mpr (Eventually.of_forall fun _ h => h)
  have hhom := eventually_evenOrders.mpr (correctedNumerator_homogeneous.mono fun _ h _ => h)
  filter_upwards [Filter.eventually_all.mpr hI,hEven,hhom,correctedQuotient_centers_stationary,
      correctedQuotient_uniform_c2_on_compact unitBoundary_compact
        (by simp [unitBoundary]) hδ] with m hmI hm hHom hc hclose x hx
  let F := correctedQuotient m
  let a := ‖x‖⁻¹
  have ha : a ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hx)
  have hx' : a • x ∈ unitBoundary := normalize_mem_unitBoundary hx
  constructor
  · intro hstationary
    let y := a • x
    have hys : fderiv ℝ F y=0 := (correctedQuotient_stationary_right_scale hm hHom hx ha).mpr hstationary
    have hyne := unitBoundary_ne_zero hx'
    by_cases hb : ∃ i, y ∈ chartNeighborhood i (r i)
    · obtain ⟨i,hy⟩ := hb
      let z := transportChartInv i y
      let b := inverseAxisCoord i y
      have hbne : b ≠ 0 := hy.1
      have hz : z ∈ Metric.closedBall (0 : ChartVec i) (r i) :=
        Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hy.2.le)
      have hrepr : y=b • transportChart i z := transportChart_representative i hbne
      have hstat : fderiv ℝ F (transportChart i z)=0 := by
        rw [hrepr] at hys
        exact (correctedQuotient_stationary_right_scale hm hHom (transportChart_ne_zero i z) hbne).mp hys
      have hg (w : ChartVec i) :
          fderiv ℝ (F ∘ transportChart i) w =
            (fderiv ℝ F (transportChart i w)).comp (fderiv ℝ (transportChart i) w) :=
        fderiv_comp w ((correctedQuotient_smooth hm
          (transportChart_ne_zero i w)).differentiableAt (by norm_num))
          ((smooth_transportChart i w).differentiableAt (by simp))
      have hzeroz : fderiv ℝ (F ∘ transportChart i) z=0 := by
        rw [hg,hstat,ContinuousLinearMap.zero_comp]
      have hzero₀ : fderiv ℝ (F ∘ transportChart i) 0=0 := by
        rw [hg,transportChart_center,hc i,ContinuousLinearMap.zero_comp]
      have hz₀ : z=0 := hmI i hz (Metric.mem_closedBall_self (hr i).le) (hzeroz.trans hzero₀.symm)
      rw [hz₀,transportChart_center] at hrepr
      refine ⟨i,a⁻¹*b,mul_ne_zero (inv_ne_zero ha) hbne,?_⟩
      rw [← smul_smul,← hrepr]
      change x=a⁻¹ • (a • x)
      rw [smul_smul,inv_mul_cancel₀ ha,one_smul]
    · have hz : y ∈ unitBoundary \ ⋃ i, chartNeighborhood i (r i) :=
        ⟨hx',fun he => hb (mem_iUnion.mp he)⟩
      have hL := hout y hz
      have hg := (smooth_transportedScore hyne).differentiableAt (by simp)
      have hf := (correctedQuotient_smooth hm hyne).differentiableAt (by norm_num)
      have he := hclose y hx' 1 (by decide)
      rw [norm_iteratedFDeriv_one,fderiv_fun_sub hg hf,hys,sub_zero] at he
      exact False.elim ((not_lt_of_ge hL) he)
  · rintro ⟨i,c,hn,rfl⟩
    exact (correctedQuotient_stationary_right_scale hm hHom (planePoint_ne_zero i) hn).mpr (hc i)

#print axioms correctedQuotient_critical_iff

end Qi.RealConstruction
