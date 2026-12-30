import NT.DynamicalSystems.BasinCrisis.AngularSlopeCone
import NT.DynamicalSystems.BasinCrisis.CoupledErgodicHistory

namespace BasinCrisis

open Set Function MeasureTheory
open scoped Topology BasinCrisis

noncomputable section

def chartAngleBound (lo hi S : ℝ) : Set (HistoryCharts (BandState lo hi)) :=
  {Γ | ∀ s t : PlaqueInterval,
    dist (((Γ 0).1 s : BandState lo hi) : State).2.1
         (((Γ 0).1 t : BandState lo hi) : State).2.1 ≤ S*dist s t}

theorem chartAngleBound_closed (lo hi S : ℝ) : IsClosed (chartAngleBound lo hi S) := by
  have hc (t : PlaqueInterval) :
      Continuous (fun Γ : HistoryCharts (BandState lo hi) => (((Γ 0).1 t : BandState lo hi) : State).2.1) :=
    continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp
      ((continuous_eval_const t).comp (continuous_subtype_val.comp (continuous_apply 0)))))
  have he : chartAngleBound lo hi S=
      ⋂ s : PlaqueInterval, ⋂ t : PlaqueInterval,
        {Γ | dist (((Γ 0).1 s : BandState lo hi) : State).2.1
                  (((Γ 0).1 t : BandState lo hi) : State).2.1 ≤ S*dist s t} := by
    ext Γ
    simp only [chartAngleBound,mem_setOf_eq,mem_iInter]
  rw [he]
  exact isClosed_iInter fun s => isClosed_iInter fun t =>
    isClosed_le ((hc s).dist (hc t)) continuous_const

/-- The lifted angular cone descends to a closed bound on the
physical charts, so restriction to components and weak limits
preserve the bound without choosing a real representative. -/
theorem coupled_chart_angle_property
    (k : ℕ) (hk : 2≤k) {δ : ℝ} (hδ : 0≤δ) (hδ' : δ≤1/8)
    (ν ε η μ : ℝ)
    (L : LiftState→LiftState) (hL : ContDiff ℝ 2 L)
    (F : State→State) (hLift : Semiconj liftProjection L F)
    (lo hi : ℝ) (hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi))
    {Λ A B H : ℝ} (D : HorizontalConeJetBounds L (liftProjection ⁻¹' physicalWindow lo hi) Λ A B H)
    (hNear : ∀ p : LiftState, p.2.2∈Icc lo hi →
      ‖fderiv ℝ L p-fderiv ℝ (referenceRealLift k δ ν ε η μ) p‖≤δ)
    (z : ℝ×ℝ) (hz : z.2∈Icc lo hi) (W : SeedInterval := .unit) :
    PresentChartProperty L z lo hi (chartAngleBound lo hi (4*δ/(4*(k:ℝ)-1))) W := by
  let S := 4*δ/(4*(k:ℝ)-1)
  have hk' : (2:ℝ)≤k := by exact_mod_cast hk
  have hS : 0≤S := div_nonneg (by positivity) (by linarith only [hk'])
  let angleProj := ContinuousLinearMap.fst ℝ ℝ ℝ
  have hK (n : ℕ) (x : ℝ) : (L^[n]) (x,z)∈liftProjection ⁻¹' physicalWindow lo hi := by
    change liftProjection ((L^[n]) (x,z))∈physicalWindow lo hi
    rw [hLift.iterate_right n]
    exact (hIn.iterate n) hz
  intro n j inv H _ hInv hH s t
  rw [hH,hH]
  let u := inv ((j:ℝ)+(s:ℝ))
  let v := inv ((j:ℝ)+(t:ℝ))
  have h := lifted_center_observable_width L hL D angleProj hS
    (fun p hp w hw hw' => angular_slope_step_of_reference_near hk hδ hδ' ν ε η μ L p w hw (hNear p hp) hw')
    z hK n u v
  have hu : ((L^[n]) (u,z)).1=(j:ℝ)+(s:ℝ) := hInv _
  have hv : ((L^[n]) (v,z)).1=(j:ℝ)+(t:ℝ) := hInv _
  rw [hu,hv,add_sub_add_left_eq_sub] at h
  have hMetric (x y : ℝ) : dist (x:Circle) (y:Circle)≤|x-y| := by
    rw [dist_eq_norm,←AddCircle.coe_sub,←Real.norm_eq_abs]
    exact QuotientAddGroup.norm_mk_le_norm
  change dist ((((L^[n]) (u,z)).2.1):Circle) ((((L^[n]) (v,z)).2.1):Circle)≤S*dist (s:ℝ) (t:ℝ)
  rw [Real.dist_eq]
  exact (hMetric _ _).trans h

theorem angular_cone_small {k : ℕ} (hk : 321≤k) {δ : ℝ} (hδ : 0≤δ) :
    4*δ/(4*(k:ℝ)-1)≤δ/320 := by
  have hk' : (321:ℝ)≤k := by exact_mod_cast hk
  apply (div_le_iff₀ (show 0 < 4*(k:ℝ)-1 by linarith only [hk'])).2
  have hh := mul_le_mul_of_nonneg_left (show (1280:ℝ)≤4*(k:ℝ)-1 by linarith only [hk'])
    (show 0≤δ/320 by positivity)
  linarith only [hh]

#print axioms chartAngleBound_closed
#print axioms coupled_chart_angle_property
#print axioms angular_cone_small

end
end BasinCrisis
