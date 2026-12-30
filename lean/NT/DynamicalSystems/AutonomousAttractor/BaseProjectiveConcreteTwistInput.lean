import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveConcreteMinimality
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveParameterFubini
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveSplitFromNorms

namespace AutonomousStrange.BaseProjective

open Set Filter Function MeasureTheory
open scoped Topology ENNReal
noncomputable section

/-- The measurable unstable line has a negative integrated fiber
exponent. The logarithmic one-step stretch sums to the literal
forward product norm on this covariant graph. -/
theorem negativeFiberGraphInput_of_positive_exponent (p : Parameter)
    (hα : Irrational p.1) (hPos : 0<averagedPlaneExponent p) :
    NegativeFiberGraphInput p := by
  letI : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  have hNorm := operator_norm_exponents_ae_averaged p hα
  have hRates := two_sided_vector_decay_ae_of_operator_limits p hPos hPos hNorm.1 hNorm.2
  have hData : ∀ᵐ θ ∂(volume : Measure UnitAddCircle), ∃ (u s : ℂ) (Lu Ls : ℝ),
      wedge u s≠0 ∧ 0<Lu ∧ Ls<0 ∧ growthLimit p θ u Lu ∧ growthLimit p θ s Ls ∧
        Tendsto (fun n : ℕ => ‖planeBackOrbit p θ u n‖) atTop (𝓝 0) := by
    filter_upwards [hRates] with θ hθ
    obtain ⟨u,s,hw,hu,hs,_,hBack⟩ := hθ
    exact ⟨u,s,averagedPlaneExponent p,-averagedPlaneExponent p,hw,hPos,neg_lt_zero.mpr hPos,hu,hs,hBack⟩
  obtain ⟨u,s,hum,_,hCov,hSplit⟩ := measurable_covariant_lines_of_two_sided_decay p hData
  have hUCov := hCov.mono fun _ h => h.1
  refine ⟨u,hum,hUCov,?_⟩
  have hBirkhoff := birkhoffAverage_ae_tendsto_integral_of_ergodic
    (basePhaseShift_ergodic p hα) (graphStepLog_measurable p u hum) (graphStepLog_abs_le p u)
  obtain ⟨θ,hθ,hSum,hRatesθ⟩ :=
    ((hBirkhoff.and ((ae_log_planeOrbit_on_graph p u hUCov).and hSplit))).exists
  obtain ⟨v,w,hv,hw,Lu,Ls,hW,hvLine,hwLine,hLu,hLs,hvRate,hwRate⟩ := hRatesθ
  obtain ⟨c,hc⟩ := exists_real_mul_representative hv (u θ) hvLine
  have hc₀ : c≠0 := by
    intro h
    exact representativeVector_ne _ (by rw [hc,h,Complex.ofReal_zero,zero_mul])
  have hG : growthLimit p θ (representativeVector (u θ)) Lu := by
    rw [hc]
    exact growthLimit_real_smul p θ hv hc₀ hvRate
  have hAvg : growthLimit p θ (representativeVector (u θ))
      (∫ y : UnitAddCircle, graphStepLog p u y) := by
    apply hθ.congr
    intro n
    rw [real_birkhoffAverage_eq_div,←hSum n]
  have hEq : (∫ y : UnitAddCircle, graphStepLog p u y)=Lu := tendsto_nhds_unique hAvg hG
  simp_rw [graphFiberLog_eq,integral_const_mul]
  rw [hEq]
  linarith

private theorem negativeFiberGraphInput_twist_congr {α τ t : ℝ} {a : Pos}
    (h : (τ:UnitAddCircle)=(t:UnitAddCircle)) (hT : NegativeFiberGraphInput (α,a,t)) :
    NegativeFiberGraphInput (α,a,τ) := by
  obtain ⟨u,hum,hCov,hNeg⟩ := hT
  refine ⟨u,hum,?_,?_⟩
  · filter_upwards [hCov] with θ hθ
    change u (θ+(α:UnitAddCircle))=stretch a (u θ)+BaseSine.forcing θ+(τ:UnitAddCircle)
    rw [h]
    exact hθ
  · have hLog : graphFiberLog (α,a,τ) u=graphFiberLog (α,a,t) u := by
      funext θ
      rw [graphFiberLog_eq,graphFiberLog_eq]
      simp only [graphStepLog,planeStep,norm_mul,Circle.norm_coe,one_mul]
    rwa [hLog]

private theorem projected_measurable_region {T : Set ℝ} (hT : MeasurableSet T)
    (hSub : T⊆Ioc (0:ℝ) 1) :
    let U := ((↑) : ℝ→UnitAddCircle) '' T
    MeasurableSet U ∧ volume U=volume T := by
  dsimp only
  let q : ℝ→UnitAddCircle := (↑)
  let U := q '' T
  let t (x : UnitAddCircle) : ℝ := (AddCircle.equivIoc (1:ℝ) 0 x).val
  have hm : Measurable t := measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (1:ℝ) 0).measurable
  have ht (x : ℝ) (hx : x∈Ioc (0:ℝ) 1) : t (q x)=x :=
    congrArg Subtype.val (AddCircle.equivIoc_coe_eq (by simpa only [zero_add] using hx))
  have hq (θ : UnitAddCircle) : q (t θ)=θ := (AddCircle.equivIoc (1:ℝ) 0).symm_apply_apply θ
  have he : U=t ⁻¹' T := by
    ext θ
    constructor
    · rintro ⟨x,hx,rfl⟩
      change t (q x)∈T
      rwa [ht x (hSub hx)]
    · intro hθ
      exact ⟨t θ,hθ,hq θ⟩
  have hU : MeasurableSet U := he.symm ▸ hT.preimage hm
  refine ⟨hU,?_⟩
  change volume U=_
  rw [AddCircle.add_projection_respects_measure (T := (1:ℝ)) 0 hU,zero_add]
  have hExact : q ⁻¹' U∩Ioc (0:ℝ) 1=T := by
    ext x
    constructor
    · rintro ⟨hx,hxI⟩
      rw [he] at hx
      change t (q x)∈T at hx
      rwa [ht x hxI] at hx
    · intro hx
      exact ⟨⟨x,hx,rfl⟩,hSub hx⟩
  exact congrArg volume hExact

/-- The precise twist slice input of the four-parameter proof,
now a theorem for the concrete sine family. The real slice
projects inside one fundamental interval, and the invariant
graph and its integral do not depend on the lift of the twist. -/
theorem concrete_twist_slice_input (σ : ℝ) (hσ : 0<σ) :
    ∃ A : ℝ, 1<A ∧ TwistSliceInput σ A := by
  obtain ⟨B,hB,h⟩ := concrete_positive_exponent_minimal_twists σ hσ 1 1536 (by decide) (by decide)
  have hB₀ : 0≤B := by linarith
  refine ⟨B^2,by nlinarith,?_⟩
  intro α hα a ha
  let b := Real.sqrt a.1
  have hb : B≤b := (Real.le_sqrt hB₀ a.2.le).2 ha.le
  obtain ⟨hb₀,T,hMeas,hVol,hSub,hRes⟩ := h b hb α hα.2
  have hAnis : scaleAnisotropy b hb₀=a := Subtype.ext (Real.sq_sqrt a.2.le)
  have hT : T⊆Ioc (0:ℝ) 1 := by
    intro x hx
    have hh : x∈Icc (1/8:ℝ) (3/8) := hSub hx
    exact ⟨by linarith only [hh.1],by linarith only [hh.2]⟩
  let U := ((↑) : ℝ→UnitAddCircle) '' T
  obtain ⟨hU,hUVol⟩ := projected_measurable_region hMeas hT
  refine ⟨U,hU,by rwa [hUVol],?_⟩
  intro τ hτ
  obtain ⟨t,ht,hte⟩ := hτ
  obtain ⟨hMin,hPos⟩ := hRes t ht
  rw [hAnis] at hMin hPos
  have hF : (baseReturn (α,a,τ) : Torus→Torus)=(baseReturn (α,a,t) : Torus→Torus) := by
    funext z
    change (z.1+(α:UnitAddCircle),stretch a z.2+BaseSine.forcing z.1+(τ:UnitAddCircle)) =
      (z.1+(α:UnitAddCircle),stretch a z.2+BaseSine.forcing z.1+(t:UnitAddCircle))
    rw [hte]
  refine ⟨hF.symm ▸ hMin,negativeFiberGraphInput_twist_congr hte.symm ?_⟩
  exact negativeFiberGraphInput_of_positive_exponent (α,a,t)
    (BaseDiophantine.irrational_of_mem_good hσ hα.2) hPos

#print axioms negativeFiberGraphInput_of_positive_exponent
#print axioms concrete_twist_slice_input

end
end AutonomousStrange.BaseProjective
