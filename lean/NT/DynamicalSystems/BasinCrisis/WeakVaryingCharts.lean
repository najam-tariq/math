import NT.DynamicalSystems.BasinCrisis.InvariantPlaqueLaw
import Mathlib.Topology.ContinuousMap.Compact

namespace BasinCrisis

open Set Function Filter MeasureTheory Topology
open scoped Topology ENNReal NNReal BoundedContinuousFunction BasinCrisis

noncomputable section

/-- Uniform convergence of compact-state observations can be
combined with weak convergence of their laws. -/
theorem integral_continuousMap_weak_tendsto {X I : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {l : Filter I}
    {fs : I→C(X,ℝ)} {f : C(X,ℝ)} (hF : Tendsto fs l (𝓝 f))
    {νs : I→ProbabilityMeasure X} {ν : ProbabilityMeasure X} (hν : Tendsto νs l (𝓝 ν)) :
    Tendsto (fun i => ∫ x, fs i x ∂(νs i : Measure X)) l (𝓝 (∫ x, f x ∂(ν : Measure X))) := by
  let E := ContinuousMap.equivBoundedOfCompact X ℝ
  have hE : Continuous E := (ContinuousMap.isUniformEmbedding_equivBoundedOfCompact X ℝ).isUniformInducing.isInducing.continuous
  have h₀ : Tendsto (fun i => E (fs i)-E f) l (𝓝 0) := by
    simpa only [Function.comp_def,sub_self] using (hE.continuousAt.tendsto.comp hF).sub
      (tendsto_const_nhds : Tendsto (fun _ : I => E f) l (𝓝 (E f)))
  have hError : Tendsto (fun i => (∫ x, fs i x ∂(νs i : Measure X))-(∫ x, f x ∂(νs i : Measure X))) l (𝓝 0) := by
    refine squeeze_zero_norm
      (f:=fun i => (∫ x, fs i x ∂(νs i : Measure X))-(∫ x, f x ∂(νs i : Measure X)))
      (a:=fun i => ‖E (fs i)-E f‖) (fun i => ?_) ?_
    · have h1 := (E (fs i)).integrable (μ:=(νs i : Measure X))
      have h2 := (E f).integrable (μ:=(νs i : Measure X))
      change ‖(∫ x, (E (fs i)) x ∂(νs i : Measure X))-(∫ x, (E f) x ∂(νs i : Measure X))‖≤_
      rw [←integral_sub h1 h2]
      simpa only [probReal_univ,mul_one] using
        norm_integral_le_of_norm_le_const (μ:=(νs i : Measure X))
          (ae_of_all _ (E (fs i)-E f).norm_coe_le_norm)
    · simpa only [norm_zero] using continuous_norm.continuousAt.tendsto.comp h₀
  have hFix : Tendsto (fun i => ∫ x, f x ∂(νs i : Measure X)) l (𝓝 (∫ x, f x ∂(ν : Measure X))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν (E f)
  simpa only [sub_add_cancel,zero_add] using hError.add hFix

/-- A continuous operation on a parameter and a compact state
can be evaluated with both the parameter and the state law
varying. -/
theorem weak_map_varying_parameter {P X Y I : Type*}
    [TopologicalSpace P] [TopologicalSpace X] [CompactSpace X] [LocallyCompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {l : Filter I} {p : I→P} {p₀ : P}
    {νs : I→ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (e : P×X→Y) (hE : Continuous e)
    (hp : Tendsto p l (𝓝 p₀)) (hν : Tendsto νs l (𝓝 ν)) :
    Tendsto (fun i => (νs i).map (f:=fun x => e (p i,x))
      (hE.comp (continuous_const.prodMk continuous_id)).measurable.aemeasurable)
      l (𝓝 (ν.map (f:=fun x => e (p₀,x))
        (hE.comp (continuous_const.prodMk continuous_id)).measurable.aemeasurable)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let g (p : P) : C(X,ℝ) := ⟨fun x => f (e (p,x)),f.continuous.comp
    (hE.comp (continuous_const.prodMk continuous_id))⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry _
    (f.continuous.comp hE)
  have hu := integral_continuousMap_weak_tendsto (hg.continuousAt.tendsto.comp hp) hν
  have hEq (p : P) (m : ProbabilityMeasure X) :
      (∫ y, f y ∂(m.map (f:=fun x => e (p,x))
        (hE.comp (continuous_const.prodMk continuous_id)).measurable.aemeasurable : Measure Y))=
      ∫ x, g p x ∂(m : Measure X) := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact integral_map (hE.comp (continuous_const.prodMk continuous_id)).measurable.aemeasurable
      f.continuous.aestronglyMeasurable
  simp_rw [hEq]
  exact hu

theorem weak_full_closed {Y I : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [HasOuterApproxClosed Y] {l : Filter I} [NeBot l]
    {ζs : I→ProbabilityMeasure Y} {ζ : ProbabilityMeasure Y} (hζ : Tendsto ζs l (𝓝 ζ))
    {K : Set Y} (hK : IsClosed K) (h : ∀ᶠ j in l, (ζs j : Measure Y) Kᶜ=0) :
    (ζ : Measure Y) Kᶜ=0 := by
  have h₀ : Tendsto (fun j => (ζs j : Measure Y) Kᶜ) l (𝓝 0) := tendsto_const_nhds.congr' (h.mono fun _ h => h.symm)
  have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hζ hK.isOpen_compl
  rw [h₀.liminf_eq] at hle
  exact le_antisymm hle bot_le

theorem appendPresent_joint_continuous {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] :
    Continuous (fun u : C(X,X)×(ℕ→X) => appendPresent (u.1 : X→X) u.2) := by
  apply continuous_pi
  intro i
  cases i with
  | zero =>
    exact continuous_fst.eval ((continuous_apply 0).comp continuous_snd)
  | succ i => exact (continuous_apply i).comp continuous_snd

theorem weak_limit_preserves_history_shift {X I : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {l : Filter I} [NeBot l]
    {Fs : I→C(X,X)} {F : C(X,X)} (hF : Tendsto Fs l (𝓝 F))
    {νs : I→ProbabilityMeasure (ℕ→X)} {ν : ProbabilityMeasure (ℕ→X)} (hν : Tendsto νs l (𝓝 ν))
    (hInv : ∀ᶠ j in l, MeasurePreserving (appendPresent (Fs j)) (νs j : Measure (ℕ→X)) (νs j : Measure (ℕ→X))) :
    MeasurePreserving (appendPresent F) (ν : Measure (ℕ→X)) (ν : Measure (ℕ→X)) := by
  let e (p : C(X,X)×(ℕ→X)) := appendPresent p.1 p.2
  have hE : Continuous e := appendPresent_joint_continuous
  have hLim := weak_map_varying_parameter e hE hF hν
  let μ := ν.map (f:=appendPresent F) (appendPresent_continuous F.continuous).measurable.aemeasurable
  change Tendsto (fun j => (νs j).map (f:=appendPresent (Fs j))
    (appendPresent_continuous (Fs j).continuous).measurable.aemeasurable) l (𝓝 μ) at hLim
  have heq : μ = ν := tendsto_nhds_unique hLim (hν.congr' (hInv.mono fun j hj => Subtype.ext hj.map_eq.symm))
  exact ⟨(appendPresent_continuous F.continuous).measurable,congrArg ProbabilityMeasure.toMeasure heq⟩

set_option maxHeartbeats 600000 in
/-- The upper density bound alone is enough to recover exactly
uniform horizontal length in the limit, since both laws
have mass one. -/
theorem weak_joint_limit_uniform_of_upper {P U I : Type*}
    [PseudoMetricSpace P] [PseudoMetricSpace U] [SecondCountableTopology P] [SecondCountableTopology U]
    [MeasurableSpace P] [MeasurableSpace U] [BorelSpace P] [BorelSpace U]
    {l : Filter I} [NeBot l] {ζs : I→ProbabilityMeasure (P×U)} {ζ : ProbabilityMeasure (P×U)}
    (hζ : Tendsto ζs l (𝓝 ζ)) (dx : ProbabilityMeasure U) {cs : I→ℝ≥0} (hc : Tendsto cs l (𝓝 1))
    (h : ∀ᶠ j in l, (ζs j : Measure (P×U))≤(cs j : ℝ≥0∞) • plaqueProduct (dx : Measure U) (ζs j : Measure (P×U))) :
    (ζ : Measure (P×U))=plaqueProduct (dx : Measure U) (ζ : Measure (P×U)) := by
  let productRef (p : ProbabilityMeasure (P×U)) : ProbabilityMeasure (P×U) :=
    (p.map measurable_fst.aemeasurable).prod dx
  have hC : Continuous productRef := ProbabilityMeasure.continuous_prod.comp
    ((ProbabilityMeasure.continuous_map continuous_fst).prodMk continuous_const)
  have hR := hC.continuousAt.tendsto.comp hζ
  have hu : (ζ : Measure (P×U))≤(productRef ζ : Measure (P×U)) := by
    simpa only [ENNReal.coe_one,one_smul] using probability_le_smul_of_tendsto hζ hR hc h
  have H : (ζ : Measure (P×U))=(productRef ζ : Measure (P×U)) :=
    Measure.eq_of_le_of_measure_univ_eq hu (by rw [measure_univ,measure_univ])
  exact H

#print axioms weak_map_varying_parameter
#print axioms weak_limit_preserves_history_shift
#print axioms weak_joint_limit_uniform_of_upper

end
end BasinCrisis
