import NT.DynamicalSystems.AutonomousAttractor.ResponseProductPhysicalCover
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.Compact

namespace AutonomousStrange.BaseProjective

open Filter Function Set MeasureTheory
open scoped Topology BigOperators
noncomputable section

/-- Cesàro averages of a real test along the rotation. -/
def realOrbitAverage {X : Type*} (F : X→X) (g : X→ℝ) (a : X) (n : ℕ) : ℝ :=
  (∑ j ∈ Finset.range n, g ((F^[j]) a))/(n:ℝ)

theorem realOrbitAverage_sub_bound {X : Type*} (F : X→X) {g k : X→ℝ} (a : X) {n : ℕ} (hn : 0<n)
    {A : ℝ} (h : ∀ x, |g x-k x|≤A) :
    |realOrbitAverage F g a n-realOrbitAverage F k a n|≤A := by
  have hN : 0<(n:ℝ) := by exact_mod_cast hn
  unfold realOrbitAverage
  rw [← sub_div,← Finset.sum_sub_distrib,abs_div,abs_of_pos hN]
  apply (div_le_iff₀ hN).2
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Finset.range n, A := Finset.sum_le_sum (fun j _ => h ((F^[j]) a))
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm]

/-- Pointwise convergence for individual bounded measurable observations
of a system implies simultaneous convergence for all continuous tests
of a measurable lift into a compact metrizable space. -/
theorem ae_empirical_compactLift_of_pointwise
    {Ω Y : Type*} [MeasurableSpace Ω] [MetricSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (F : Ω→Ω) (J : Ω→Y) (hJ : Measurable J)
    (hPoint : ∀ g : Ω→ℝ, Measurable g → (∃ A : ℝ, ∀ a, |g a|≤A) →
      ∀ᵐ a ∂μ, Tendsto (realOrbitAverage F g a) atTop (𝓝 (∫ b, g b ∂μ))) :
    ∀ᵐ a ∂μ, ∀ f : C(Y,ℝ),
      Tendsto (realOrbitAverage F (f ∘ J) a) atTop (𝓝 (∫ b, f (J b) ∂μ)) := by
  obtain ⟨S,hS,hDense⟩ := TopologicalSpace.exists_countable_dense C(Y,ℝ)
  letI : Countable S := hS.to_subtype
  have hb (f : C(Y,ℝ)) : ∀ a, |f (J a)|≤‖f‖ := fun a =>
    Real.norm_eq_abs (f (J a)) ▸ f.norm_coe_le_norm (J a)
  have hi (f : C(Y,ℝ)) : Integrable (f ∘ J) μ :=
    (integrable_const ‖f‖).mono' (f.continuous.measurable.comp hJ).aestronglyMeasurable
      (Eventually.of_forall fun a => by simpa only [Real.norm_eq_abs] using hb f a)
  have hSeq (k : S) : ∀ᵐ a ∂μ, Tendsto (realOrbitAverage F ((k : C(Y,ℝ)) ∘ J) a) atTop
      (𝓝 (∫ b, (k : C(Y,ℝ)) (J b) ∂μ)) :=
    hPoint _ ((k : C(Y,ℝ)).continuous.measurable.comp hJ) ⟨‖(k : C(Y,ℝ))‖,hb k⟩
  filter_upwards [ae_all_iff.2 hSeq] with a ha
  intro f
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨k,hk,hClose⟩ := Metric.mem_closure_iff.1 (hDense f) (ε/3) (by positivity)
  have hSmall : ‖f-k‖<ε/3 := by simpa only [dist_eq_norm] using hClose
  have hU (b : Ω) : |f (J b)-k (J b)|≤ε/3 := by
    have h := (f-k).norm_coe_le_norm (J b)
    change ‖f (J b)-k (J b)‖≤‖f-k‖ at h
    rw [Real.norm_eq_abs] at h
    exact h.trans hSmall.le
  have hI : |(∫ b, f (J b) ∂μ)-(∫ b, k (J b) ∂μ)|≤ε/3 := by
    have hfI : Integrable (fun b => f (J b)) μ := hi f
    have hkI : Integrable (fun b => k (J b)) μ := hi k
    rw [← integral_sub hfI hkI,← Real.norm_eq_abs]
    have h := norm_integral_le_of_norm_le_const
      (μ := μ) (C := ε/3) (f := fun b => f (J b)-k (J b))
      (Eventually.of_forall fun b => by rw [Real.norm_eq_abs]; exact hU b)
    simpa [measureReal_def] using h
  filter_upwards [eventually_gt_atTop (0:ℕ),Metric.tendsto_nhds.mp (ha ⟨k,hk⟩) (ε/3) (by positivity)]
    with n hn hn'
  have hN : |realOrbitAverage F (f ∘ J) a n-realOrbitAverage F (k ∘ J) a n|≤ε/3 :=
    realOrbitAverage_sub_bound F a hn hU
  rw [Real.dist_eq] at hn' ⊢
  have htri₁ := abs_sub_le (realOrbitAverage F (f ∘ J) a n) (realOrbitAverage F (k ∘ J) a n)
    (∫ b, f (J b) ∂μ)
  have htri₂ := abs_sub_le (realOrbitAverage F (k ∘ J) a n) (∫ b, k (J b) ∂μ) (∫ b, f (J b) ∂μ)
  rw [abs_sub_comm (∫ b, k (J b) ∂μ)] at htri₂
  linarith only [hN,hI,hn',htri₁,htri₂]

/-- For the literal graph, simultaneous rotation convergence follows
from the ordinary scalar pointwise ergodic conclusion on this rotation. -/
theorem rotationGraphEmpirical_ae_of_pointwise (p : Parameter) (i : SmoothResponseChoice)
    (d : ClockDenominators) (line : UnitAddCircle→UnitAddCircle) (hmeas : Measurable line)
    (hPoint : ∀ g : RotationBase→ℝ, Measurable g → (∃ A : ℝ, ∀ a, |g a|≤A) →
       ∀ᵐ a ∂ClockDenominators.sectionHaar,
          Tendsto (realOrbitAverage (d.sectionRotation p.1) g a) atTop
            (𝓝 (∫ b, g b ∂ClockDenominators.sectionHaar))) :
    ∀ᵐ a ∂ClockDenominators.sectionHaar, RotationGraphEmpirical p i d line a := by
  letI : IsProbabilityMeasure ClockDenominators.sectionHaar := ⟨by
    change ((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle)) univ=1
    rw [← univ_prod_univ,Measure.prod_prod,UnitAddCircle.measure_univ,one_mul]⟩
  let J (a : RotationBase) : Torus×UnitAddCircle := ((a.2,line a.2),a.1)
  have hJ : Measurable J := (measurable_snd.prodMk (hmeas.comp measurable_snd)).prodMk measurable_fst
  filter_upwards [ae_empirical_compactLift_of_pointwise (d.sectionRotation p.1) J hJ hPoint] with a ha
  intro f hf _
  let fc : C(Torus×UnitAddCircle,ℝ) := ⟨f ∘ sectionGraphPoint p i,hf.comp (continuous_sectionGraphPoint p i)⟩
  exact ha fc

variable (p : Parameter) (i : SmoothResponseChoice) (d : ClockDenominators)
  (line : UnitAddCircle→UnitAddCircle) (c : ℝ) {B : ℝ} (hB : 0≤B)
  (hPulse : ∀ s, sectionPulse s≤B)
  (hR : ∀ x, |cosineRoof d.q c x-1|≤(2*(B+1))⁻¹)

open ResponseTriangular

theorem invariantProductMeasure_physical_ae_cover_of_pointwise
    (hmeas : Measurable line)
    (hβ : Irrational d.beta) (stable : UnitAddCircle→UnitAddCircle)
    (hStable : Measurable stable)
    (hCov : ∀ᵐ θ ∂(volume : Measure UnitAddCircle),
      line (θ+(p.1:UnitAddCircle))=(baseReturn p (θ,line θ)).2)
    (hSplit : ∀ᵐ θ ∂(volume : Measure UnitAddCircle),
      ∃ (u s : ℂ) (hu : u≠0) (hs : s≠0) (Lu Ls : ℝ),
        wedge u s≠0 ∧ circleLine u hu=line θ ∧ circleLine s hs=stable θ ∧
        0<Lu ∧ Ls<0 ∧ growthLimit p θ u Lu ∧ growthLimit p θ s Ls)
    (hPoint : ∀ g : RotationBase→ℝ, Measurable g → (∃ A : ℝ, ∀ a, |g a|≤A) →
       ∀ᵐ a ∂ClockDenominators.sectionHaar,
          Tendsto (realOrbitAverage (d.sectionRotation p.1) g a) atTop
            (𝓝 (∫ b, g b ∂ClockDenominators.sectionHaar))) :
    ∀ᵐ z ∂(volume : Measure (ℝ×V)),
      ∀ f : ProductPhaseSpace→ℝ, Continuous f → (∃ A : ℝ, ∀ w, |f w|≤A) →
        Tendsto (fun t : ℝ => (∫ s in (0:ℝ)..t, f (productTime p d.beta i d.strict c hB hPulse hR s (passageProject z)))/t)
          atTop (𝓝 (∫ w, f w ∂(invariantProductMeasure p i d line c hB hPulse hR))) :=
  invariantProductMeasure_physical_ae_cover_of_split p i d line c hB hPulse hR hmeas hβ stable
    hStable hCov hSplit (rotationGraphEmpirical_ae_of_pointwise p i d line hmeas hPoint)

#print axioms ae_empirical_compactLift_of_pointwise
#print axioms rotationGraphEmpirical_ae_of_pointwise
#print axioms invariantProductMeasure_physical_ae_cover_of_pointwise

end
end AutonomousStrange.BaseProjective
