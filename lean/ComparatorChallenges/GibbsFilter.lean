/- Frozen reference for family 036. Keep separate from the candidate import graph. -/
import NT.StatisticsAndLearning.GibbsFilter.Symmetry
import NT.StatisticsAndLearning.GibbsFilter.Upper
import NT.StatisticsAndLearning.GibbsFilter.DataAverage
import NT.StatisticsAndLearning.GibbsFilter.Parameter

namespace ParticleGibbs
open MeasureTheory Filter Set ProbabilityTheory Function
open scoped BigOperators Topology ProbabilityTheory
noncomputable section

theorem conditioned_linear_variance (θ : Bool) (z v : ℕ → Bool)
    (h : Tendsto (observedFrequency (fun t => wrongReading θ (z t))) atTop (𝓝 (1/5))) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ t : ℕ, (3/14:ℝ)^2*(t:ℝ) ≤ asymptoticVariance (positiveData z v) t (initialTest t)) ∧
      (∀ (t : ℕ) (f : Bool → Path t → ℝ), (∀ θ x, |f θ x| ≤ 1) →
        asymptoticVariance (positiveData z v) t f ≤ C*(t:ℝ)+1) := by
  let D := positiveData z v
  obtain ⟨B,hB,hU⟩ := both_frequency_ratios θ z v h
  refine ⟨(1+1/(model D).lo)*(36*B),by have := (model D).lo_pos; positivity,
    first_variance_lower D,?_⟩
  exact variance_upper_with_odds D (fun s t _ hst => hU s t hst)

/-- For either true parameter, iid direct reads with error probability one fifth
give the linear bound almost surely; no condition on the sensor sequence
is needed for this pathwise estimate. -/
theorem almost_sure_linear_variance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (θ : Bool) (z v : Ω → ℕ → Bool)
    (hInt : Integrable (fun ω => bit (wrongReading θ (z ω 0))) μ)
    (hInd : Pairwise (fun i j : ℕ =>
      IndepFun (fun ω => bit (wrongReading θ (z ω i))) (fun ω => bit (wrongReading θ (z ω j))) μ))
    (hId : ∀ i, IdentDistrib (fun ω => bit (wrongReading θ (z ω i)))
        (fun ω => bit (wrongReading θ (z ω 0))) μ μ)
    (hMean : (∫ ω, bit (wrongReading θ (z ω 0)) ∂μ)=1/5) :
    ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 ≤ C ∧
      (∀ t : ℕ, (3/14:ℝ)^2*(t:ℝ) ≤ asymptoticVariance (positiveData (z ω) (v ω)) t (initialTest t)) ∧
      (∀ (t : ℕ) (f : Bool → Path t → ℝ), (∀ θ x, |f θ x| ≤ 1) →
        asymptoticVariance (positiveData (z ω) (v ω)) t f ≤ C*(t:ℝ)+1) := by
  have h := strong_law_ae_real (fun i ω => bit (wrongReading θ (z ω i))) hInt hInd hId
  rw [hMean] at h
  filter_upwards [h] with ω hω
  exact conditioned_linear_variance θ (z ω) (v ω) hω

/-- The checked filter, both its finite-particle error theorem on the supported
submodel and its exact fixed-horizon variance limit. -/
theorem documented_particle_results :
    (∀ D t (f : Bool → Path t → ℝ),
        Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)*jointVariance D (N := n+1) (Nat.succ_pos n) t f)
          atTop (𝓝 (asymptoticVariance D t f))) ∧
    (∀ (v : ℕ → Bool) (N : ℕ) (hN : 0<N) (t : ℕ) (f : Bool → Path t → ℝ),
        (∀ θ x, |f θ x| ≤ 1) →
        jointMSE (zeroData v) hN t f ≤ (finiteConstant (zeroData v)*(t:ℝ)+1)/(N:ℝ)) ∧
    (∀ θ (z v : ℕ → Bool),
        Tendsto (observedFrequency (fun t => wrongReading θ (z t))) atTop (𝓝 (1/5)) →
        ∃ C : ℝ, 0 ≤ C ∧
          (∀ t : ℕ, (3/14:ℝ)^2*(t:ℝ) ≤ asymptoticVariance (positiveData z v) t (initialTest t)) ∧
          (∀ (t : ℕ) (f : Bool → Path t → ℝ), (∀ θ x, |f θ x| ≤ 1) →
            asymptoticVariance (positiveData z v) t f ≤ C*(t:ℝ)+1)) ∧
    (∀ (t : ℕ) (θ : Bool) (f : Reading t → Bool → Path t → ℝ),
      (∀ r θ x, |f r θ x| ≤ 1) →
      (dataLaw t θ).mean (fun r => asymptoticVariance (readings r) t (f r)) ≤
        (1+1/(9/100:ℝ))*144*(t:ℝ)+1) ∧
    (∀ θ (z v : ℕ → Bool),
        Tendsto (observedFrequency (fun t => wrongReading θ (z t))) atTop (𝓝 (1/5)) →
        Tendsto (fun t => asymptoticVariance (positiveData z v) t (parameterTest (!θ) t)) atTop (𝓝 0)) :=
  ⟨variance_limit,fun _ _ hN => deterministic_direct_MSE _ hN,conditioned_linear_variance,data_averaged_variance_le,parameter_variance_tendsto_zero⟩

#print axioms documented_particle_results
#print axioms almost_sure_linear_variance
end
end ParticleGibbs
