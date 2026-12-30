import NT.DynamicalSystems.BasinCrisis.HistoryExtension
import NT.DynamicalSystems.BasinCrisis.PlaqueBirkhoff

namespace BasinCrisis

open Filter Function Set MeasureTheory
open scoped Topology BoundedContinuousFunction BasinCrisis

noncomputable section

def dropPresent {X : Type*} (p : ℕ→X) : ℕ→X := fun i => p (i+1)

theorem dropPresent_continuous {X : Type*} [TopologicalSpace X] :
    Continuous (dropPresent : (ℕ→X)→ℕ→X) :=
  continuous_pi fun i => continuous_apply (i+1)

theorem dropPresent_measurable {X : Type*} [MeasurableSpace X] :
    Measurable (dropPresent : (ℕ→X)→ℕ→X) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (i+1)

theorem dropPresent_iterate {X : Type*} (p : ℕ→X) (n i : ℕ) :
    ((dropPresent^[n]) p) i=p (i+n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    simpa only [dropPresent,Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_comm n 1] using ih (i+1)

theorem dropPresent_preserves {X : Type*} [MeasurableSpace X] {F : X→X}
    {μ : Measure (ℕ→X)} (h : MeasurePreserving (appendPresent F) μ μ) :
    MeasurePreserving dropPresent μ μ := by
  refine ⟨dropPresent_measurable,?_⟩
  calc
    _ = (μ.map (appendPresent F)).map dropPresent := by rw [h.map_eq]
    _ = μ := by
      rw [Measure.map_map dropPresent_measurable h.measurable,
        show dropPresent ∘ appendPresent F=id from rfl,Measure.map_id]

/-- On a compact product history space, coordinatewise shrinking
of the distance between two moving histories makes every
continuous observable asymptotically agree. -/
theorem tape_test_sub_tendsto_zero {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : (ℕ→X)→ℝ) (hf : Continuous f) (u v : ℕ→ℕ→X)
    (h : ∀ i, Tendsto (fun n => dist (u n i) (v n i)) atTop (𝓝 0)) :
    Tendsto (fun n => f (u n)-f (v n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  by_contra! hBad
  let K : Set ((ℕ→X)×(ℕ→X)) := {p | ε ≤ |f p.1-f p.2|}
  have hK : IsClosed K :=
    isClosed_le continuous_const ((hf.comp continuous_fst).sub (hf.comp continuous_snd)).abs
  have hFreq : ∃ᶠ n in atTop, (u n,v n)∈K :=
    hBad.mono fun {n} hn => by
      change ε≤|f (u n)-f (v n)|
      simpa only [Real.dist_eq,sub_zero] using hn
  obtain ⟨⟨x,y⟩,hxy,φ,hφ,hLim⟩ := hK.isCompact.tendsto_subseq' hFreq
  have he (i : ℕ) : x i=y i := by
    have h₁ : Tendsto (fun n => u (φ n) i) atTop (𝓝 (x i)) :=
      ((continuous_apply i).comp continuous_fst).continuousAt.tendsto.comp hLim
    have h₂ : Tendsto (fun n => v (φ n) i) atTop (𝓝 (y i)) :=
      ((continuous_apply i).comp continuous_snd).continuousAt.tendsto.comp hLim
    have h₃ : Tendsto (fun n => dist (u (φ n) i) (v (φ n) i)) atTop (𝓝 (dist (x i) (y i))) :=
      continuous_dist.continuousAt.tendsto.comp (h₁.prodMk_nhds h₂)
    exact dist_eq_zero.mp (tendsto_nhds_unique h₃ ((h i).comp hφ.tendsto_atTop))
  have hEq : x=y := funext he
  change ε≤|f x-f y| at hxy
  rw [hEq,sub_self,abs_zero] at hxy
  exact hε.not_ge hxy

/-- Backward histories on one complete plaque are asymptotic
for every continuous test, even when no two histories are
equal. -/
theorem plaque_backward_test_sub_tendsto_zero {X : Type*} [MetricSpace X] [CompactSpace X]
    {Λ : ℝ} (hΛ : 1 < Λ) (Γ : HistoryCharts X)
    (hΓ : ∀ i (s t : PlaqueInterval), dist ((Γ i).1 s) ((Γ i).1 t)≤(Λ⁻¹)^i*dist s t)
    (f : (ℕ→X)→ℝ) (hf : Continuous f) (s t : PlaqueInterval) :
    Tendsto (fun n => f ((dropPresent^[n]) (chartEvaluation (Γ,s)))-
      f ((dropPresent^[n]) (chartEvaluation (Γ,t)))) atTop (𝓝 0) := by
  apply tape_test_sub_tendsto_zero f hf
  intro i
  have hΛ₀ := zero_lt_one.trans hΛ
  have hGeom := tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr hΛ₀.le) ((inv_lt_one₀ hΛ₀).mpr hΛ)
  have hShift : Tendsto (fun n : ℕ => i+n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ i+n; omega) tendsto_id
  have hB := (hGeom.comp hShift).mul_const (dist s t)
  simp only [Function.comp_def,zero_mul] at hB
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hB
  simpa only [dropPresent_iterate,chartEvaluation] using hΓ (i+n) s t

/-- For any continuous bounded observation, two points of the
same complete plaque have exactly the same backward upper
Birkhoff average. This is an everywhere statement on each
compatible chart. -/
theorem plaque_backward_upperAverage_eq {X : Type*} [MetricSpace X] [CompactSpace X]
    {Λ : ℝ} (hΛ : 1 < Λ) (Γ : HistoryCharts X)
    (hΓ : ∀ i (s t : PlaqueInterval), dist ((Γ i).1 s) ((Γ i).1 t)≤(Λ⁻¹)^i*dist s t)
    (f : (ℕ→X) →ᵇ ℝ) (s t : PlaqueInterval) :
    plaqueUpperAverage dropPresent f (chartEvaluation (Γ,s)) =
      plaqueUpperAverage dropPresent f (chartEvaluation (Γ,t)) := by
  let u (n : ℕ) := birkhoffAverage ℝ dropPresent f n (chartEvaluation (Γ,s))
  let v (n : ℕ) := birkhoffAverage ℝ dropPresent f n (chartEvaluation (Γ,t))
  have hb (x : ℕ→X) : |f x| ≤ ‖f‖ := by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x
  have hDiff : Tendsto (fun n => u n-v n) atTop (𝓝 0) := by
    have h := (plaque_backward_test_sub_tendsto_zero hΛ Γ hΓ f f.continuous s t).cesaro
    simpa only [u,v,birkhoffAverage,birkhoffSum,smul_eq_mul,←mul_sub,←Finset.sum_sub_distrib] using h
  exact limsup_eq_of_bounded_sub_tendsto_zero
    (abs_birkhoffAverage_le dropPresent hb _) (abs_birkhoffAverage_le dropPresent hb _) hDiff

#print axioms dropPresent_preserves
#print axioms tape_test_sub_tendsto_zero
#print axioms plaque_backward_upperAverage_eq

end
end BasinCrisis
