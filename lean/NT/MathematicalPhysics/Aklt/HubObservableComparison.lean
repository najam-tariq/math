import NT.MathematicalPhysics.Aklt.CoarseSweep

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory

namespace AKLT.CoarseRegion

variable {d : ℕ}

/-- The observable only reads the specified hub spins. -/
def HubSupport {U : Finset (Base d)} (A : Finset (HubSlots U))
    (f : HubDirections U → ℝ) : Prop :=
  ∀ h h', (∀ a∈A, h a=h' a) → f h=f h'

structure UnitObservable (X : Type*) [MeasurableSpace X] where
  f : X → ℝ
  measurable_f : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  le_one : ∀ x, f x ≤ 1

theorem UnitObservable.integrable {X : Type*} [MeasurableSpace X] (f : UnitObservable X)
    (μ : Measure X) [IsFiniteMeasure μ] : Integrable f.f μ :=
  Integrable.of_bound f.measurable_f.aestronglyMeasurable 1
    (ae_of_all _ (fun x => by rw [Real.norm_of_nonneg (f.nonneg x)]; exact f.le_one x))

def UnitObservable.pull {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (f : UnitObservable Y) {g : X → Y} (hg : Measurable g) : UnitObservable X :=
  ⟨fun x => f.f (g x),f.measurable_f.comp hg,fun x => f.nonneg (g x),fun x => f.le_one (g x)⟩

def UnitObservable.mul {X : Type*} [MeasurableSpace X]
    (f g : UnitObservable X) : UnitObservable X :=
  ⟨fun x => f.f x * g.f x,f.measurable_f.mul g.measurable_f,
    fun x => mul_nonneg (f.nonneg x) (g.nonneg x),
    fun x => mul_le_one₀ (f.le_one x) (g.nonneg x) (g.le_one x)⟩

private noncomputable def miss (U : Finset (Base d)) (a : HubSlots U) :
    HubDirections U × HubDirections U → ℝ :=
  (disagreement U a).indicator 1

private theorem miss_measurable (U : Finset (Base d)) (a : HubSlots U) :
    Measurable (miss U a) := measurable_const.indicator (measurableSet_disagreement U a)

private theorem miss_nonneg (U : Finset (Base d)) (a : HubSlots U)
    (q : HubDirections U × HubDirections U) : 0 ≤ miss U a q := by
  by_cases h : q∈disagreement U a <;> simp [miss,h]

private theorem miss_integrable (U : Finset (Base d)) (a : HubSlots U)
    (Q : Measure (HubDirections U × HubDirections U)) [IsFiniteMeasure Q] :
    Integrable (miss U a) Q := (integrable_const 1).indicator (measurableSet_disagreement U a)

theorem hubObservable_coupling_bound (U : Finset (Base d)) (A : Finset (HubSlots U))
    (Q : Measure (HubDirections U × HubDirections U)) [IsProbabilityMeasure Q]
    (f : UnitObservable (HubDirections U)) (hA : HubSupport A f.f) :
    |(∫ h, f.f h ∂Q.map Prod.fst) - ∫ h, f.f h ∂Q.map Prod.snd| ≤
      ∑ a∈A, (disagreementProfile U Q a).toReal := by
  classical
  have ff := (f.pull measurable_fst).integrable Q
  have fg := (f.pull measurable_snd).integrable Q
  rw [integral_map measurable_fst.aemeasurable f.measurable_f.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable f.measurable_f.aestronglyMeasurable]
  change |(∫ q, (f.pull measurable_fst).f q ∂Q) - ∫ q, (f.pull measurable_snd).f q ∂Q| ≤ _
  rw [← integral_sub ff fg]
  calc
    _ ≤ ∫ q, |f.f q.1 - f.f q.2| ∂Q := by
      simpa only [Real.norm_eq_abs,UnitObservable.pull,Pi.sub_apply] using
        (norm_integral_le_integral_norm (μ:=Q) ((f.pull measurable_fst).f - (f.pull measurable_snd).f))
    _ ≤ ∫ q, ∑ a∈A, miss U a q ∂Q := by
      have hi : Integrable (fun q => |f.f q.1 - f.f q.2|) Q := (ff.sub fg).abs
      apply integral_mono hi (integrable_finset_sum _ (fun a _ => miss_integrable U a Q))
      intro q
      change |f.f q.1 - f.f q.2| ≤ ∑ a∈A, miss U a q
      by_cases he : ∀ a∈A, q.1 a=q.2 a
      · rw [hA q.1 q.2 he,sub_self,abs_zero]
        exact sum_nonneg (fun a _ => miss_nonneg U a q)
      · push Not at he
        obtain ⟨a,ha,hne⟩ := he
        have hh : q∈disagreement U a := hne
        have hh' : miss U a q = 1 := by simp [miss,hh]
        refine (abs_le.mpr ⟨?_,?_⟩).trans (hh' ▸ single_le_sum (fun b _ => miss_nonneg U b q) ha)
        · linarith only [f.nonneg q.1,f.le_one q.2]
        · linarith only [f.le_one q.1,f.nonneg q.2]
    _ = _ := by
      rw [integral_finset_sum _ (fun a _ => miss_integrable U a Q)]
      apply sum_congr rfl
      intro a _
      exact integral_indicator_one (measurableSet_disagreement U a)

/-- The finite spatial comparison applies to every observable with
values in [0,1] supported on a finite subset of the protected layer. -/
theorem finite_hub_observable_comparison (U : Finset (Base d)) (H A : Finset (HubSlots U)) (n : ℕ)
    (hA : A⊆hubLayer U H n)
    (μ ν : Measure (HubDirections U)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ v∈H, singleHubUpdate U (8*(d+1)) v ∘ₘ μ = μ)
    (hν : ∀ v∈H, singleHubUpdate U (8*(d+1)) v ∘ₘ ν = ν)
    (f : UnitObservable (HubDirections U)) (hf : HubSupport A f.f) :
    |(∫ h, f.f h ∂μ) - ∫ h, f.f h ∂ν| ≤ (A.card : ℝ) * (1/2 : ℝ)^n := by
  obtain ⟨Q,hQ,h₁,h₂,hb⟩ := finite_hub_coupling_decay U H n μ ν hμ hν
  letI := hQ
  have hc := hubObservable_coupling_bound U A Q f hf
  rw [h₁,h₂] at hc
  refine hc.trans ?_
  calc
    _ ≤ ∑ _a∈A, (1/2 : ℝ)^n := by
      apply sum_le_sum
      intro a ha
      rw [← show ((1/2 : ℝ≥0∞)^n).toReal = (1/2 : ℝ)^n by simp]
      exact ENNReal.toReal_mono (ENNReal.pow_ne_top (by norm_num : (1/2 : ℝ≥0∞) ≠ ∞)) (hb a (hA ha))
    _ = _ := by simp [nsmul_eq_mul]

#print axioms hubObservable_coupling_bound
#print axioms finite_hub_observable_comparison

end AKLT.CoarseRegion
