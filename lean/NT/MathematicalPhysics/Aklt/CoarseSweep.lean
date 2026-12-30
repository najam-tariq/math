import NT.MathematicalPhysics.Aklt.CoarseDisagreementStep

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory

namespace AKLT.CoarseRegion

variable {d : ℕ}

noncomputable def hubLayer (U : Finset (Base d)) (H : Finset (HubSlots U)) :
    ℕ → Finset (HubSlots U)
  | 0 => univ
  | n+1 => by
    classical
    exact H.filter (fun v => hubNeighbors U v ⊆ hubLayer U H n)

theorem mem_hubLayer_succ (U : Finset (Base d)) (H : Finset (HubSlots U)) (n : ℕ)
    (v : HubSlots U) :
    v∈hubLayer U H (n+1) ↔ v∈H ∧ hubNeighbors U v ⊆ hubLayer U H n := by
  classical
  rw [hubLayer,mem_filter]

noncomputable def coupledHubSweep (U : Finset (Base d)) (r : ℕ) :
    List (HubSlots U) → Measure (HubDirections U × HubDirections U) →
      Measure (HubDirections U × HubDirections U)
  | [], Q => Q
  | v::L, Q => coupledHubSweep U r L (coupledHubUpdate U r v ∘ₘ Q)

theorem coupledHubSweep_probability (U : Finset (Base d)) (r : ℕ) (L : List (HubSlots U))
    (Q : Measure (HubDirections U × HubDirections U)) [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (coupledHubSweep U r L Q) := by
  induction L generalizing Q with
  | nil => exact ‹IsProbabilityMeasure Q›
  | cons v L ih =>
    exact ih (coupledHubUpdate U r v ∘ₘ Q)

theorem coupledHubSweep_fst (U : Finset (Base d)) (r : ℕ) (L : List (HubSlots U))
    (Q : Measure (HubDirections U × HubDirections U)) (μ : Measure (HubDirections U))
    (hQ : Q.map Prod.fst = μ) (hμ : ∀ v ∈ L, singleHubUpdate U r v ∘ₘ μ = μ) :
    (coupledHubSweep U r L Q).map Prod.fst = μ := by
  induction L generalizing Q with
  | nil => exact hQ
  | cons v L ih =>
    apply ih (coupledHubUpdate U r v ∘ₘ Q)
    · rw [coupledHubUpdate_law_fst,hQ,hμ v (List.mem_cons_self ..)]
    · exact fun a ha => hμ a (List.mem_cons_of_mem _ ha)

theorem coupledHubSweep_snd (U : Finset (Base d)) (r : ℕ) (L : List (HubSlots U))
    (Q : Measure (HubDirections U × HubDirections U)) (μ : Measure (HubDirections U))
    (hQ : Q.map Prod.snd = μ) (hμ : ∀ v ∈ L, singleHubUpdate U r v ∘ₘ μ = μ) :
    (coupledHubSweep U r L Q).map Prod.snd = μ := by
  induction L generalizing Q with
  | nil => exact hQ
  | cons v L ih =>
    apply ih (coupledHubUpdate U r v ∘ₘ Q)
    · rw [coupledHubUpdate_law_snd,hQ,hμ v (List.mem_cons_self ..)]
    · exact fun a ha => hμ a (List.mem_cons_of_mem _ ha)

theorem matrixEntry_off_neighbors (U : Finset (Base d)) (r : ℕ) (v a : HubSlots U)
    (ha : a∉hubNeighbors U v) : matrixEntry U r v a = 0 := by
  classical
  simp [matrixEntry,influenceEntry,ha]

private noncomputable def rate : ℝ≥0∞ := 1/2

/-- One update reaches the next layer's bound as long as the old
bound is available on the preceding layer. -/
theorem hubUpdate_reaches_layer (U : Finset (Base d)) (H : Finset (HubSlots U)) (n : ℕ)
    (Q : Measure (HubDirections U × HubDirections U)) (v : HubSlots U)
    (hv : v∈hubLayer U H (n+1))
    (hQ : ∀ a∈hubLayer U H n, disagreementProfile U Q a ≤ rate^n) :
    disagreementProfile U (coupledHubUpdate U (8*(d+1)) v ∘ₘ Q) v ≤ rate^(n+1) := by
  classical
  let C := matrixEntry U (8*(d+1)) v
  have hb := (mem_hubLayer_succ U H n v).mp hv
  apply (coupledHubUpdate_law_here U _ v Q).trans
  change ∑ a : HubSlots U, C a * disagreementProfile U Q a ≤ _
  calc
    _ ≤ ∑ a : HubSlots U, C a * rate^n := by
      apply sum_le_sum
      intro a _
      by_cases ha : a∈hubNeighbors U v
      · exact mul_le_mul_right (hQ a (hb.2 ha)) (C a)
      · simp [C,matrixEntry_off_neighbors U _ v a ha]
    _ = (∑ a : HubSlots U, C a) * rate^n := (sum_mul ..).symm
    _ ≤ rate^(n+1) := by
      rw [pow_succ',rate]
      exact mul_le_mul_left (matrixEntry_row U v) _

def layerProfileBound (U : Finset (Base d)) (H : Finset (HubSlots U)) (n : ℕ)
    (Q : Measure (HubDirections U × HubDirections U)) : Prop :=
  ∀ k≤n, ∀ v∈hubLayer U H k, disagreementProfile U Q v ≤ rate^k

theorem layerProfileBound_zero (U : Finset (Base d)) (H : Finset (HubSlots U))
    (Q : Measure (HubDirections U × HubDirections U)) [IsProbabilityMeasure Q] :
    layerProfileBound U H 0 Q := by
  intro k hk v _
  obtain rfl := Nat.eq_zero_of_le_zero hk
  simpa [disagreementProfile] using (measure_mono (μ:=Q) (subset_univ (disagreement U v)))

theorem hubUpdate_preserves_layer_bounds (U : Finset (Base d)) (H : Finset (HubSlots U)) (n : ℕ)
    (Q : Measure (HubDirections U × HubDirections U)) [IsProbabilityMeasure Q]
    (v : HubSlots U) (hQ : layerProfileBound U H n Q) :
    layerProfileBound U H n (coupledHubUpdate U (8*(d+1)) v ∘ₘ Q) := by
  intro k hk a ha
  by_cases he : a=v
  · subst a
    cases k with
    | zero => exact layerProfileBound_zero U H _ 0 le_rfl _ ha
    | succ k =>
      exact hubUpdate_reaches_layer U H k Q v ha (hQ k (by omega))
  · rw [coupledHubUpdate_law_away U _ v a Q he]
    exact hQ k hk a ha

/-- After visiting a site in the next protected layer, that site has
the improved bound. Previous bounds remain valid throughout the sweep. -/
theorem coupledHubSweep_improves (U : Finset (Base d)) (H : Finset (HubSlots U)) (n : ℕ)
    (Q : Measure (HubDirections U × HubDirections U)) [IsProbabilityMeasure Q] (L : List (HubSlots U))
    (hQ : layerProfileBound U H n Q) :
    layerProfileBound U H n (coupledHubSweep U (8*(d+1)) L Q) ∧
      (∀ v∈hubLayer U H (n+1), v∈L ∨ disagreementProfile U Q v ≤ rate^(n+1) →
        disagreementProfile U (coupledHubSweep U (8*(d+1)) L Q) v ≤ rate^(n+1)) := by
  induction L generalizing Q with
  | nil =>
    exact ⟨hQ,fun v hv h => h.resolve_left (by simp)⟩
  | cons a L ih =>
    let Q' := coupledHubUpdate U (8*(d+1)) a ∘ₘ Q
    letI : IsProbabilityMeasure Q' := inferInstanceAs
      (IsProbabilityMeasure (coupledHubUpdate U (8*(d+1)) a ∘ₘ Q))
    obtain ⟨hb,hi⟩ := ih Q' (hubUpdate_preserves_layer_bounds U H n Q a hQ)
    refine ⟨hb,fun v hv hv' => hi v hv ?_⟩
    by_cases he : v=a
    · subst v
      exact Or.inr (hubUpdate_reaches_layer U H n Q a hv (hQ n le_rfl))
    · rcases hv' with hmem|hbound
      · exact Or.inl ((List.mem_cons.mp hmem).resolve_left he)
      · exact Or.inr ((coupledHubUpdate_law_away U _ a v Q he).le.trans hbound)

/-- Every site in the next layer is visited by a sweep of the protected set. -/
theorem hubSweep_advances (U : Finset (Base d)) (H : Finset (HubSlots U)) (n : ℕ)
    (Q : Measure (HubDirections U × HubDirections U)) [IsProbabilityMeasure Q]
    (hQ : layerProfileBound U H n Q) :
    layerProfileBound U H (n+1) (coupledHubSweep U (8*(d+1)) H.toList Q) := by
  obtain ⟨hb,hi⟩ := coupledHubSweep_improves U H n Q H.toList hQ
  intro k hk v hv
  by_cases h : k≤n
  · exact hb k h v hv
  · have he : k=n+1 := by omega
    subst k
    exact hi v hv (Or.inl (mem_toList.mpr ((mem_hubLayer_succ U H n v).mp hv).1))

#print axioms coupledHubSweep_fst
#print axioms coupledHubSweep_snd
#print axioms hubSweep_advances

/-- An explicit finite coupling obtained by repeating the same ordered sweep. -/
noncomputable def coupledSweeps (U : Finset (Base d)) (H : Finset (HubSlots U)) :
    ℕ → Measure (HubDirections U × HubDirections U) → Measure (HubDirections U × HubDirections U)
  | 0, Q => Q
  | n+1, Q => coupledHubSweep U (8*(d+1)) H.toList (coupledSweeps U H n Q)

theorem coupledSweeps_probability (U : Finset (Base d)) (H : Finset (HubSlots U))
    (n : ℕ) (Q : Measure (HubDirections U × HubDirections U)) [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (coupledSweeps U H n Q) := by
  induction n with
  | zero => exact ‹IsProbabilityMeasure Q›
  | succ n ih =>
    letI := ih
    exact coupledHubSweep_probability U _ H.toList (coupledSweeps U H n Q)

theorem coupledSweeps_bounds (U : Finset (Base d)) (H : Finset (HubSlots U))
    (n : ℕ) (Q : Measure (HubDirections U × HubDirections U)) [IsProbabilityMeasure Q] :
    layerProfileBound U H n (coupledSweeps U H n Q) := by
  induction n with
  | zero => exact layerProfileBound_zero U H Q
  | succ n ih =>
    letI := coupledSweeps_probability U H n Q
    exact hubSweep_advances U H n _ ih

/-- Any two probability laws invariant under the allowed updates have
a finite coupling with exponentially small disagreement in the protected layers. -/
theorem finite_hub_coupling_decay (U : Finset (Base d)) (H : Finset (HubSlots U)) (n : ℕ)
    (μ ν : Measure (HubDirections U)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ v∈H, singleHubUpdate U (8*(d+1)) v ∘ₘ μ = μ)
    (hν : ∀ v∈H, singleHubUpdate U (8*(d+1)) v ∘ₘ ν = ν) :
    ∃ Q : Measure (HubDirections U × HubDirections U), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = μ ∧ Q.map Prod.snd = ν ∧
      ∀ v∈hubLayer U H n, disagreementProfile U Q v ≤ (1/2 : ℝ≥0∞)^n := by
  let P := μ.prod ν
  have hP₁ : P.map Prod.fst = μ := by
    rw [show P=μ.prod ν from rfl,Measure.map_fst_prod,measure_univ,one_smul]
  have hP₂ : P.map Prod.snd = ν := by
    rw [show P=μ.prod ν from rfl,Measure.map_snd_prod,measure_univ,one_smul]
  have hpair (k : ℕ) : (coupledSweeps U H k P).map Prod.fst = μ ∧
      (coupledSweeps U H k P).map Prod.snd = ν := by
    induction k with
    | zero => exact ⟨hP₁,hP₂⟩
    | succ k ih =>
      exact ⟨coupledHubSweep_fst U _ H.toList _ μ ih.1 (fun v hv => hμ v (mem_toList.mp hv)),
        coupledHubSweep_snd U _ H.toList _ ν ih.2 (fun v hv => hν v (mem_toList.mp hv))⟩
  letI : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (μ.prod ν))
  exact ⟨coupledSweeps U H n P,coupledSweeps_probability U H n P,(hpair n).1,(hpair n).2,
    coupledSweeps_bounds U H n P n le_rfl⟩

theorem hubEvent_diff_le_disagreement (U : Finset (Base d)) (v : HubSlots U)
    (Q : Measure (HubDirections U × HubDirections U))
    (A : Set Sphere) (hA : MeasurableSet A) :
    (Q.map Prod.fst) ((fun h => h v) ⁻¹' A) ≤
      (Q.map Prod.snd) ((fun h => h v) ⁻¹' A) + disagreementProfile U Q v := by
  have hV := measurable_pi_apply (X:=fun _ : HubSlots U => Sphere) v
  rw [Measure.map_apply measurable_fst (hV hA),Measure.map_apply measurable_snd (hV hA)]
  apply (measure_mono (t:=(Prod.snd ⁻¹' ((fun h => h v) ⁻¹' A)) ∪ disagreement U v) ?_).trans
    (measure_union_le _ _)
  intro q hq
  by_cases he : q.1 v=q.2 v
  · left
    change q.2 v ∈ A
    change q.1 v ∈ A at hq
    rwa [←he]
  · exact Or.inr he

theorem finite_hub_event_comparison (U : Finset (Base d)) (H : Finset (HubSlots U)) (n : ℕ)
    (μ ν : Measure (HubDirections U)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ v∈H, singleHubUpdate U (8*(d+1)) v ∘ₘ μ = μ)
    (hν : ∀ v∈H, singleHubUpdate U (8*(d+1)) v ∘ₘ ν = ν)
    (v : HubSlots U) (hv : v∈hubLayer U H n) (A : Set Sphere) (hA : MeasurableSet A) :
    μ ((fun h => h v) ⁻¹' A) ≤ ν ((fun h => h v) ⁻¹' A) + (1/2 : ℝ≥0∞)^n := by
  obtain ⟨Q,_,h₁,h₂,hb⟩ := finite_hub_coupling_decay U H n μ ν hμ hν
  have h := hubEvent_diff_le_disagreement U v Q A hA
  rw [h₁,h₂] at h
  exact h.trans (add_le_add_right (hb v hv) _)

#print axioms finite_hub_coupling_decay
#print axioms finite_hub_event_comparison

end AKLT.CoarseRegion
