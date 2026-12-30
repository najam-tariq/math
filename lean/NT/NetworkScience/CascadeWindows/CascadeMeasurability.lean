import NT.NetworkScience.CascadeWindows.SubcriticalCascade

open Set Finset SimpleGraph MeasureTheory
open scoped ENNReal Topology Function

namespace Watts

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def thresholdStep (G : SimpleGraph V) (φ : V → ℝ) (A : Finset V) : Finset V := by
  classical
  exact fractionalStep G φ A

theorem step_mem_measurable (G : SimpleGraph V) (A : Finset V) (v : V) :
    MeasurableSet {φ : V → ℝ | v∈thresholdStep G φ A} := by
  classical
  let t : ℝ := (activeCount G A v : ℝ)/(G.degree v : ℝ)
  let X : Set (V → ℝ) := {φ | φ v ≤ t}
  have hX : MeasurableSet X := measurableSet_le (measurable_pi_apply v) measurable_const
  by_cases ha : v∈A
  · have he : {φ : V → ℝ | v∈thresholdStep G φ A}=univ := by
      ext φ
      simp [thresholdStep,fractionalStep,ha]
    rw [he]
    exact MeasurableSet.univ
  · by_cases hd : 0 < G.degree v
    · have he : {φ : V → ℝ | v∈thresholdStep G φ A}=X := by
        ext φ
        simp [thresholdStep,fractionalStep,ha,hd,X,t]
      rwa [he]
    · have he : {φ : V → ℝ | v∈thresholdStep G φ A}=∅ := by
        ext φ
        simp [thresholdStep,fractionalStep,ha,hd]
      rw [he]
      exact MeasurableSet.empty

theorem step_fiber_measurable (G : SimpleGraph V) (A B : Finset V) :
    MeasurableSet {φ : V → ℝ | thresholdStep G φ A=B} := by
  classical
  have he : {φ : V → ℝ | thresholdStep G φ A=B} =
      ⋂ v : V, {φ | v∈thresholdStep G φ A ↔ v∈B} := by
    ext φ
    simp only [mem_setOf_eq,mem_iInter]
    exact Finset.ext_iff
  rw [he]
  apply MeasurableSet.iInter
  intro v
  by_cases hv : v∈B
  · simpa only [hv,iff_true] using step_mem_measurable G A v
  · simpa only [hv,iff_false] using (step_mem_measurable G A v).compl

theorem finiteSteps_fiber_measurable (G : SimpleGraph V) (v : V) (t : ℕ) (A : Finset V) :
    MeasurableSet {φ : V → ℝ | finiteSteps G φ v t=A} := by
  classical
  induction t generalizing A with
  | zero =>
    by_cases h : ({v}:Finset V)=A
    · have he : {φ : V → ℝ | finiteSteps G φ v 0=A}=univ := by ext; simp [finiteSteps,activeAfter,h]
      rw [he]
      exact MeasurableSet.univ
    · have he : {φ : V → ℝ | finiteSteps G φ v 0=A}=∅ := by ext; simp [finiteSteps,activeAfter,h]
      rw [he]
      exact MeasurableSet.empty
  | succ t ih =>
    have he : {φ : V → ℝ | finiteSteps G φ v (t+1)=A} =
        ⋃ B : Finset V, {φ | finiteSteps G φ v t=B} ∩ {φ | thresholdStep G φ B=A} := by
      ext φ
      simp only [mem_setOf_eq,mem_iUnion,mem_inter_iff]
      have he' : finiteSteps G φ v (t+1) = thresholdStep G φ (finiteSteps G φ v t) :=
        Function.iterate_succ_apply' _ _ _
      rw [he']
      exact ⟨fun h => ⟨finiteSteps G φ v t,rfl,h⟩,
        by rintro ⟨B,rfl,h⟩; exact h⟩
    rw [he]
    exact MeasurableSet.iUnion fun B => (ih B).inter (step_fiber_measurable G B A)

theorem cascade_card_slice_measurable (G : SimpleGraph V) (seed : V) (a : ℝ) :
    MeasurableSet {φ : V → ℝ | a ≤ ((finalActive G φ seed).card : ℝ)} := by
  classical
  let S : Set (Finset V) := {A | a ≤ (A.card:ℝ)}
  have he : {φ : V → ℝ | a ≤ ((finalActive G φ seed).card : ℝ)} =
      ⋃ A : S, {φ | finiteSteps G φ seed (Fintype.card V)=A.val} := by
    ext φ
    simp only [mem_setOf_eq,mem_iUnion]
    constructor
    · intro h
      exact ⟨⟨finalActive G φ seed,h⟩,rfl⟩
    · rintro ⟨⟨A,hA⟩,he⟩
      change a≤((finiteSteps G φ seed (Fintype.card V)).card:ℝ)
      rw [he]
      exact hA
  rw [he]
  exact MeasurableSet.iUnion fun A => finiteSteps_fiber_measurable G seed _ A.val

omit [DecidableEq V] in
theorem graph_singleton_measurable (G : SimpleGraph V) : MeasurableSet ({G} : Set (SimpleGraph V)) := by
  have he : ({G} : Set (SimpleGraph V)) = (fun H => H.edgeSet) ⁻¹' {G.edgeSet} := by
    ext H
    simp
  rw [he]
  exact measurable_edgeSet (measurableSet_singleton _)

theorem largeCascadeEvent_measurable (seed : V) (a : ℝ) :
    MeasurableSet (largeCascadeEvent seed a) := by
  classical
  have he : largeCascadeEvent seed a =
      ⋃ G : SimpleGraph V, ({G} : Set (SimpleGraph V)) ×ˢ
        {φ : V → ℝ | a≤((finalActive G φ seed).card:ℝ)} := by
    ext ω
    simp [largeCascadeEvent]
  rw [he]
  exact MeasurableSet.iUnion fun G =>
    (graph_singleton_measurable G).prod (cascade_card_slice_measurable G seed a)

/-- The final-size event under the uniform-seed experiment is
measurable, including the dependence of thresholds on graph degrees. -/
theorem macroscopic_event_measurable (ε : ℝ) (n : ℕ) :
    MeasurableSet {ω : (SimpleGraph (Fin (n+1)) × (Fin (n+1) → ℝ)) × Fin (n+1) |
      ε*((n:ℝ)+1) ≤ ((finalActive ω.1.1 ω.1.2 ω.2).card:ℝ)} := by
  classical
  let E (s : Fin (n+1)) := largeCascadeEvent s (ε*((n:ℝ)+1))
  have he :
      {ω : (SimpleGraph (Fin (n+1)) × (Fin (n+1) → ℝ)) × Fin (n+1) |
        ε*((n:ℝ)+1) ≤ ((finalActive ω.1.1 ω.1.2 ω.2).card:ℝ)} =
      ⋃ s : Fin (n+1), E s ×ˢ ({s} : Set (Fin (n+1))) := by
    ext ω
    simp only [E,largeCascadeEvent,mem_setOf_eq,mem_iUnion,mem_prod,mem_singleton_iff]
    exact ⟨fun h => ⟨ω.2,h,rfl⟩,by rintro ⟨s,hs,rfl⟩; exact hs⟩
  rw [he]
  exact MeasurableSet.iUnion fun s =>
    (largeCascadeEvent_measurable s _).prod (measurableSet_singleton _)

#print axioms macroscopic_event_measurable

#print axioms largeCascadeEvent_measurable

end Watts
