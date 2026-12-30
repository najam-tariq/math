import NT.DynamicalSystems.AutonomousAttractor.ResponseProductForwardLimit

namespace AutonomousStrange.BaseProjective

open Filter Function Set
open scoped Topology
noncomputable section

open ResponseTriangular

variable (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
  {Q : ℕ→ℕ} (hQ : StrictMono Q) (c : ℝ) {B : ℝ} (hB : 0≤B)
  (hPulse : ∀ s, sectionPulse s≤B)
  (hR : ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹)

local notation "C" => productRoof p β i hQ c hB hR
local notation "T" => productTime p β i hQ c hB hPulse hR
local notation "K" => productAttractor p β i hQ c hB hPulse hR

theorem continuous_productTime_map (t : ℝ) : Continuous (T t) := by
  let E := responseProductHomeomorph p β i hQ c hB hPulse hR
  have hC := responseRoof_topologicalData p β i hQ c (fun x => roof_mem_of_close hB (hR x))
  have h : Continuous ((C).topologicalTime t) :=
    ((C).continuous_topologicalTime hC).comp (continuous_const.prodMk continuous_id)
  exact E.continuous.comp (h.comp E.symm.continuous)

theorem productTime_add (t u : ℝ) (x : ProductPhaseSpace) :
    T (t+u) x = T t (T u x) := by
  letI := productFlowAction p β i hQ c hB hPulse hR
  exact add_vadd t u x

theorem productTime_zero (x : ProductPhaseSpace) : T 0 x=x := by
  letI := productFlowAction p β i hQ c hB hPulse hR
  exact zero_vadd ℝ x

/-- The attractor is invariant under every real time map, including
negative times. -/
theorem productAttractor_invariant (hMin : ForwardMinimal
    (ClockMinimalSet.turn (baseReturn p) (β:UnitAddCircle))) (t : ℝ) :
    T t '' K=K := by
  have hMap (a : ℝ) (y : ProductPhaseSpace) (hy : y∈K) : T a y∈K := by
    have h0 := productAttractor_full_forward_limit p β i hQ c hB hPulse hR hMin y
    have h : MapClusterPt y atTop (fun s : ℝ => T s y) := by
      change y∈{x | MapClusterPt x atTop (fun s : ℝ => T s y)}
      rwa [h0]
    have h' := h.continuousAt_comp (continuous_productTime_map p β i hQ c hB hPulse hR a).continuousAt
    have hEq : T a ∘ (fun s : ℝ => T s y) = (fun s : ℝ => T s (T a y)) := by
      funext s
      change T a (T s y)=T s (T a y)
      rw [← productTime_add,← productTime_add,add_comm a s]
    rw [hEq] at h'
    have hy' : T a y∈{x | MapClusterPt x atTop (fun s : ℝ => T s (T a y))} := h'
    rw [productAttractor_full_forward_limit p β i hQ c hB hPulse hR hMin (T a y)] at hy'
    exact hy'
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨y,hy,rfl⟩
    exact hMap t y hy
  · intro y hy
    refine ⟨T (-t) y,hMap (-t) y hy,?_⟩
    rw [← productTime_add,add_neg_cancel,productTime_zero]

/-- On the attractor each forward orbit is dense in the whole set. -/
theorem productAttractor_forwardOrbit_closure (hMin : ForwardMinimal
    (ClockMinimalSet.turn (baseReturn p) (β:UnitAddCircle)))
    (x : ProductPhaseSpace) (hx : x∈K) :
    closure ((fun t : ℝ => T t x) '' Ici 0) = K := by
  have hClosed := (isCompact_productAttractor p β i hQ c hB hPulse hR).isClosed
  refine subset_antisymm (closure_minimal ?_ hClosed) ?_
  · rintro _ ⟨t,_,rfl⟩
    rw [← productAttractor_invariant p β i hQ c hB hPulse hR hMin t]
    exact ⟨x,hx,rfl⟩
  · intro y hy
    have hEq := productAttractor_full_forward_limit p β i hQ c hB hPulse hR hMin x
    have h : MapClusterPt y atTop (fun t : ℝ => T t x) := by
      change y∈{a | MapClusterPt a atTop (fun t : ℝ => T t x)}
      rwa [hEq]
    exact mapClusterPt_atTop_iff_forall_mem_closure.mp h 0

#print axioms productAttractor_invariant
#print axioms productAttractor_forwardOrbit_closure

end
end AutonomousStrange.BaseProjective
