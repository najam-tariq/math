import NT.MetricGeometry.SparseBranches.SparseScales
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace SparseBranching

/-- The unoriented simple graph carried by the dyadic labeled edges. -/
noncomputable def levelGraph (n : ℕ) : SimpleGraph (Vertex n) where
  Adj v w := ∃ e : Edges n,
    (leftEndpoint e=v ∧ rightEndpoint e=w) ∨ (leftEndpoint e=w ∧ rightEndpoint e=v)
  symm := by
    rintro v w ⟨e,he⟩
    exact ⟨e,he.symm⟩
  loopless := ⟨by
    rintro v ⟨e,he⟩
    rcases he with h | h <;> exact edge_ne_endpoints e (h.1.trans h.2.symm)⟩

noncomputable instance neighborFintype (n : ℕ) (v : Vertex n) :
    Fintype ((levelGraph n).neighborSet v) := Fintype.ofFinite _

theorem endpoint_step {n : ℕ} (e : Edges n) :
    (leftEndpoint e).val.1.val+1=(rightEndpoint e).val.1.val := rfl

/-- The simple graph has no hidden multiplicities: incident edges
correspond bijectively to adjacent vertices. -/
noncomputable def incidentEquivNeighbors (n : ℕ) (v : Vertex n) :
    Incident v ≃ (levelGraph n).neighborSet v := by
  classical
  let f (e : Incident v) : (levelGraph n).neighborSet v :=
    if h : leftEndpoint e.val=v then
      ⟨rightEndpoint e.val,⟨e.val,Or.inl ⟨h,rfl⟩⟩⟩
    else
      ⟨leftEndpoint e.val,⟨e.val,Or.inr ⟨rfl,e.property.resolve_left h⟩⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b hab
    have ho := congrArg Subtype.val hab
    apply Subtype.ext
    apply edge_endpoints_injective n
    by_cases ha : leftEndpoint a.val=v <;> by_cases hb : leftEndpoint b.val=v
    · simp only [f,dif_pos ha,dif_pos hb] at ho
      exact Prod.ext (ha.trans hb.symm) ho
    · simp only [f,dif_pos ha,dif_neg hb] at ho
      have hB := b.property.resolve_left hb
      have h1 := congrArg (fun x : Vertex n => x.val.1.val) ha
      have h2 := congrArg (fun x : Vertex n => x.val.1.val) hB
      have h3 := congrArg (fun x : Vertex n => x.val.1.val) ho
      have h4 := endpoint_step a.val
      have h5 := endpoint_step b.val
      dsimp only at h1 h2 h3
      omega
    · simp only [f,dif_neg ha,dif_pos hb] at ho
      have hA := a.property.resolve_left ha
      have h1 := congrArg (fun x : Vertex n => x.val.1.val) hA
      have h2 := congrArg (fun x : Vertex n => x.val.1.val) hb
      have h3 := congrArg (fun x : Vertex n => x.val.1.val) ho
      have h4 := endpoint_step a.val
      have h5 := endpoint_step b.val
      dsimp only at h1 h2 h3
      omega
    · simp only [f,dif_neg ha,dif_neg hb] at ho
      exact Prod.ext ho ((a.property.resolve_left ha).trans (b.property.resolve_left hb).symm)
  · rintro ⟨w,hw⟩
    obtain ⟨e,he | he⟩ := hw
    · refine ⟨⟨e,Or.inl he.1⟩,Subtype.ext ?_⟩
      simpa only [f,dif_pos he.1] using he.2
    · have h : ¬leftEndpoint e=v := fun he' => edge_ne_endpoints e (he'.trans he.2.symm)
      refine ⟨⟨e,Or.inr he.2⟩,Subtype.ext ?_⟩
      simpa only [f,dif_neg h] using he.1

theorem graph_degree_at_most_four (n : ℕ) (v : Vertex n) :
    (levelGraph n).degree v≤4 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree,
    ← Fintype.card_congr (incidentEquivNeighbors n v)]
  exact incident_edges_card_bound v

theorem graph_new_midpoint_degree_four (k : ℕ) (hk : 0<k)
    (t : Position (k^2)) (s : Sheet (k^2)) (h : t.val%2=1) :
    (levelGraph (k^2)).degree (makeVertex t s)=4 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree,
    ← Fintype.card_congr (incidentEquivNeighbors _ _)]
  exact odd_position_at_square_degree_four k hk t s h

#print axioms graph_degree_at_most_four
#print axioms graph_new_midpoint_degree_four
end SparseBranching
