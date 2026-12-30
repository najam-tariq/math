import NT.MathematicalPhysics.Aklt.FiniteHamiltonian

open Finset SimpleGraph
open scoped BigOperators Matrix

namespace AKLT.FiniteTensor

open ManySite

variable {V : Type*} [LinearOrder V]

/-- Increasing pairs index physical unoriented bonds exactly once. -/
def bondPairEquiv : Bond V ≃ {p : V × V // p.1<p.2} where
  toFun e := ⟨(e.lo,e.hi),e.ordered⟩
  invFun p := ⟨p.val.1,p.val.2,p.property⟩
  left_inv e := by cases e; rfl
  right_inv p := by cases p; rfl

noncomputable instance [Fintype V] : Fintype (Bond V) :=
  Fintype.ofEquiv _ bondPairEquiv.symm

def orient (u v : V) (h : u ≠ v) : Bond V :=
  if huv : u<v then ⟨u,v,huv⟩ else ⟨v,u,lt_of_le_of_ne (le_of_not_gt huv) h.symm⟩

def other (e : Bond V) (v : V) : V := if e.lo=v then e.hi else e.lo

/-- The finite AKLT edge family of the actual simple graph. -/
noncomputable def graphBonds [Fintype V] (G : SimpleGraph V) : Finset (Bond V) := by
  classical
  exact univ.filter (fun e => G.Adj e.lo e.hi)

theorem mem_graphBonds [Fintype V] (G : SimpleGraph V) (e : Bond V) :
    e ∈ graphBonds G ↔ G.Adj e.lo e.hi := by
  classical
  simp [graphBonds]

theorem orient_mem_graphBonds [Fintype V] (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    orient u v h.ne ∈ graphBonds G := by
  apply (mem_graphBonds G _).mpr
  unfold orient
  split
  · exact h
  · exact h.symm

theorem orient_incident (u v : V) (h : u≠v) :
    u=(orient u v h).lo ∨ u=(orient u v h).hi := by
  unfold orient
  split <;> simp

theorem other_orient (u v : V) (h : u≠v) : other (orient u v h) u=v := by
  unfold orient
  split
  · simp [other]
  · simp [other,h.symm]

theorem orient_other (e : Bond V) (u : V) (h : u=e.lo ∨ u=e.hi) :
    ∃ hu : u≠other e u, orient u (other e u) hu=e := by
  rcases h with rfl|rfl
  · have ho : other e e.lo=e.hi := by simp [other]
    refine ⟨ho ▸ e.ne,?_⟩
    simp only [ho,orient,dif_pos e.ordered]
  · have ho : other e e.hi=e.lo := by simp [other,e.ne]
    refine ⟨ho ▸ e.ne.symm,?_⟩
    simp only [ho,orient,dif_neg (not_lt_of_ge e.ordered.le)]

noncomputable def incidentEquiv [Fintype V] (G : SimpleGraph V) (v : V) :
    ↥((graphBonds G).filter (fun e => v=e.lo ∨ v=e.hi)) ≃ G.neighborSet v where
  toFun e := ⟨other e.val v,by
    obtain ⟨e,he⟩ := e
    have hEdge := (mem_graphBonds G e).mp (mem_filter.mp he).1
    change G.Adj v (other e v)
    rcases (mem_filter.mp he).2 with hv|hv
    · subst v
      simpa [other] using hEdge
    · subst v
      simpa [other,e.ne] using hEdge.symm⟩
  invFun u := ⟨orient v u.val (show G.Adj v u.val from u.property).ne,
    mem_filter.mpr ⟨orient_mem_graphBonds G u.property,orient_incident _ _ _⟩⟩
  left_inv e := by
    apply Subtype.ext
    exact (orient_other e.val v (mem_filter.mp e.property).2).choose_spec
  right_inv u := by
    apply Subtype.ext
    change other (orient v u.val (show G.Adj v u.val from u.property).ne) v = u.val
    exact other_orient _ _ _

theorem graphBonds_degree [Fintype V] (G : SimpleGraph V) (v : V) :
    internalDegree (graphBonds G) v = Nat.card (G.neighborSet v) := by
  classical
  rw [← Nat.card_congr (incidentEquiv G v),Nat.card_eq_fintype_card,Fintype.card_coe]
  rfl

section Region

variable {X : Type*} (G : SimpleGraph X) (S : Finset X)

/-- A finite region can be ordered using its finite indexing;
the choice affects only the sign convention of oriented singlets. -/
noncomputable instance finiteRegionOrder : LinearOrder (↥S) :=
  LinearOrder.lift' (Fintype.equivFin (↥S)) (Fintype.equivFin (↥S)).injective

noncomputable def regionBonds : Finset (Bond (↥S)) :=
  graphBonds (G.induce (S : Set X))

def regionNeighborEmbedding (v : ↥S) :
    (G.induce (S : Set X)).neighborSet v ↪ G.neighborSet v.val where
  toFun u := ⟨u.val.val,u.property⟩
  inj' := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun u : G.neighborSet v.val => u.val) h

theorem regionDegree_le (v : ↥S) [Finite (G.neighborSet v.val)] :
    internalDegree (regionBonds G S) v ≤ Nat.card (G.neighborSet v.val) := by
  rw [regionBonds,graphBonds_degree]
  exact Nat.card_le_card_of_injective _ (regionNeighborEmbedding G S v).injective

/-- If the region contains the entire neighbor set of a site, its
finite degree remains exactly its infinite-graph degree. -/
theorem regionDegree_of_closed (v : ↥S) (h : G.neighborSet v.val ⊆ (S : Set X)) :
    internalDegree (regionBonds G S) v = Nat.card (G.neighborSet v.val) := by
  rw [regionBonds,graphBonds_degree]
  apply Nat.card_congr
  refine Equiv.ofBijective (regionNeighborEmbedding G S v) ⟨(regionNeighborEmbedding G S v).injective,?_⟩
  intro u
  exact ⟨⟨⟨u.val,h u.property⟩,u.property⟩,rfl⟩

end Region

#print axioms graphBonds_degree
#print axioms regionDegree_le
#print axioms regionDegree_of_closed

end AKLT.FiniteTensor
