import NT.NetworkScience.DeletionOrdering.InternalMatching
import NT.NetworkScience.DeletionOrdering.FiniteCuts

open Finset
open scoped BigOperators Classical

namespace Newman
noncomputable section

namespace Pairing

open Match

variable {n : ℕ} {M : Counts} {i : Type3} {S : Finset (Stub n)}

def rowVertex (i : Type3) (n : ℕ) : Fin (vertices n i) ↪ Vertex n where
  toFun v := ⟨i,v⟩
  inj' := fun v w h => Fin.ext (congrArg (fun x : Vertex n => x.2.val) h)

/-- Restrict the retained graph to a single original degree class. -/
def retainedClassGraph (p : Full (stubColor (n := n)) M) (χ : Vertex n→Bool) (i : Type3) :
    SimpleGraph (Fin (vertices n i)) := (retainedGraph p χ).comap (rowVertex i n)

instance (p : Full (stubColor (n := n)) M) (χ : Vertex n→Bool) (i : Type3) :
    DecidableRel (retainedClassGraph p χ i).Adj := fun _ _ => Classical.propDecidable _

/-- The induced retained graph is exactly the graph read from the
one-type matching after the retained-vertex flags are applied. -/
theorem retained_class_adj_iff (p : GivenInternal (stubColor (n := n)) M i S)
    (χ : Vertex n→Bool) (u v : Fin (vertices n i)) :
    (retainedClassGraph p.1 χ i).Adj u v ↔
      u≠v ∧ χ (rowVertex i n u) ∧ χ (rowVertex i n v) ∧
        ∃ a : ↥S, owner a.1=rowVertex i n u ∧
          owner (p.localMatching.1 a).1=rowVertex i n v := by
  change (((rowVertex i n u)≠(rowVertex i n v) ∧
    (∃ a : Stub n, owner a=rowVertex i n u ∧ owner (p.1.1 a)=rowVertex i n v)) ∧
    χ (rowVertex i n u) ∧ χ (rowVertex i n v)) ↔ _
  constructor
  · rintro ⟨⟨hne,a,ha,hb⟩,hχ₁,hχ₂⟩
    have hi₁ : stubColor a=i := congrArg (fun v : Vertex n => v.1) ha
    have hi₂ : stubColor (p.1.1 a)=i := congrArg (fun v : Vertex n => v.1) hb
    have hS := (mem_internal p.1 i a).mpr ⟨hi₁,hi₂⟩
    have hm : a∈S := p.2 ▸ hS
    exact ⟨fun h => hne (congrArg (rowVertex i n) h),hχ₁,hχ₂,⟨a,hm⟩,ha,hb⟩
  · rintro ⟨hne,hχ₁,hχ₂,a,ha,hb⟩
    exact ⟨⟨fun h => hne ((rowVertex i n).injective h),a.1,ha,hb⟩,hχ₁,hχ₂⟩

def classHom (p : Full (stubColor (n := n)) M) (χ : Vertex n→Bool) (i : Type3) :
    retainedClassGraph p χ i →g retainedGraph p χ :=
  ⟨rowVertex i n, fun {_ _} h => h⟩

theorem class_component_le (p : Full (stubColor (n := n)) M) (χ : Vertex n→Bool)
    (i : Type3) (v : Fin (vertices n i)) :
    (FiniteGraph.component (retainedClassGraph p χ i) v).card ≤
      (FiniteGraph.component (retainedGraph p χ) (rowVertex i n v)).card := by
  have h : ((FiniteGraph.component (retainedClassGraph p χ i) v).map (rowVertex i n)) ⊆
      FiniteGraph.component (retainedGraph p χ) (rowVertex i n v) := by
    intro w hw
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hw
    have hreach : (retainedClassGraph p χ i).Reachable v u := (Finset.mem_filter.mp hu).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hreach.map (classHom p χ i)⟩
  exact (Finset.card_map _).symm.le.trans (Finset.card_le_card h)

/-- A component occupying fraction ε of its own degree class occupies
at least the fraction ε times that class's exact vertex mass in the
whole retained graph. -/
theorem class_linear_component_transfer (p : Full (stubColor (n := n)) M) (χ : Vertex n→Bool)
    (i : Type3) (ε : ℝ) (hn : n≠0)
    (hG : FiniteGraph.hasLinearComponent (retainedClassGraph p χ i) ε) :
    FiniteGraph.hasLinearComponent (retainedGraph p χ) (ε*vertex i) := by
  obtain ⟨v,hv⟩ := hG
  refine ⟨rowVertex i n v,?_⟩
  have hmul : ε*vertex i*(Fintype.card (Vertex n):ℝ) =
      ε*(Fintype.card (Fin (vertices n i)):ℝ) := by
    have hp := pool_vertex_ratio hn i
    have hnon : (((178000*n:ℕ):ℝ))≠0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by decide) hn)
    rw [vertex_card,Fintype.card_fin,← hp,mul_assoc,div_mul_cancel₀ _ hnon]
  rw [hmul]
  exact hv.trans (Nat.cast_le.mpr (class_component_le p χ i v))

#print axioms retained_class_adj_iff
#print axioms class_linear_component_transfer

end Pairing
end
end Newman
