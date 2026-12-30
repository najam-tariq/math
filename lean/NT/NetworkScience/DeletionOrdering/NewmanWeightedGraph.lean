import NT.NetworkScience.DeletionOrdering.WeightedNegativeCuts

open Finset Filter
open scoped Topology BigOperators Classical

namespace Newman
noncomputable section
namespace Pairing
open Match

def bareSiteGraph {n : ℕ} (p : Bare (Stub n)) (χ : Vertex n→Bool) : SimpleGraph (Vertex n) :=
  retainedGraph (conditionedTableEquiv stubColor (incidenceTable stubColor p) ⟨p,rfl⟩) χ

def weightedSiteTest (plus : Bool) (n : ℕ) (s : Type3→Chance) (f : SimpleGraph (Vertex n)→ℝ) : ℝ :=
  (∑ p : Bare (Stub n), edgeWeight stubColor (endpointTable plus) p *
    Retention.average (fun v : Vertex n => (s v.1:ℝ)) ∅ (fun χ => f (bareSiteGraph p χ))) /
    ∑ p : Bare (Stub n), edgeWeight stubColor (endpointTable plus) p

def tableSiteTest (n : ℕ) (M : Counts) (s : Type3→Chance) (f : SimpleGraph (Vertex n)→ℝ) : ℝ :=
  FiniteAverage.mean (fun p : Full (stubColor (n := n)) M =>
    Retention.average (fun v : Vertex n => (s v.1:ℝ)) ∅ (fun χ => f (retainedGraph p χ)))

lemma bareSiteGraph_conditioned {n : ℕ} {M : Counts} (p : Full (stubColor (n := n)) M)
    (χ : Vertex n→Bool) :
    bareSiteGraph ((conditionedTableEquiv stubColor M).symm p).1 χ = retainedGraph p χ := by
  ext u v
  rfl

/-- The weighted mixture of the conditional site graphs is exactly
the graph sampled by first drawing a matching from Eq. (29), then
applying the independent site flags. -/
theorem weightedSiteTest_eq (plus : Bool) (n : ℕ) (s : Type3→Chance)
    (f : SimpleGraph (Vertex n)→ℝ) :
    weightedSiteTest plus n s f =
      weightedTableMean (stubColor (n := n)) (endpointTable plus) (fun M => tableSiteTest n M s f) := by
  have hE : jointLaw (endpointTable plus) := by
    cases plus
    · exact disassortative_law
    · exact assortative_law
  unfold weightedSiteTest
  rw [← weightedTableMean_eq _ _ hE.1 (fun i j => (hE.2.1 i j).le)]
  simp only [bareSiteGraph_conditioned,tableSiteTest]

def giantIndicator {n : ℕ} (ε : ℝ) (G : SimpleGraph (Vertex n)) : ℝ := by
  letI : DecidableRel G.Adj := fun _ _ => Classical.propDecidable _
  exact if FiniteGraph.hasLinearComponent G ε then 1 else 0

def noGiantIndicator {n : ℕ} (ε : ℝ) (G : SimpleGraph (Vertex n)) : ℝ := by
  letI : DecidableRel G.Adj := fun _ _ => Classical.propDecidable _
  exact if FiniteGraph.hasLinearComponent G ε then 0 else 1

/-- In the original Eq. (29) matching law at both negative cuts,
the probability of a giant tends to zero. -/
theorem weighted_subcritical_graph_law (plus : Bool) (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n : ℕ =>
      weightedSiteTest plus (n+1) (subcriticalRetention plus) (giantIndicator ε)) atTop (𝓝 0) := by
  simp_rw [weightedSiteTest_eq]
  exact weighted_subcritical_no_giant plus ε hε

#print axioms weightedSiteTest_eq
#print axioms weighted_subcritical_graph_law

end Pairing
end
end Newman
