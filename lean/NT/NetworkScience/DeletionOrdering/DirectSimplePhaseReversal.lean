import NT.NetworkScience.DeletionOrdering.WeightedSimplicityBound
import NT.NetworkScience.DeletionOrdering.SimpleGraphWeightLaw

open Finset Filter
open scoped Topology Classical BigOperators
namespace Newman
noncomputable section
namespace Pairing

open Match OneType SubsetSample

def endpointSymm (plus : Bool) : ∀ i j,endpointTable plus i j=endpointTable plus j i := by
  cases plus
  · exact disassortative_law.1
  · exact assortative_law.1

def siteReadout {n : ℕ} (G : SimpleGraph (Vertex n)) (χ : Vertex n→Bool) :
    SimpleGraph (Vertex n) where
  Adj v w := G.Adj v w ∧ χ v ∧ χ w
  symm := fun _ _ h => ⟨G.symm h.1,h.2.2,h.2.1⟩
  loopless.irrefl := fun _ h => G.loopless.irrefl _ h.1

lemma bareSiteGraph_eq_siteReadout {n : ℕ} (p : Bare (Stub n)) (χ : Vertex n→Bool) :
    bareSiteGraph p χ=siteReadout (matchingGraph owner p) χ := by
  ext v w
  rfl

def directEndpointWeight (plus : Bool) {n : ℕ} (G : SimpleGraph (Vertex n)) : ℝ :=
  directGraphWeight (fun v => v.1) (endpointTable plus) (endpointSymm plus) G

def FixedDesign.directTest {n : ℕ} {s : Type3→Chance} (D : FixedDesign n s)
    (plus : Bool) (f : SimpleGraph (Vertex n)→ℝ) : ℝ :=
  (∑ G : DegreeGraphs (owner (n := n)), directEndpointWeight plus G.1 *
    fixedSizeMean D.kept (fun S => f (siteReadout G.1 (fixedFlags D.equiv D.outside S)))) /
    ∑ G : DegreeGraphs (owner (n := n)), directEndpointWeight plus G.1

/-- The conditional matching construction is exactly the simple-graph
law with Eq. (29) product on edges, with the same finite deletion rule. -/
theorem FixedDesign.simpleTest_eq_direct {n : ℕ} {s : Type3→Chance} (D : FixedDesign n s)
    (plus : Bool) (f : SimpleGraph (Vertex n)→ℝ) :
    D.simpleTest plus f = D.directTest plus f := by
  let F (G : SimpleGraph (Vertex n)) :=
    fixedSizeMean D.kept (fun S => f (siteReadout G (fixedFlags D.equiv D.outside S)))
  have hc : (fun v : Vertex n => v.1) ∘ owner=stubColor := rfl
  have he (g : SimpleGraph (Vertex n)→ℝ) :
      (∑ p ∈ simpleMatchings n, edgeWeight stubColor (endpointTable plus) p*g (matchingGraph owner p)) =
        (labelingFactor (owner (n := n)):ℝ)*(∑ G : DegreeGraphs (owner (n := n)),directEndpointWeight plus G.1*g G.1) := by
    have h := simple_graph_weight_sum (owner (n := n)) (fun v => v.1) (endpointTable plus) (endpointSymm plus) g
    rw [hc] at h
    exact h
  have hden : simpleMatchingWeight plus n =
      (labelingFactor (owner (n := n)):ℝ)*(∑ G : DegreeGraphs (owner (n := n)),directEndpointWeight plus G.1) := by
    simpa only [mul_one,simpleMatchingWeight] using he (fun _ => 1)
  have hp : 0<labelingFactor (owner (n := n)) := by
    unfold labelingFactor
    exact Finset.prod_pos fun _ _ => Nat.factorial_pos _
  unfold FixedDesign.simpleTest FixedDesign.directTest
  simp_rw [bareSiteGraph_eq_siteReadout]
  change (∑ p ∈ simpleMatchings n, edgeWeight stubColor (endpointTable plus) p*F (matchingGraph owner p))/
    simpleMatchingWeight plus n = _
  rw [he F,hden,mul_div_mul_left _ _ (Nat.cast_pos.mpr hp).ne']

/-- All four fixed-count Newman comparisons for genuine simple graphs
with the prescribed degrees, sampled with the direct edge product. -/
theorem direct_simple_fixed_count_phase_reversal :
    (∀ n plus, (negativeDesign plus n).removed=(if plus then 71200 else 2700)*(n+1)) ∧
    (∀ n plus, (positiveDesign plus n).removed=(if plus then 8500 else 106800)*(n+1)) ∧
    (∀ plus ε, 0<ε →
      Tendsto (fun n : ℕ => (negativeDesign plus n).directTest plus (giantIndicator ε)) atTop (𝓝 0)) ∧
    (∀ plus, ∃ ε>0,
      Tendsto (fun n : ℕ => (positiveDesign plus n).directTest plus (noGiantIndicator ε)) atTop (𝓝 0)) := by
  have h (plus : Bool) := simple_fixed_phase_reversal plus
  simp_rw [FixedDesign.simpleTest_eq_direct] at h
  exact ⟨fun n plus => negativeDesign_removed plus n,fun n plus => positiveDesign_removed plus n,
    fun plus => (h plus).1,fun plus => (h plus).2⟩

#print axioms FixedDesign.simpleTest_eq_direct
#print axioms direct_simple_fixed_count_phase_reversal

end Pairing
end
end Newman
