import NT.NetworkScience.DeletionOrdering.FixedCountPhaseReversal
import NT.NetworkScience.DeletionOrdering.SimpleGraphMatchings

open Finset Filter
open scoped Topology BigOperators Classical

namespace Newman
noncomputable section
namespace Pairing

open Match SubsetSample OneType

def simpleMatchings (n : ℕ) : Finset (Bare (Stub n)) :=
  Finset.univ.filter (OneType.IsSimpleMatching (owner (n := n)))

def allMatchingWeight (plus : Bool) (n : ℕ) : ℝ :=
  ∑ p : Bare (Stub n), edgeWeight stubColor (endpointTable plus) p

def simpleMatchingWeight (plus : Bool) (n : ℕ) : ℝ :=
  ∑ p ∈ simpleMatchings n, edgeWeight stubColor (endpointTable plus) p

def simplicityProbability (plus : Bool) (n : ℕ) : ℝ :=
  simpleMatchingWeight plus n/allMatchingWeight plus n

def FixedDesign.simpleTest {n : ℕ} {s : Type3→Chance} (D : FixedDesign n s)
    (plus : Bool) (f : SimpleGraph (Vertex n)→ℝ) : ℝ :=
  (∑ p ∈ simpleMatchings n, edgeWeight stubColor (endpointTable plus) p *
    fixedSizeMean D.kept (fun S => f (bareSiteGraph p (fixedFlags D.equiv D.outside S)))) /
    simpleMatchingWeight plus n

lemma allMatchingWeight_pos (plus : Bool) (n : ℕ) : 0<allMatchingWeight plus n := by
  let p : Bare (Stub n) := ((conditionedTableEquiv stubColor (poolCounts plus n)).symm (exactFull plus n)).1
  have hE : jointLaw (endpointTable plus) := by cases plus <;> first | exact disassortative_law | exact assortative_law
  have hp : 0<edgeWeight stubColor (endpointTable plus) p :=
    Finset.prod_pos (fun a _ => hE.2.1 _ _)
  exact hp.trans_le (Finset.single_le_sum (s := Finset.univ)
    (fun q _ => edge_weight_nonneg_site plus q) (Finset.mem_univ p))

lemma simpleMatchingWeight_nonneg (plus : Bool) (n : ℕ) : 0 ≤ simpleMatchingWeight plus n :=
  Finset.sum_nonneg (fun p _ => edge_weight_nonneg_site plus p)

lemma FixedDesign.simpleTest_nonneg {n : ℕ} {s : Type3→Chance} (D : FixedDesign n s)
    (plus : Bool) (f : SimpleGraph (Vertex n)→ℝ) (hf : ∀ G,0 ≤ f G) : 0 ≤ D.simpleTest plus f := by
  unfold FixedDesign.simpleTest
  exact div_nonneg (Finset.sum_nonneg fun p _ => mul_nonneg (edge_weight_nonneg_site plus p)
    (fixedSizeMean_nonneg (fun S => hf _))) (simpleMatchingWeight_nonneg _ _)

/-- Conditioning on simplicity costs at most its reciprocal
probability for any nonnegative graph test. -/
theorem FixedDesign.simpleTest_le {n : ℕ} {s : Type3→Chance} (D : FixedDesign n s)
    (plus : Bool) (f : SimpleGraph (Vertex n)→ℝ) (hf : ∀ G,0 ≤ f G)
    {c : ℝ} (hc : 0<c) (hprob : c ≤ simplicityProbability plus n) :
    D.simpleTest plus f ≤ D.test plus f/c := by
  let W := allMatchingWeight plus n
  let S := simpleMatchingWeight plus n
  have hW : 0<W := allMatchingWeight_pos plus n
  have hS : 0<S := by
    have h : c*W ≤ S := (le_div_iff₀ hW).mp hprob
    exact (mul_pos hc hW).trans_le h
  let g (p : Bare (Stub n)) : ℝ := edgeWeight stubColor (endpointTable plus) p *
    fixedSizeMean D.kept (fun T => f (bareSiteGraph p (fixedFlags D.equiv D.outside T)))
  have hg (p : Bare (Stub n)) : 0 ≤ g p :=
    mul_nonneg (edge_weight_nonneg_site plus p) (fixedSizeMean_nonneg (fun T => hf _))
  have hnum : (∑ p ∈ simpleMatchings n, g p) ≤ ∑ p, g p :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun p _ _ => hg p)
  apply (le_div_iff₀ hc).2
  change (∑ p ∈ simpleMatchings n, g p)/S*c ≤ (∑ p, g p)/W
  calc
    _ ≤ ((∑ p ∈ simpleMatchings n, g p)/S)*(S/W) :=
      mul_le_mul_of_nonneg_left hprob
        (div_nonneg (Finset.sum_nonneg fun p _ => hg p) hS.le)
    _ = (∑ p ∈ simpleMatchings n, g p)/W := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hnum hW.le

/-- The only extra probabilistic input needed for simplicity
conditioning is a positive asymptotic lower bound on the mass of
simple matchings. The phase comparisons then transfer at the exact
deletion counts, without changing the cut points. -/
theorem simple_fixed_phase_of_mass (plus : Bool) {c : ℝ} (hc : 0<c)
    (hsimple : ∀ᶠ n : ℕ in atTop, c ≤ simplicityProbability plus (n+1)) :
    (∀ ε>0, Tendsto (fun n : ℕ => (negativeDesign plus n).simpleTest plus (giantIndicator ε))
      atTop (𝓝 0)) ∧
    (∃ ε>0, Tendsto (fun n : ℕ => (positiveDesign plus n).simpleTest plus (noGiantIndicator ε))
      atTop (𝓝 0)) := by
  constructor
  · intro ε hε
    have hh := (weighted_fixed_subcritical plus ε hε).div_const c
    rw [zero_div] at hh
    refine squeeze_zero' (Eventually.of_forall fun n =>
      (negativeDesign plus n).simpleTest_nonneg plus _ (giantIndicator_nonneg ε)) ?_ hh
    filter_upwards [hsimple] with n hn
    exact (negativeDesign plus n).simpleTest_le plus _ (giantIndicator_nonneg ε) hc hn
  · obtain ⟨ε,hε,h⟩ := weighted_fixed_supercritical plus
    have hh := h.div_const c
    rw [zero_div] at hh
    refine ⟨ε,hε,squeeze_zero' (Eventually.of_forall fun n =>
      (positiveDesign plus n).simpleTest_nonneg plus _ (noGiantIndicator_nonneg ε)) ?_ hh⟩
    filter_upwards [hsimple] with n hn
    exact (positiveDesign plus n).simpleTest_le plus _ (noGiantIndicator_nonneg ε) hc hn

#print axioms simple_fixed_phase_of_mass

end Pairing
end
end Newman
