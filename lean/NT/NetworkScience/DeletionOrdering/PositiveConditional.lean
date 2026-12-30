import NT.NetworkScience.DeletionOrdering.InternalProfile
import NT.NetworkScience.DeletionOrdering.UniformLaw

open Finset
open scoped BigOperators Classical

namespace Newman
noncomputable section
namespace Pairing

open Match

variable {n : ℕ} {M : Counts} {i : Type3} {S : Finset (Stub n)}

lemma local_siteGraph_le_full (p : GivenInternal (stubColor (n := n)) M i S)
    (χ : Vertex n→Bool) :
    OneType.siteGraph (internalOwner S) (OneType.bareEquiv p.localMatching) χ ≤ retainedGraph p.1 χ := by
  intro u v h
  obtain ⟨⟨hne,a,ha,hb⟩,hu,hv⟩ := h
  exact ⟨⟨hne,a.1,ha,hb⟩,hu,hv⟩

lemma component_card_le_of_le {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G ≤ H) (v : V) :
    (FiniteGraph.component G v).card ≤ (FiniteGraph.component H v).card := by
  apply Finset.card_le_card
  intro u hu
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hu).2.mono h⟩

def scaledFailure (p : Full (stubColor (n := n)) M) (χ : Vertex n→Bool) (K : ℝ) : ℝ :=
  if ∃ v, K ≤ 30*((FiniteGraph.component (retainedGraph p χ) v).card:ℝ) then 0 else 1

lemma scaledFailure_nonneg (p : Full (stubColor (n := n)) M) (χ : Vertex n→Bool) (K : ℝ) :
    0 ≤ scaledFailure p χ K := by unfold scaledFailure; split_ifs <;> norm_num

lemma scaledFailure_le_one (p : Full (stubColor (n := n)) M) (χ : Vertex n→Bool) (K : ℝ) :
    scaledFailure p χ K ≤ 1 := by unfold scaledFailure; split_ifs <;> norm_num

/-- Conditional on the degree class's internal set and the retention
flags, the probability of failing to find a large full component is
bounded by the single-class configuration theorem. -/
theorem conditional_scaled_failure [Nonempty (GivenInternal (stubColor (n := n)) M i S)]
    [Nonempty (↥S)] (χ : Vertex n→Bool) (η : ℝ) (hη : 0<η)
    (q : ℕ) (hq : 2 ≤ q) (hsmall : (4:ℝ)*5^2 ≤ η*q)
    (hn : 2*q ≤ S.card) (hk : 10 < η*(S.card:ℝ)/(16*(q:ℝ))) :
    FiniteAverage.mean (fun p : GivenInternal (stubColor (n := n)) M i S =>
        scaledFailure p.1 χ (η*(S.card:ℝ)/(16*(q:ℝ)))) ≤ (if OneType.explodedExcess (internalOwner S) χ < η*(S.card:ℝ) then 1 else 0) +
      Real.exp (-OneType.giantTilt 5 η*(η*(S.card:ℝ)/(16*(q:ℝ)))) := by
  let p₀ : GivenInternal (stubColor (n := n)) M i S := Classical.choice inferInstance
  let K := η*(S.card:ℝ)/(16*(q:ℝ))
  have hD : ∀ v, OneType.degree (internalOwner S) v ≤ 5 := by
    intro v
    have he := congrArg (fun T : Finset (Stub n) => OneType.degree (internalOwner T) v) p₀.2
    exact he.symm.le.trans (internal_degree_cap p₀.1 i v)
  by_cases hm : OneType.explodedExcess (internalOwner S) χ < η*(S.card:ℝ)
  · rw [if_pos hm]
    calc
      _ ≤ FiniteAverage.mean (fun _ : GivenInternal (stubColor (n := n)) M i S => 1) :=
        FiniteAverage.mean_le _ _ (fun p => scaledFailure_le_one p.1 χ K)
      _ ≤ _ := by rw [FiniteAverage.mean_const]; exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [if_neg hm,zero_add]
    let f (p : Bare (↥S)) : ℝ :=
      if ∃ v : Vertex n, K ≤ (5:ℝ)*((5+1:ℕ):ℝ)*
        (@FiniteGraph.component (Vertex n) _ (Classical.decEq _)
          (OneType.siteGraph (internalOwner S) (OneType.bareEquiv p) χ) _ v).card then 0 else 1
    have hle : FiniteAverage.mean (fun p : GivenInternal (stubColor (n := n)) M i S =>
        scaledFailure p.1 χ K) ≤ FiniteAverage.mean f := by
      rw [← GivenInternal.local_uniform_expectation (color := stubColor (n := n)) (M := M) (i := i) (S := S) f]
      apply FiniteAverage.mean_le
      intro p
      unfold f
      split_ifs with h
      · obtain ⟨v,hv⟩ := h
        have hmono := component_card_le_of_le (local_siteGraph_le_full p χ) v
        let G := OneType.siteGraph (internalOwner S) (OneType.bareEquiv p.localMatching) χ
        have hcard : (@FiniteGraph.component (Vertex n) _ (Classical.decEq _) G _ v).card =
            (FiniteGraph.component G v).card := congrArg
              (fun d => (@FiniteGraph.component (Vertex n) _ d G _ v).card) (Subsingleton.elim _ _)
        change K ≤ (5:ℝ)*((5+1:ℕ):ℝ)*((@FiniteGraph.component (Vertex n) _
          (Classical.decEq _) G _ v).card:ℝ) at hv
        rw [hcard] at hv
        have hc : K ≤ 30*((FiniteGraph.component (retainedGraph p.1 χ) v).card:ℝ) := by
          have hh : (30:ℝ)*((FiniteGraph.component (OneType.siteGraph (internalOwner S)
            (OneType.bareEquiv p.localMatching) χ) v).card:ℝ) ≤
            30*((FiniteGraph.component (retainedGraph p.1 χ) v).card:ℝ) :=
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmono) (by norm_num)
          exact hv.trans (by norm_num at hh ⊢; exact hh)
        exact le_of_eq (if_pos ⟨v,hc⟩)
      · exact scaledFailure_le_one p.1 χ _
    apply hle.trans
    have he := OneType.site_configuration_giant_tail (internalOwner S) p₀.localMatching χ 5
      (by decide) hD η hη (by simpa only [Fintype.card_coe] using le_of_not_gt hm)
      q hq hsmall (by simpa only [Fintype.card_coe] using hn)
      (by simpa only [Fintype.card_coe,Nat.cast_ofNat,show (2:ℝ)*5=10 by norm_num] using hk)
    simpa [OneType.siteNoLargeProbability,Fintype.card_coe,f,K] using he

#print axioms local_siteGraph_le_full
#print axioms conditional_scaled_failure

end Pairing
end
end Newman
