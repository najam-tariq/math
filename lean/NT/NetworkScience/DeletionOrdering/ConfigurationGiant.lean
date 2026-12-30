import NT.NetworkScience.DeletionOrdering.ConfigurationRun
import NT.NetworkScience.DeletionOrdering.EmpiricalConcentration

open Finset
open scoped BigOperators Classical

namespace Newman
noncomputable section
namespace OneType

open Exploration

variable {A V : Type*} [Fintype A] [Fintype V] [Nonempty A] {owner : A→V}

namespace Queue

def emptyCompletionEquiv (p : Pairing A) : (empty (owner := owner) p).hist.Completion ≃ Pairing A where
  toFun q := q.1
  invFun q := ⟨q,by simp [empty]⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma empty_average (p : Pairing A) (f : Pairing A→ℝ) :
    (empty (owner := owner) p).hist.average (fun q => f q.1) = FiniteAverage.mean f := by
  rw [History.average,FiniteAverage.mean]
  congr 1
  · exact (emptyCompletionEquiv (owner := owner) p).sum_comp f
  · exact_mod_cast Fintype.card_congr (emptyCompletionEquiv (owner := owner) p)

lemma empty_active_card (p : Pairing A) :
    (empty (owner := owner) p).openStubs.card=0 := by
  simp [openStubs,empty,active,seenStubs]

end Queue

/-- The event that no component has enough vertices to hold the
target frontier, in the bare uniform one-type configuration model. -/
def noLargeProbability (owner : A→V) (D : ℕ) (k : ℝ) : ℝ :=
  FiniteAverage.mean (fun p : Match.Bare A =>
    if ∃ v, k ≤ (D:ℝ)*(FiniteGraph.component (graph owner (bareEquiv p)) v).card
    then 0 else 1)

/-- Quantitative supercritical giant bound for one-type matchings.
After t queries, bounded-degree components must contain at least
η*t/(8D) vertices, except on an event exponentially small in t.
The budget guarantees that at most 2t seen vertices are negligible
relative to the original positive excess-degree moment. -/
theorem configuration_supercritical_tail (owner : A→V) (p₀ : Match.Bare A)
    (D : ℕ) (hD : ∀ v, degree owner v ≤ D) (η : ℝ) (hη : 0<η)
    (hm : (2+η)*(Fintype.card A:ℝ) ≤ ∑ a : A, (degree owner (owner a):ℝ))
    (t : ℕ) (ht : 0<t) (hfree : 2*t ≤ Fintype.card A)
    (hseen : (2*(t:ℝ))*(D:ℝ)^2 ≤ (η/2)*(Fintype.card A:ℝ)) :
    noLargeProbability owner D (η*(t:ℝ)/8) ≤ Real.exp (-(min (1/(2*(D:ℝ)+2)) ((η/2)/(2*(2*(D:ℝ)+2)^2)))*η*(t:ℝ)/8) := by
  let Q := Queue.empty (owner := owner) (bareEquiv p₀)
  let μ := η/2
  let L := 2*(D:ℝ)+2
  let θ := min (1/L) (μ/(2*L^2))
  have hμ : 0<μ := by dsimp [μ]; linarith
  have hL : 0<L := by dsimp [L]; positivity
  have hθ : 0<θ := lt_min (div_pos zero_lt_one hL) (div_pos hμ (by positivity))
  have hsmall : θ*L ≤ 1 := (le_div_iff₀ hL).1 (min_le_left _ _)
  have hsmall₂ : θ*L^2 ≤ μ/2 := by
    have hL₂ : 0<L^2 := pow_pos hL _
    apply (le_div_iff₀ hL₂).1
    exact (min_le_right _ _).trans_eq (by field_simp [hL.ne'] <;> ring)
  have hgood : Queue.Good D η t Q := by
    constructor
    · simpa [Q,Queue.empty] using hfree
    · simpa [Q,Queue.empty,Nat.cast_mul] using hseen
  have htail := (Queue.process owner).lower_tail (Queue.Good D η) μ L θ hμ hL hθ hsmall hsmall₂
    (fun _ Q _ b => Q.reward_bounded D hD b)
    (fun _ Q hs => Q.good_drift hs hD hη hm)
    (fun _ Q hs b hb => Q.good_next hs b hb) t Q hgood
  have hzero : (Q.openStubs.card:ℝ)=0 := by simp [Q,Queue.empty_active_card]
  have hav := Queue.average_endFrontier (D := D) (η := η) t Q hgood
    (fun r => if r ≤ μ*(t:ℝ)/4 then (1:ℝ) else 0)
  rw [hzero] at hav
  simp only [zero_add] at hav
  rw [← hav] at htail
  have hc : μ*(t:ℝ)/4=η*(t:ℝ)/8 := by dsimp [μ]; ring
  have hcpos : 0<μ*(t:ℝ)/4 := by positivity
  have hb : noLargeProbability owner D (η*(t:ℝ)/8) =
    Q.hist.average (fun p =>
      if ∃ v, η*(t:ℝ)/8 ≤ (D:ℝ)*(FiniteGraph.component (graph owner p.1) v).card then 0 else 1) := by
    let g (p : Pairing A) : ℝ :=
      if ∃ v, η*(t:ℝ)/8 ≤ (D:ℝ)*(FiniteGraph.component (graph owner p) v).card then 0 else 1
    refine Eq.trans ?_ (Queue.empty_average (owner := owner) (bareEquiv p₀) g).symm
    unfold noLargeProbability FiniteAverage.mean
    change (∑ p : Match.Bare A, g (bareEquiv p))/Fintype.card (Match.Bare A) =
      (∑ p : Pairing A, g p)/Fintype.card (Pairing A)
    rw [bareEquiv.sum_comp]
    have he := Fintype.card_congr (bareEquiv (A := A))
    rw [he]
  rw [hb]
  refine (History.average_le Q.hist _ _ ?_).trans (htail.trans_eq ?_)
  · intro p
    by_cases h : Queue.endFrontier t Q p ≤ μ*(t:ℝ)/4
    · rw [if_pos h]
      split_ifs <;> norm_num
    · rw [if_neg h]
      have hp : 0<Queue.endFrontier t Q p := hcpos.trans (lt_of_not_ge h)
      obtain ⟨v,hv⟩ := Queue.endFrontier_component_bound D hD t Q p hp
      rw [if_pos ⟨v,hc.symm ▸ (lt_of_not_ge h).le.trans hv⟩]
  · congr 1
    dsimp [θ,μ,L]
    ring

#print axioms configuration_supercritical_tail

end OneType
end
end Newman
