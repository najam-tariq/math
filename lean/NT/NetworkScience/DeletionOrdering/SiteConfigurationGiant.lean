import NT.NetworkScience.DeletionOrdering.ConfigurationGiantLimit
import NT.NetworkScience.DeletionOrdering.ExplosionComponents

open Finset
open scoped BigOperators Classical

namespace Newman
noncomputable section
namespace OneType

variable {A V : Type*} [Fintype A] [Fintype V] [Nonempty A]

theorem exploded_large_component_real (owner : A→V) (p : Pairing A) (live : V→Bool)
    (D : ℕ) (hD : ∀ v, degree owner v ≤ D) (k : ℝ) (hk : 2<k)
    (h : ∃ x, k ≤ ((FiniteGraph.component (explodedGraph owner p live) x).card:ℝ)) :
    ∃ v : V, k ≤ ((D+1:ℕ):ℝ)*(FiniteGraph.component (siteGraph owner p live) v).card := by
  obtain ⟨x,hx⟩ := h
  cases x with
  | inl v => exact ⟨v,hx.trans (by exact_mod_cast exploded_component_bound owner p live D hD v)⟩
  | inr a =>
    rcases right_component_small_or_left owner p live a with hsmall | ⟨v,hreach⟩
    · have hv : ((FiniteGraph.component (explodedGraph owner p live) (Sum.inr a)).card:ℝ) ≤ 2 := by
        exact_mod_cast hsmall
      linarith only [hk,hx,hv]
    · rw [FiniteGraph.component_eq _ hreach] at hx
      exact ⟨v,hx.trans (by exact_mod_cast exploded_component_bound owner p live D hD v)⟩

def siteNoLargeProbability (owner : A→V) (live : V→Bool) (D : ℕ) (k : ℝ) : ℝ :=
  FiniteAverage.mean (fun p : Match.Bare A =>
    if ∃ v : V, k ≤ (D:ℝ)*((D+1:ℕ):ℝ)*(FiniteGraph.component (siteGraph owner (bareEquiv p) live) v).card
      then 0 else 1)

/-- Conditional on the fixed retained sites, a positive exploded
moment gap gives a quantitative giant bound for their site graph.
Only the original matching is random in this theorem. -/
theorem site_configuration_giant_tail (owner : A→V) (p₀ : Match.Bare A) (live : V→Bool)
    (D : ℕ) (hD₀ : 1≤D) (hD : ∀ v, degree owner v ≤ D)
    (η : ℝ) (hη : 0<η)
    (hm : η*(Fintype.card A:ℝ) ≤ explodedExcess owner live)
    (q : ℕ) (hq : 2≤q) (hsmall : 4*(D:ℝ)^2 ≤ η*q)
    (hn : 2*q≤Fintype.card A)
    (hk : 2*(D:ℝ)<η*(Fintype.card A:ℝ)/(16*(q:ℝ))) :
    siteNoLargeProbability owner live D (η*(Fintype.card A:ℝ)/(16*(q:ℝ))) ≤
      Real.exp (-giantTilt D η * (η*(Fintype.card A:ℝ)/(16*(q:ℝ)))) := by
  let K := η*(Fintype.card A:ℝ)/(16*(q:ℝ))
  have hDpos : 0<(D:ℝ) := Nat.cast_pos.mpr (by omega)
  have hK : 2<K/(D:ℝ) := (lt_div_iff₀ hDpos).2 hk
  have hmoment : (2+η)*(Fintype.card A:ℝ) ≤
      ∑ a : A, (degree (explodeOwner owner live) (explodeOwner owner live a):ℝ) := by
    unfold explodedExcess at hm
    nlinarith only [hm]
  apply le_trans _ (configuration_supercritical_fraction_tail (explodeOwner owner live) p₀ D
    (explode_degree_cap owner live D hD₀ hD) η hη hmoment q hq hsmall hn)
  unfold siteNoLargeProbability noLargeProbability
  apply FiniteAverage.mean_le
  intro p
  let dCanon : DecidableEq (V⊕A) := inferInstance
  letI : DecidableEq (V⊕A) := Classical.decEq _
  change (if ∃ v : V, K ≤ (D:ℝ)*((D+1:ℕ):ℝ)*(FiniteGraph.component
    (siteGraph owner (bareEquiv p) live) v).card then (0:ℝ) else 1) ≤
    (if ∃ x : V⊕A, K ≤ (D:ℝ)*(FiniteGraph.component
      (explodedGraph owner (bareEquiv p) live) x).card then (0:ℝ) else 1)
  by_cases hsite : ∃ v : V, K ≤ (D:ℝ)*((D+1:ℕ):ℝ)*(FiniteGraph.component
      (siteGraph owner (bareEquiv p) live) v).card
  · rw [if_pos hsite]
    split_ifs <;> norm_num
  · rw [if_neg hsite]
    by_cases hex : ∃ x : V⊕A, K ≤ (D:ℝ)*(FiniteGraph.component
        (explodedGraph owner (bareEquiv p) live) x).card
    · obtain ⟨x,hx⟩ := hex
      have he : K/(D:ℝ) ≤ ((FiniteGraph.component (explodedGraph owner (bareEquiv p) live) x).card:ℝ) :=
        (div_le_iff₀ hDpos).2 (by simpa only [mul_comm] using hx)
      have hd : (Classical.decEq (V⊕A))=dCanon := Subsingleton.elim _ _
      have hce :
          (@FiniteGraph.component (V⊕A) _ (Classical.decEq _) (explodedGraph owner (bareEquiv p) live) _ x).card =
          (@FiniteGraph.component (V⊕A) _ dCanon (explodedGraph owner (bareEquiv p) live) _ x).card :=
        congrArg (fun d => (@FiniteGraph.component (V⊕A) _ d (explodedGraph owner (bareEquiv p) live) _ x).card) hd
      rw [hce] at he
      obtain ⟨v,hv⟩ := exploded_large_component_real owner (bareEquiv p) live D hD _ hK ⟨x,he⟩
      apply (hsite ⟨v,?_⟩).elim
      have hh := (div_le_iff₀ hDpos).1 hv
      have hm : K ≤ (D:ℝ) * (((D+1:ℕ):ℝ)*(FiniteGraph.component (siteGraph owner (bareEquiv p) live) v).card) := by
        simpa only [mul_comm (((D+1:ℕ):ℝ)*(FiniteGraph.component (siteGraph owner (bareEquiv p) live) v).card)] using hh
      simpa only [mul_assoc] using hm
    · rw [if_neg hex]

#print axioms site_configuration_giant_tail

end OneType
end
end Newman
