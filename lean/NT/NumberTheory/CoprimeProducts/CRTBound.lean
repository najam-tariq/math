import NT.NumberTheory.CoprimeProducts.CRTClasses

namespace McNewSetty

open Finset
open scoped Finset BigOperators
variable {m n : ℕ} [NeZero m] [NeZero n]

def mixedLeft (hc : m.Coprime n) (c : CoverSystem (m*n)) (ij : ActiveDivisor m × ActiveDivisor n) :
    Finset (ZMod m) :=
  chosenFiber ij.1 (ZMod.chineseRemainder hc (c (mixedDivisor ij.1 ij.2))).1

def mixedRight (hc : m.Coprime n) (c : CoverSystem (m*n)) (ij : ActiveDivisor m × ActiveDivisor n) :
    Finset (ZMod n) :=
  chosenFiber ij.2 (ZMod.chineseRemainder hc (c (mixedDivisor ij.1 ij.2))).2

theorem cover_crt_subset (hc : m.Coprime n) (c : CoverSystem (m*n))
    (U : Finset (ZMod m)) (V : Finset (ZMod n))
    (hU : Disjoint (cover (leftChoices hc c)) U)
    (hV : Disjoint (cover (rightChoices hc c)) V) :
    (cover c).map (ZMod.chineseRemainder hc).toEquiv.toEmbedding ⊆
      (univ \ (U ×ˢ V)) ∪ ((univ : Finset (ActiveDivisor m)) ×ˢ (univ : Finset (ActiveDivisor n))).biUnion
        (fun ij => (U ∩ mixedLeft hc c ij) ×ˢ (V ∩ mixedRight hc c ij)) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
  let y := ZMod.chineseRemainder hc x
  change y∈_
  by_cases h : y∈U ×ˢ V
  · obtain ⟨hu,hv⟩ := Finset.mem_product.mp h
    obtain ⟨d,hd⟩ := (mem_cover c x).mp hx
    rcases activeDivisor_cases hc d with ⟨i,rfl⟩ | ⟨j,rfl⟩ | ⟨i,j,rfl⟩
    · have hh := (residueFiber_left_mem hc i.dvd x (c (leftDivisor i))).mp hd
      have hm : y.1 ∈ cover (leftChoices hc c) := (mem_cover _ _).mpr ⟨i,hh⟩
      exact (Finset.disjoint_left.mp hU hm hu).elim
    · have hh := (residueFiber_right_mem hc j.dvd x (c (rightDivisor j))).mp hd
      have hm : y.2 ∈ cover (rightChoices hc c) := (mem_cover _ _).mpr ⟨j,hh⟩
      exact (Finset.disjoint_left.mp hV hm hv).elim
    · have hh := (residueFiber_crt_mem hc i.dvd j.dvd x (c (mixedDivisor i j))).mp hd
      apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨(i,j),by simp,Finset.mem_product.mpr ⟨?_,?_⟩⟩
      · exact Finset.mem_inter.mpr ⟨hu,hh.1⟩
      · exact Finset.mem_inter.mpr ⟨hv,hh.2⟩
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨mem_univ _,h⟩)

theorem cover_card_bound_of_factor_capacities (hc : m.Coprime n) (c : CoverSystem (m*n))
    (U : Finset (ZMod m)) (V : Finset (ZMod n))
    (hU : Disjoint (cover (leftChoices hc c)) U)
    (hV : Disjoint (cover (rightChoices hc c)) V)
    (ra : ActiveDivisor m → ℕ) (rb : ActiveDivisor n → ℕ) (R Q : ℕ)
    (hR : U.card+R=m) (hQ : V.card+Q=n)
    (hSa : (∑ i : ActiveDivisor m, ra i) ≤ R)
    (hSb : (∑ j : ActiveDivisor n, rb j) ≤ Q)
    (ha : ∀ (i : ActiveDivisor m) x, (U ∩ chosenFiber i x).card≤ra i)
    (hb : ∀ (j : ActiveDivisor n) x, (V ∩ chosenFiber j x).card≤rb j) :
    (cover c).card≤n*R+m*Q := by
  rw [← Finset.card_map (ZMod.chineseRemainder hc).toEquiv.toEmbedding]
  apply (Finset.card_le_card (cover_crt_subset hc c U V hU hV)).trans
  simpa only [ZMod.card] using
    mixed_varying_coverage_bound U V univ univ (mixedLeft hc c) (mixedRight hc c)
      ra rb R Q (by simpa only [ZMod.card] using hR) (by simpa only [ZMod.card] using hQ)
      hSa hSb (fun i _ j _ => ha i _) (fun i _ j _ => hb j _)

#print axioms cover_crt_subset
#print axioms cover_card_bound_of_factor_capacities

end McNewSetty
