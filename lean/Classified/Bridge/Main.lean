module

public import Bridge.F4
public import Bridge.G2
public import Bridge.SeriesE
public import Bridge.Suzuki
public import Bridge.Ree
public import Bridge.Large
public import Bridge.Twisted

/-!
# Repetition of subgroup indices in finite almost simple groups

The socle is supplied by the definition of almost simplicity. Classification is
a theorem, not an input. The residual reduction has already handled alternating,
classical and sporadic socles, the Tits group and exceptional small parameters.
The ten ordinary and twisted exceptional series complete the case split.
-/
public section

namespace HS.AlmostSimple
open HS.Classified

theorem restricted : RestrictedConjecture := by
  intro G _ _ h
  obtain ⟨N,hN,hs,hn,hc⟩ := h
  change CosetIndexRepetition G
  by_contra bad
  obtain ⟨e,p,f,hm,_⟩ := residual N hn hc bad
  apply bad
  cases e with
  | suzuki => exact suzuki_repetition N hn hc hm
  | ree => exact Ree.repetition N hn hc hm
  | g2 => exact g2_repetition N hn hc hm
  | d4Twisted => exact triality_repetition N hn hc hm
  | f4Twisted => exact large_repetition N hn hc hm
  | f4 => exact f4_repetition N hn hc hm
  | e6 => exact e6_repetition N hn hc hm
  | e6Twisted => exact graph_repetition N hn hc hm
  | e7 => exact e7_repetition N hn hc hm
  | e8 => exact e8_repetition N hn hc hm

/-- Expanded statement, independent of all local predicates and certificates. -/
theorem finite_almost_simple_partition
    (G : Type) [Group G] [Finite G] (N : Subgroup G) [N.Normal] [IsSimpleGroup N]
    (hn : ∃ a b : N, ¬ Commute a b)
    (hc : ∀ g : G, (∀ a : N, Commute g (a : G)) → g = 1)
    (n : ℕ) (h : 2 ≤ n) (H : Fin n → Subgroup G) (t : Fin n → G)
    (cover : ∀ x : G, ∃! i : Fin n, (t i)⁻¹ * x ∈ H i) :
    ∃ i j : Fin n, i ≠ j ∧ (H i).index = (H j).index :=
  restricted G ⟨N,inferInstance,inferInstance,hn,hc⟩ n h H t cover

#print axioms restricted
#print axioms finite_almost_simple_partition

end HS.AlmostSimple
