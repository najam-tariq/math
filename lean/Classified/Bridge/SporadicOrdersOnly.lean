module

public import Bridge.FischerOrbit
public import Bridge.ONanExtension
public import Witness.SporadicCoverage

@[expose] public section

/-! Just two subgroup-index bounds remain for the abstract order rows. For O'Nan
we allow the outer group order to divide 4. -/
namespace HS.AlmostSimple
noncomputable section
namespace AtlasRow

def outerBound (r : AtlasRow) : ℕ := if r = .ON then 4 else 2

theorem orders_and_largest {G : Type} [Group G] [Finite G] (N : Subgroup G)
    [N.Normal] [IsSimpleGroup N] (r : AtlasRow) (hs : Nat.card N = r.size)
    (ht : Nat.card (G ⧸ N) ∣ r.outerBound)
    (big : r = .B ∨ r = .M → ∀ H : Subgroup N, H ≠ ⊤ → r.floorIndex ≤ H.index) :
    CosetIndexRepetition G := by
  by_cases h : r = .ON
  · subst r; exact on_extension_four N hs ht
  rw [outerBound,if_neg h] at ht
  by_cases hMcL : r = .McL
  · subst r
    exact PairSieve.extension N .McL hs ht PairSieve.verifiedMcL.1 PairSieve.verifiedMcL.2
      (by simp) (by simp)
  by_cases hSuz : r = .Suz
  · subst r
    exact PairSieve.extension N .Suz hs ht PairSieve.verifiedSuz.1 PairSieve.verifiedSuz.2
      (by simp) (by simp)
  by_cases hFi22 : r = .Fi22
  · subst r
    exact PairSieve.extension N .Fi22 hs ht PairSieve.verifiedFi22.1 PairSieve.verifiedFi22.2
      (by simp) (by simp)
  by_cases hFi23 : r = .Fi23
  · subst r
    exact PairSieve.extension N .Fi23 hs ht PairSieve.verifiedFi23.1 PairSieve.verifiedFi23.2
      (by simp) (by simp)
  by_cases hCo1 : r = .Co1
  · subst r
    exact PairSieve.extension N .Co1 hs ht PairSieve.verifiedCo1.1 PairSieve.verifiedCo1.2
      (by simp) (by simp)
  by_cases hFi24 : r = .Fi24
  · subst r
    exact PairSieve.fischer24_extension N hs ht
  apply all_sporadic N r hs ht
  intro hr
  simp [remaining,hMcL,hSuz,hFi22,hFi23,hCo1,hFi24] at hr
  exact big hr

#print axioms orders_and_largest

end AtlasRow
end

end HS.AlmostSimple
