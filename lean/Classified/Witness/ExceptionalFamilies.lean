module

public import Witness.ExceptionalMinimum
public import Witness.ExceptionalSmallOrders

@[expose] public section

/-! All field parameters of the ten exceptional series. Arithmetic and
group theory are separated: a field-size/order identification, an outer
divisibility theorem and, only on the large branch, an index bound are
data. This file does not assert a classification of finite simple groups. -/
open Real Finset
namespace HS.AlmostSimple.Weighted
noncomputable section
open BinaryMass

open ExceptionalFamily

/-- The uniform outer-order multiple, with the sharper orders 2 in
G₂(4) and E₆(2) (ATLAS G24 and E62). -/
def outer (e : ExceptionalFamily) (q f : ℕ) : ℕ :=
  if (e=g2 ∧ q=4) ∨ (e=e6 ∧ q=2) then 2 else automorphismFactor e * f

def admissible (e : ExceptionalFamily) (p f : ℕ) : Prop :=
  p.Prime ∧ 0 < f ∧ (e=g2 → 2 < p^f) ∧
    (e.specialBase ≠ 0 → p=e.specialBase ∧ 3 ≤ f ∧ f%2=1)

instance (e : ExceptionalFamily) (p f : ℕ) : Decidable (admissible e p f) := by
  unfold admissible
  infer_instance

def enumerated (s t : ℕ) : Prop :=
  (s=29120 ∧ t=3) ∨ (s=251596800 ∧ t=2) ∨
    ∃ r ∈ SmallOrder.rows, s=r.order ∧ t=r.prime

instance (s t : ℕ) : Decidable (enumerated s t) := by unfold enumerated; infer_instance

set_option maxHeartbeats 3000000 in
theorem small_fields (e : ExceptionalFamily) :
    ∀ p ∈ List.range 7, ∀ f ∈ List.range 7, admissible e p f → p^f < firstField e →
      enumerated (groupOrder (p^f) e) (outer e (p^f) f) := by
  cases e <;> decide +kernel

theorem small_parameters {e : ExceptionalFamily} {p f : ℕ}
    (ha : admissible e p f) (h : p^f < firstField e) :
    enumerated (groupOrder (p^f) e) (outer e (p^f) f) := by
  have hl : p ≤ p^f := Nat.le_self_pow ha.2.1.ne' _
  have hq := Nat.pow_le_pow_left ha.1.two_le f
  have hf : f < 7 := by
    by_contra! hh
    have ht : firstField e ≤ 2^7 := by cases e <;> decide
    exact (not_le_of_gt h) (ht.trans ((Nat.pow_le_pow_right (by decide) hh).trans hq))
  have hp : p < 7 := by
    by_cases ht : e.specialBase=0
    · have he : firstField e ≤ 7 := by revert ht; cases e <;> decide
      exact hl.trans_lt (h.trans_le he)
    · rw [(ha.2.2.2 ht).1]
      cases e <;> decide
  exact small_fields e p (List.mem_range.mpr hp) f (List.mem_range.mpr hf) ha h

theorem large_outer {e : ExceptionalFamily} {q : ℕ} (h : firstField e ≤ q) (f : ℕ) :
    outer e q f = automorphismFactor e * f := by
  unfold outer
  split_ifs with he
  · rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [firstField] at h
  · rfl

#print axioms small_fields
#print axioms small_parameters
#print axioms large_outer
theorem all_exceptional {G : Type} [Group G] [Finite G] (N : Subgroup G)
    [N.Normal] [IsSimpleGroup N] [Group.IsSolvable (G ⧸ N)]
    (e : ExceptionalFamily) (p f : ℕ) (ha : admissible e p f)
    (hs : Nat.card N = groupOrder (p^f) e)
    (hd : Nat.card (G ⧸ N) ∣ outer e (p^f) f)
    (hi : firstField e ≤ p^f → ∀ H : Subgroup N, H ≠ ⊤ → degree (p^f) e ≤ H.index) :
    CosetIndexRepetition G := by
  by_cases h : firstField e ≤ p^f
  · have hq : 2 ≤ p^f := ha.1.two_le.trans (Nat.le_self_pow ha.2.1.ne' _)
    rw [large_outer h] at hd
    exact exceptional_extension N e ha.2.1 (Nat.pow_le_pow_left ha.1.two_le _) h
      (hs.le.trans (order_bound e hq)) hd (fun H hH => (degree_lower e hq h).trans (hi h H hH))
  · rcases small_parameters ha (lt_of_not_ge h) with ⟨h1,h2⟩|⟨h1,h2⟩|⟨r,hr,h1,h2⟩
    · exact SmallOrder.suzuki8 N (hs.trans h1) (hd.trans h2.dvd)
    · exact SmallOrder.g2four N (hs.trans h1) (hd.trans h2.dvd)
    · exact SmallOrder.covered N r hr (hs.trans h1) (hd.trans h2.dvd)

#print axioms all_exceptional

end
end HS.AlmostSimple.Weighted
