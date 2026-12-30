module

public import Witness.ClassicalParameters
public import Witness.ClassicalTail
public import Witness.TableData

@[expose] public section

namespace HS.AlmostSimple

/-- Enumerate the prime and exponent, then generate the field. Injectivity
is not assumed by the certificate. The exact count is checked separately. -/
def smallClassicalFields : List (ℕ × ℕ) :=
  ((List.range 256).filter (fun p => decide (Nat.Prime p))).flatMap (fun p =>
    ((List.range 8).filter (fun f => decide (0 < f ∧ p^f < 256))).map (fun f => (p,f)))

theorem smallClassicalFields_complete (c : ClassicalCase) (h : c.Valid) (hq : c.field < 256) :
    (c.prime,c.exponent) ∈ smallClassicalFields := by
  have hp : c.prime < 256 := (Nat.le_self_pow h.2.2.1.ne' _).trans_lt (h.2.2.2 ▸ hq)
  have hf : c.exponent < 8 := c.exponent_lt h hq
  apply List.mem_flatMap_of_mem
    (a := c.prime) (List.mem_filter.mpr ⟨List.mem_range.mpr hp, decide_eq_true h.2.1⟩)
  exact List.mem_map.mpr ⟨c.exponent,
    List.mem_filter.mpr ⟨List.mem_range.mpr hf,decide_eq_true ⟨h.2.2.1,h.2.2.2 ▸ hq⟩⟩,rfl⟩

theorem smallClassicalFields_card : smallClassicalFields.length = 69 := by decide +kernel

namespace ClassicalCase

def fromField (T : ClassicalFamily) (n : ℕ) (v : ℕ × ℕ) : ClassicalCase :=
  ⟨T,n,v.1^v.2,v.1,v.2⟩

theorem fromField_eq (c : ClassicalCase) (h : c.Valid) :
    fromField c.family c.dimension (c.prime,c.exponent) = c := by
  rcases c with ⟨T,n,q,p,f⟩
  have he : q = p^f := h.2.2.2
  subst q
  rfl

def FirstScreen (c : ClassicalCase) : Prop :=
  ((3*c.ell*c.logCeiling : ℕ) : ℚ) * quotientMassBound c.outer < c.minimum

instance (c : ClassicalCase) : Decidable c.FirstScreen := by
  unfold FirstScreen
  infer_instance

def TailMatch (c : ClassicalCase) (r : BucketRow) : Prop :=
  r.size = c.size ∧ r.outer = c.outer ∧ r.minIndex = c.minimum

instance (c : ClassicalCase) (r : BucketRow) : Decidable (c.TailMatch r) := by
  unfold TailMatch
  infer_instance

def TableMatch (c : ClassicalCase) (r : OrderTable) : Prop :=
  r.size = c.size ∧ r.outerMultiple = c.outer

instance (c : ClassicalCase) (r : OrderTable) : Decidable (c.TableMatch r) := by
  unfold TableMatch
  infer_instance

def check (c : ClassicalCase) : Bool :=
  (decide (¬ c.Allowed) || decide (c.outer = 1) || decide c.FirstScreen) ||
    ((classicalTailRows.any fun r => decide (c.TailMatch r)) ||
      (citedOrderTables.any fun r => decide (c.TableMatch r)))

theorem check_cases (c : ClassicalCase) (h : c.Allowed) (hc : c.check = true) :
    c.outer = 1 ∨ c.FirstScreen ∨
      (∃ r ∈ classicalTailRows, c.TailMatch r) ∨ (∃ r ∈ citedOrderTables, c.TableMatch r) := by
  simp only [check,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at hc
  rcases hc with ((hh | hh) | hh) | (hh | hh)
  · exact (hh h).elim
  · exact Or.inl hh
  · exact Or.inr (Or.inl hh)
  · exact Or.inr (Or.inr (Or.inl hh))
  · exact Or.inr (Or.inr (Or.inr hh))

/-- A separate finite certificate is made for each family and dimension so
kernel evaluation never needs to retain the complete sweep at once. -/
def cellCheck (T : ClassicalFamily) (n : ℕ) : Prop :=
  (smallClassicalFields.all fun v => (fromField T n v).check) = true

instance (T : ClassicalFamily) (n : ℕ) : Decidable (cellCheck T n) := by
  unfold cellCheck
  infer_instance

end ClassicalCase

#print axioms smallClassicalFields_complete
#print axioms smallClassicalFields_card
#print axioms ClassicalCase.check_cases

end HS.AlmostSimple
