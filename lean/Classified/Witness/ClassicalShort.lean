module

public import Witness.ClassicalMidfield
public import Witness.ClassicalSweepData

@[expose] public section

namespace HS.AlmostSimple
namespace ClassicalCase

theorem logCeiling_le_eight (c : ClassicalCase) : c.logCeiling ≤ 8 := by
  unfold logCeiling
  cases h : (List.range 8).find? (fun b => decide (c.logTest b)) with
  | none => decide
  | some b => exact (List.mem_range.mp (List.mem_of_find?_eq_some h)).le

theorem minimum_ge_cube (c : ClassicalCase) (h : c.Allowed) (hq : 32 ≤ c.field)
    (hOther : ¬ (c.family = .L ∨ c.family = .U)) : c.field^3 ≤ c.minimum := by
  rcases c with ⟨T,n,q,p,f⟩
  change 32 ≤ q at hq
  have hp : 0 < q := by omega
  have hd := h.1
  cases T <;> simp only [ClassicalFamily.allowedDimension,minimum] at hd ⊢
  · exact (hOther (.inl rfl)).elim
  · exact (hOther (.inr rfl)).elim
  · rw [if_neg (by omega : q ≠ 2)]
    exact Nat.pow_le_pow_right hp (by omega)
  all_goals exact Nat.pow_le_pow_right hp (by omega)

/-- For symplectic and orthogonal families the minimum grows at least
cubically, so the same coarse arithmetic already works from q = 32. -/
theorem firstScreen_of_other_ge32 (c : ClassicalCase) (h : c.Valid)
    (hq : 32 ≤ c.field) (hq' : c.field < 4096)
    (hOther : ¬(c.family = .L ∨ c.family = .U)) : c.FirstScreen := by
  have he := c.ell_le h hq'
  have hb := c.logCeiling_le_eight
  have hf : c.exponent < 12 := c.exponent_lt h hq'
  have ht := c.outer_le h.1
  have ht' : c.outer ≤ 264 := by omega
  have hSqrt : c.outer.sqrt ≤ 16 := by
    by_contra! hh
    have hp := Nat.pow_le_pow_left (show 17 ≤ c.outer.sqrt by omega) 2
    have hs := Nat.sqrt_le' c.outer
    norm_num at hp
    omega
  have hM : quotientMassBound c.outer ≤ 32 :=
    (quotientMassBound_le_twice_natSqrt _).trans (by
      have h : (c.outer.sqrt : ℚ) ≤ 16 := by exact_mod_cast hSqrt
      linarith only [h])
  have hMin : (32768 : ℚ) ≤ c.minimum := by
    exact_mod_cast ((Nat.pow_le_pow_left hq 3).trans (c.minimum_ge_cube h.1 hq hOther) :
      32768 ≤ c.minimum)
  have hNum : ((3*c.ell*c.logCeiling : ℕ) : ℚ) ≤ 792 := by
    exact_mod_cast ((Nat.mul_le_mul (Nat.mul_le_mul_left 3 he) hb) :
      3*c.ell*c.logCeiling ≤ 792)
  exact (mul_le_mul hNum hM (quotientMass_nonneg _) (by norm_num)).trans_lt
    (show (792:ℚ)*32 < c.minimum by linarith only [hMin])

def shortFields : List (ℕ × ℕ) :=
  smallClassicalFields.filter (fun pf => decide (pf.1^pf.2 < 32))

def shortCellCheck (T : ClassicalFamily) (n : ℕ) : Prop :=
  (shortFields.all fun v => (fromField T n v).check) = true

instance (T : ClassicalFamily) (n : ℕ) : Decidable (shortCellCheck T n) := by
  unfold shortCellCheck
  infer_instance

theorem shortFields_card : shortFields.length = 17 := by decide +kernel

theorem shortFields_complete (c : ClassicalCase) (h : c.Valid) (hq : c.field < 32) :
    (c.prime,c.exponent) ∈ shortFields := by
  exact List.mem_filter.mpr ⟨smallClassicalFields_complete c h (by omega),
    decide_eq_true (h.2.2.2 ▸ hq)⟩

#print axioms ClassicalCase.firstScreen_of_other_ge32
#print axioms ClassicalCase.shortFields_card
#print axioms ClassicalCase.shortFields_complete

end ClassicalCase
end HS.AlmostSimple
