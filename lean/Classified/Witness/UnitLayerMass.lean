module

public import Witness.UnitLayerCount

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

variable {n d q : ℕ} (W : Window K n d)
variable {α : Type} [MulAction (SU K n) α]


theorem layer_mass [Finite K] [Finite α] (h : FieldSize K q) {x : α}
    {t : traceZero K} (ht : t∉centralFix W x) :
    q^(d+1) ≤ Nat.card (layer W x)*Nat.card (centralFix W x) := by
  have he := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (labels W x)
  rw [Nat.card_fun,Nat.card_fin,h.card,←pow_mul,mul_comm 2,pow_mul,pow_two] at he
  have hq := h.two
  have hi : q^d ≤ Nat.card (Vec K d ⧸ labels W x) :=
    Nat.le_of_mul_le_mul_right (he.trans_le (Nat.mul_le_mul_left _ (labels_bound W h ht)))
      (by positivity)
  refine le_trans ?_ (Nat.mul_le_mul_right _ (layer_lower W h x))
  rw [mul_assoc,←AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup,trace_card h,pow_succ]
  exact Nat.mul_le_mul_right _ hi

theorem same_fix {x y : α} (hy : y∈layer W x) : centralFix W y=centralFix W x := by
  obtain ⟨z,g,hg,rfl⟩ := hy
  ext t
  change transvection _ _ • (g • x)=g • x ↔ transvection _ _ • x=x
  rw [←mul_smul,←(hg.comm W.null (W.perp _) t).eq,mul_smul,(MulAction.injective g).eq_iff]

#print axioms layer_mass

end
end HS.AlmostSimple.Hermitian
