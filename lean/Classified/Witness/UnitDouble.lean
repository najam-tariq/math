module

public import Witness.UnitZone

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

variable {n d q : ℕ} (W : Window K n d)
variable {α : Type} [MulAction (SU K n) α]


theorem zone_bound [Finite K] [Finite α] (h : FieldSize K q) (hd : 0<d) (hb : Breaker W)
    {x : α} {t : traceZero K} (ht : t∉centralFix W x) :
    2*q^(d+1) ≤ Nat.card (zone W x)*Nat.card (centralFix W x) := by
  by_cases he : ∃ a∈labels W x, a≠0
  · obtain ⟨a,ha,hn⟩ := he
    obtain ⟨y,hy,hy'⟩ := split_zone W hb ht ha hn
    have hh := layer_mass W h (x:=y) (t:=t) (by rw [hy]; exact ht)
    rw [hy] at hh
    have hu := Set.ncard_le_ncard (Set.union_subset (zone_sub W (x:=x) rfl) (zone_sub W hy))
    rw [Set.ncard_union_eq hy',←Nat.card_coe_set_eq,←Nat.card_coe_set_eq,←Nat.card_coe_set_eq] at hu
    rw [two_mul]
    exact (Nat.add_le_add (layer_mass W h ht) hh).trans (by rw [←Nat.add_mul]; exact Nat.mul_le_mul_right _ hu)

  have hl : labels W x=⊥ := bot_unique (fun a ha => AddSubgroup.mem_bot.mpr
    (Classical.byContradiction fun e => he ⟨a,ha,e⟩))
  have hh := layer_lower W h x
  rw [hl,Nat.card_congr QuotientAddGroup.quotientBot.toEquiv,Nat.card_fun,Nat.card_fin,h.card,
    ←pow_mul,mul_comm 2,pow_mul,pow_two] at hh
  have hu := Set.ncard_le_ncard (zone_sub W (x:=x) rfl)
  rw [←Nat.card_coe_set_eq,←Nat.card_coe_set_eq] at hu
  refine le_trans ?_ (Nat.mul_le_mul_right _ (hh.trans hu))
  rw [mul_assoc,←AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup,trace_card h,pow_succ,
    ←mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (h.two.trans (Nat.le_self_pow hd.ne' _)))

theorem double_lower [Finite K] [Finite α] (h : FieldSize K q) (hd : 0<d) (hb : Breaker W) (hs : Scalable W.v)
    {x : α} {t : traceZero K} (ht : t∉centralFix W x) : 2*q^(d+1) ≤ Nat.card α := by
  obtain ⟨y,hi,hy⟩ := spread W h hs ht
  let M := centralFix W x
  letI := Fintype.ofFinite M
  let f : (Σ i, zone W (y i)) → α := fun r => r.2.val
  have hf : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ he
    have hab : a.val=b.val := he
    have hij : i=j := hi ((show centralFix W a.val=centralFix W (y i) from a.property).symm.trans
      ((congrArg (centralFix W) hab).trans (show centralFix W b.val=centralFix W (y j) from b.property)))
    subst j
    rw [show a=b from Subtype.ext hab]
  have hc := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sigma] at hc
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α:=M))
  refine le_trans ?_ (Nat.mul_le_mul_right _ hc)
  rw [Finset.sum_mul]
  have hh (i : M) : 2*q^(d+1) ≤ Nat.card (zone W (y i))*Nat.card M := by
    exact (zone_bound W h hd hb (hy i).1).trans_eq (by rw [(hy i).2])
  exact le_trans (by rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card,
    mul_comm]) (Finset.sum_le_sum (fun i _ => hh i))


#print axioms double_lower

end
end HS.AlmostSimple.Hermitian
