module

public import Witness.UnitScaleOrbit

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

variable {n d q : ℕ} (W : Window K n d)
variable {α : Type} [MulAction (SU K n) α]


theorem spread [Finite K] (h : FieldSize K q) (hs : Scalable W.v)
    {x : α} {t : traceZero K} (ht : t∉centralFix W x) :
    ∃ y : centralFix W x → α, Function.Injective (fun i => centralFix W (y i)) ∧
      ∀ i, t∉centralFix W (y i) ∧ Nat.card (centralFix W (y i))=Nat.card (centralFix W x) := by
  let M := centralFix W x
  let R : M → RealPart K := fun i => ratio (Multiplicative.ofAdd (t+i.val)) (Multiplicative.ofAdd t)
  have ht0 : t.val≠0 := fun e => ht ((show t=0 from Subtype.ext e).symm ▸ M.zero_mem)
  have he (i : M) : dil (R i) t=t+i.val := Subtype.ext (div_mul_cancel₀ _ ht0)
  have hh (i : M) : t+i.val ∉ M := fun e => ht ((M.add_mem_cancel_right i.property).mp e)

  have hn (i : M) : (R i).val≠0 := by
    intro e
    apply hh i
    have hz : dil (R i) t=0 := Subtype.ext (by rw [dil_val,e,zero_mul]; rfl)
    rw [←he,hz]
    exact M.zero_mem
  choose y hy hc using (fun i => scale_point W h hs x (R i) (hn i))
  refine ⟨y,distinct_stabilizers M t ht R he _ hy hc,fun i => ⟨?_,hc i⟩⟩
  rw [hy,he]
  exact hh i

theorem orbit_lower [Finite K] [Finite α] (h : FieldSize K q) (hs : Scalable W.v)
    {x : α} {t : traceZero K} (ht : t∉centralFix W x) : q^(d+1) ≤ Nat.card α := by
  obtain ⟨y,hi,hy⟩ := spread W h hs ht
  let M := centralFix W x
  let N := Nat.card M
  letI := Fintype.ofFinite M
  let f : (Σ i, layer W (y i)) → α := fun r => r.2.val
  have hf : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ he
    have hab : a.val=b.val := he
    have hij : i=j := hi ((same_fix W a.property).symm.trans
      ((congrArg (centralFix W) hab).trans (same_fix W b.property)))
    subst j
    rw [show a=b from Subtype.ext hab]
  have hc := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sigma] at hc
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α:=M))
  refine le_trans ?_ (Nat.mul_le_mul_right _ hc)
  rw [Finset.sum_mul]
  have hh (i : M) : q^(d+1) ≤ Nat.card (layer W (y i))*Nat.card M := by
    exact (layer_mass W h (hy i).1).trans_eq (by rw [(hy i).2])
  exact le_trans (by rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card,
    mul_comm]) (Finset.sum_le_sum (fun i _ => hh i))

#print axioms orbit_lower

end
end HS.AlmostSimple.Hermitian
