module

public import Witness.UnitLabels

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

variable {n d q : ℕ} (W : Window K n d)
variable {α : Type} [MulAction (SU K n) α]


theorem act_eq {x : α} {a b : traceZero K}
    (he : transvection W.null a • x=transvection W.null b • x) :
    QuotientAddGroup.mk' (centralFix W x) a=QuotientAddGroup.mk' (centralFix W x) b := by
  apply QuotientAddGroup.eq.mpr
  change transvection W.null (-a+b) • x=x
  rw [tr_add,mul_smul,←he,←mul_smul,←tr_add,neg_add_cancel]
  exact (centralFix W x).zero_mem

theorem label_eq {x : α} {a b : Vec K d} {g k : SU K n}
    (hg : step W.v (W.L a) g) (hk : step W.v (W.L b) k) (he : g • x=k • x) :
    QuotientAddGroup.mk' (labels W x) a=QuotientAddGroup.mk' (labels W x) b := by
  apply QuotientAddGroup.eq.mpr
  have hh : step W.v (W.L (-a)) g⁻¹ := by rw [map_neg]; exact hg.neg W.null (W.perp _)
  exact ⟨_,step_join W hh hk,by rw [mul_smul,←he,inv_smul_smul]⟩

theorem layer_lower [Finite K] [Finite α] (h : FieldSize K q) (x : α) :
    Nat.card (Vec K d ⧸ labels W x)*Nat.card (traceZero K ⧸ centralFix W x) ≤
      Nat.card (layer W x) := by
  choose a ha using QuotientAddGroup.mk'_surjective (labels W x)
  choose b hb using QuotientAddGroup.mk'_surjective (centralFix W x)
  choose g hg using (fun i => show ∃ g, step W.v (W.L (a i)) g by
    obtain ⟨g,_,hg⟩ := shear_exists h (show pair W.v W.v=0 from W.null) (W.perp (a i))
    exact ⟨_,hg⟩)
  let f := fun i j => g i*transvection W.null (b j)
  have hstep (i j) : step W.v (W.L (a i)) (f i j) := by
    simpa only [add_zero] using (hg i).mul (tr_step W.null (b j)) W.null (W.perp _) (right_zero _)
  let j : (Vec K d ⧸ labels W x) × (traceZero K ⧸ centralFix W x) → layer W x :=
    fun r => ⟨f r.1 r.2 • x,_,_,hstep _ _,rfl⟩
  rw [←Nat.card_prod]
  apply Nat.card_le_card_of_injective j
  rintro ⟨i,t⟩ ⟨l,r⟩ e
  have he : f i t • x=f l r • x := congrArg Subtype.val e
  have he' := label_eq W (hstep i t) (hstep l r) he
  rw [ha,ha] at he'
  subst l
  unfold f at he
  rw [mul_smul,mul_smul] at he
  have hr := act_eq W (MulAction.injective _ he)
  rw [hb,hb] at hr
  exact Prod.ext rfl hr

#print axioms layer_lower

end
end HS.AlmostSimple.Hermitian
