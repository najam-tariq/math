module

public import Witness.UnitDistinct

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n d q : ℕ} (W : Window K n d)
variable {α : Type} [MulAction (SU K n) α]


def Scalable {n : ℕ} (v : Vec K n) : Prop :=
  ∀ b : K, b≠0 → ∃ g : SU K n, g.val *ᵥ v=b • v

theorem scale_point [Finite K] (h : FieldSize K q) (hs : Scalable W.v) (x : α)
    (r : RealPart K) (hr : r.val≠0) :
    ∃ y : α, (∀ b, b∈centralFix W y ↔ dil r b∈centralFix W x) ∧
      Nat.card (centralFix W y)=Nat.card (centralFix W x) := by
  obtain ⟨c,hc⟩ := fixed_norm h (show star r.val=r.val from r.property) hr
  obtain ⟨g,hg⟩ := hs c (fun e => hr (hc.symm.trans ((norm_zero c).mpr e)))
  let y := g⁻¹ • x
  have he (b) : b∈centralFix W y ↔ dil r b∈centralFix W x := by
    have ht := tr_scale W.null g c hg b (dil r b) (by rw [dil_val,hc,mul_comm])
    change transvection _ _ • (g⁻¹ • x)=g⁻¹ • x ↔ transvection _ _ • x=x
    rw [eq_inv_smul_iff,←SemigroupAction.mul_smul,←SemigroupAction.mul_smul,ht]
  refine ⟨y,he,?_⟩
  let f : centralFix W y → centralFix W x := fun b => ⟨dil r b.val,(he _).mp b.property⟩
  apply Nat.card_congr
  refine Equiv.ofBijective f ⟨fun _ _ e => Subtype.ext (dil_inj r hr (congrArg Subtype.val e)),?_⟩
  intro a
  obtain ⟨b,hb⟩ := ((Nat.bijective_iff_injective_and_card (dil r)).mpr ⟨dil_inj r hr,rfl⟩).2 a.val
  exact ⟨⟨b,(he _).mpr (hb.symm ▸ a.property)⟩,Subtype.ext hb⟩

#print axioms scale_point

end
end HS.AlmostSimple.Hermitian
