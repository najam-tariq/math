module

public import Witness.UnitLayer

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

variable {n d : ℕ} [CharP K 2] (W : Window K n d)
variable {α : Type} [MulAction (SU K n) α]

theorem transfer_held {x y : α} {a : Vec K d}
    (ha : held W x a) (hy : y∈layer W x) : held W y a := by
  obtain ⟨g,hg,he⟩ := ha
  obtain ⟨b,k,hk,rfl⟩ := hy
  have hh := step_join W (step_join W hk hg) (step_back W hk)
  rw [add_comm b,add_assoc,twice_zero,add_zero] at hh
  exact ⟨_,hh,by rw [mul_smul,inv_smul_smul,mul_smul,he]⟩

theorem moved_layer {x y : α} (hx : toggle W.null • x≠x) (hy : y∈layer W x) :
    toggle W.null • y≠y := by
  obtain ⟨b,k,hk,rfl⟩ := hy
  obtain ⟨t,ht⟩ := hk
  have hkv : Matrix.mulVec k.val W.v=W.v := by
    have he : pair (W.L b) W.v=0 := by rw [←flip,W.perp,star_zero]
    simp [ht,he,show pair W.v W.v=0 from W.null]
  have hc : k*toggle W.null=toggle W.null*k := by
    unfold toggle
    rw [←mul_inv_eq_iff_eq_mul]
    exact tr_scale W.null k 1 (by rw [one_smul,hkv]) _ _ (by simp [norm])
  rw [←mul_smul,←hc,mul_smul]
  exact (MulAction.injective _).ne hx

theorem apart (h : FieldSize K 2) {x y : α} (hx : toggle W.null • x≠x)
    {a b : Vec K d} (ha : held W x a) (hb : held W y b) (he : cross a b=1) :
    Disjoint (layer W x) (layer W y) := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  exact one_ne_zero (he.symm.trans (held_ortho W h (moved_layer W hx hz)
    (transfer_held W ha hz) (transfer_held W hb hz')))

theorem layer_three [Finite K] [Finite α] (h : FieldSize K 2) {x y z : α}
    (hx : toggle W.null • x≠x) (hy : toggle W.null • y≠y) (hz : toggle W.null • z≠z)
    {a b c : Vec K d} (ha : held W x a) (hb : held W y b) (hc : held W z c)
    (hab : cross a b=1) (hac : cross a c=1) (hbc : cross b c=1) :
    3*2^(d+1)≤Nat.card α := by
  have h1 := apart W h hx ha hb hab
  have h2 := apart W h hx ha hc hac
  have h3 := apart W h hy hb hc hbc
  have he := Set.ncard_le_card (layer W x ∪ layer W y ∪ layer W z)
  rw [Set.ncard_union_eq (Set.disjoint_union_left.mpr ⟨h2,h3⟩),Set.ncard_union_eq h1,
    ←Nat.card_coe_set_eq,←Nat.card_coe_set_eq,←Nat.card_coe_set_eq] at he
  have := layer_min W h hx
  have := layer_min W h hy
  have := layer_min W h hz
  omega

#print axioms layer_three

end
end HS.AlmostSimple.Hermitian
