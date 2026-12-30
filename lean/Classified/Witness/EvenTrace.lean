module

public import Witness.EvenCollision

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

open BinarySp (NZ nz_card)
variable {v u : V} {α : Type} [MulAction (sp B) α] {c : K}

def traceBlock (a : Moving B v c α) (u : V) (x : perp B v u) : Blocks B v c α :=
  block B v c (transport B (perp_tr B x) a)

theorem trace_hit (a : Moving B v c α) (x y : perp B v u) :
    traceBlock B a u x=traceBlock B a u y ↔ Hit B a.val v u x y :=
  block_eq B v c _ _

theorem fiber_two {X Y : Type} [Finite X] [Finite Y] (g : X → Y)
    (h : ∀ x y z, g x=g y → g x=g z → y≠x → z≠x → y=z) :
    Nat.card X ≤ Nat.card Y*2 := by
  classical
  letI := Fintype.ofFinite Y
  have hb (b : Y) : Nat.card {x // g x=b} ≤ 2 := by
    cases isEmpty_or_nonempty {x // g x=b} with
    | inl he => simp
    | inr he =>
      obtain ⟨x⟩ := he
      let f : {x // g x=b} → Bool := fun y => decide (y=x)
      have hi : Function.Injective f := by
        intro y z hz
        by_cases hy : y=x
        · simp [f,hy] at hz
          exact hy.trans hz.symm
        by_cases hr : z=x
        · simp [f,hr,hy] at hz
        exact Subtype.ext (h x.val y.val z.val (x.property.trans y.property.symm)
          (x.property.trans z.property.symm) (fun e => hy (Subtype.ext e)) (fun e => hr (Subtype.ext e)))
      exact (Nat.card_le_card_of_injective _ hi).trans_eq (by rw [Nat.card_eq_fintype_card]; decide)
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv g).symm,Nat.card_sigma,
    Nat.card_eq_fintype_card (α:=Y)]
  exact (Finset.sum_le_sum (fun b _ => hb b)).trans_eq (by simp)

variable [Finite K] [Finite V] [CharP K 2]

theorem flat_count (a : Moving B v c α) (u : V) (hq : 4≤Nat.card K) :
    3*Nat.card {x : NZ (perp B v u) // Flat B a.val v u x.val} ≤ Nat.card (perp B v u)-1 := by
  let T := {x : NZ (perp B v u) // Flat B a.val v u x.val}
  let f : Kˣ × T → NZ (perp B v u) := fun z =>
    ⟨z.1.val • z.2.val.val,smul_ne_zero z.1.ne_zero z.2.val.property⟩
  have hi : Function.Injective f := by
    rintro ⟨b,x⟩ ⟨d,y⟩ he
    have h : b.val • x.val.val=d.val • y.val.val := congrArg Subtype.val he
    have hy : (d.val⁻¹*b.val) • x.val.val=y.val.val := by
      rw [mul_smul,h,inv_smul_smul₀ d.ne_zero]
    have ht := flat_unique B a.property x.property
      (b:=d.val⁻¹*b.val) (by rw [hy]; exact y.property)
    have hd : d=b := Units.ext ((inv_mul_eq_one₀ d.ne_zero).mp ht)
    rw [ht,one_smul] at hy
    exact Prod.ext hd.symm (Subtype.ext (Subtype.ext hy))
  have hh := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_prod,Nat.card_units,nz_card] at hh
  exact (Nat.mul_le_mul_right _ (by omega : 3 ≤ Nat.card K-1)).trans hh

omit [Finite V] in
theorem hit_unique (a : Moving B v c α) (h : B.pair v u=1) (hs : Shifts B a.val v u)
    {x y z : perp B v u} (hx : x≠0) (hn : ¬ Flat B a.val v u x)
    (hy : Hit B a.val v u x y) (hz : Hit B a.val v u x z) (hy' : y≠x) (hz' : z≠x) : y=z := by
  obtain ⟨s,_,rfl,h1⟩ := collision B h hs hx hn hy' hy
  obtain ⟨t,_,rfl,h2⟩ := collision B h hs hx hn hz' hz
  have hn' : 1+s≠0 := by
    intro he
    have h0 : s=1 := add_left_cancel (he.trans (CharTwo.add_self_eq_zero (1:K)).symm)
    exact hy' (by rw [h0,one_smul])
  have hm := flat_unique B a.property h1 (b:=(1+t)/(1+s))
    (by rw [smul_smul,div_mul_cancel₀ _ hn']; exact h2)
  rw [div_eq_iff hn',one_mul,add_right_inj] at hm
  rw [hm]

#print axioms flat_count
#print axioms hit_unique

end
end HS.AlmostSimple.Polar
