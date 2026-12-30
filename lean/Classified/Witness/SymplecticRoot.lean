module

public import Witness.SymplecticRank

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.BinarySp
noncomputable section

variable {V : Type} [AddCommGroup V] [Module F V] (B : Form V)

private theorem same_image [Finite V] (g : sp B) (hs : Nat.card (space B g)≤2)
    {x y : V} (hx : g.val x≠x) (hy : g.val y≠y) : g.val x+x=g.val y+y := by
  have hu (v : V) (h : g.val v≠v) : g.val v+v ≠ 0 := fun e => h (same_of_sum e)
  let v : NZ (space B g) := ⟨⟨g.val x+x,x,rfl⟩,fun e => hu _ hx (congrArg Subtype.val e)⟩
  let w : NZ (space B g) := ⟨⟨g.val y+y,y,rfl⟩,fun e => hu _ hy (congrArg Subtype.val e)⟩
  have he : v=w := by
    by_contra hn
    have hcard : 1<Nat.card (NZ (space B g)) := Finite.one_lt_card_iff_nontrivial.mpr ⟨v,w,hn⟩
    rw [nz_card] at hcard
    omega
  exact congrArg (fun t : NZ (space B g) => t.val.val) he

theorem small_image [Finite V] (g : sp B) (hs : Nat.card (space B g)≤2) :
    ∃ v, g=tr B v := by
  by_cases he : g=1
  · exact ⟨0,he.trans (tr_zero B).symm⟩
  obtain ⟨x,hx⟩ : ∃ x, g.val x≠x := by
    by_contra! hn
    exact he (sp_ext B hn)
  let v := g.val x+x
  have hv : v≠0 := fun h => hx (same_of_sum h)
  have fixed (z) (hz : g.val z=z) : B.pair v z=0 := by
    have h := g.property x z
    rw [hz] at h
    rw [show v=g.val x+x from rfl,map_add,LinearMap.add_apply,h,twice]
  have moved (z) (hz : g.val z≠z) : g.val z=z+v := by
    rw [←show g.val z+z=v from same_image B g hs hz hx,add_left_comm,twice,add_zero]
  obtain ⟨y,hy⟩ := partner B hv
  have hmy : g.val y≠y := fun h => zero_ne_one ((fixed y h).symm.trans hy)
  refine ⟨v,sp_ext B ?_⟩
  intro z
  rw [tr_apply]
  by_cases hz : g.val z=z
  · rw [fixed z hz,zero_smul,add_zero,hz]
  have ho := g.property y z
  rw [moved z hz,moved y hmy] at ho
  simp only [map_add,LinearMap.add_apply,B.alt,sym B y v,hy,add_zero] at ho
  have h1 : B.pair v z=1 := by
    rcases bits (B.pair v z) with h0|h1
    · rw [h0,add_zero] at ho
      exfalso
      simp at ho
    · exact h1
  rw [h1,one_smul,moved z hz]

theorem root_image [Finite V] (hn : 64≤Nat.card V) (f : MulAut (sp B)) (x : V) :
    ∃ v, f (tr B x)=tr B v := by
  by_cases hx : x=0
  · exact ⟨0,by rw [hx,tr_zero,map_one]⟩
  exact small_image B _ (rank_bound B hn f ⟨x,hx⟩)

#print axioms root_image

end
end HS.AlmostSimple.BinarySp
