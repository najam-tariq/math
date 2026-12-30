module

public import Witness.SymplecticBinary

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.BinarySp
noncomputable section

variable {V : Type} [AddCommGroup V] [Module F V] (B : Form V)

theorem split_one {u v : V} (hu : u≠0) (hn : u≠v) :
    ∃ z, B.pair u z=1 ∧ B.pair v z=0 := by
  obtain ⟨x,hx⟩ := partner B hu
  rcases bits (B.pair v x) with h0|h1
  · exact ⟨x,hx,h0⟩
  obtain ⟨y,hy⟩ := partner B (show u+v≠0 from fun h => hn (same_of_sum h))
  rw [map_add,LinearMap.add_apply] at hy
  rcases bits (B.pair u y) with h2|h2
  · rw [h2,zero_add] at hy
    exact ⟨x+y,by rw [map_add,hx,h2,add_zero],by rw [map_add,h1,hy,twice]⟩
  · rw [h2,add_eq_left] at hy
    exact ⟨y,h2,hy⟩

theorem common {u v p : V} (hu : u≠0) (hv : v≠0) (hu' : u≠p) (hv' : v≠p) :
    ∃ z, B.pair u z=1 ∧ B.pair v z=1 ∧ B.pair p z=0 := by
  obtain ⟨x,hx,hp⟩ := split_one B hu hu'
  obtain ⟨y,hy,hp'⟩ := split_one B hv hv'
  rcases bits (B.pair u y) with h|h
  · rcases bits (B.pair v x) with h'|h'
    · exact ⟨x+y,by rw [map_add,hx,h,add_zero],by rw [map_add,h',hy,zero_add],
        by rw [map_add,hp,hp',zero_add]⟩
    · exact ⟨x,hx,h',hp⟩
  · exact ⟨y,h,hy,hp'⟩

theorem move_direct {x y : V} (h : B.pair x y=1) : (tr B (x+y)).val x=y := by
  rw [tr_apply,map_add,LinearMap.add_apply,B.alt,sym B y x,h,zero_add,one_smul,←add_assoc,
    twice,zero_add]

theorem move_fix {x y p : V} (hx : x≠0) (hy : y≠0) (hx' : x≠p) (hy' : y≠p)
    (hx0 : B.pair p x=0) (hy0 : B.pair p y=0) :
    ∃ g : sp B, g.val p=p ∧ g.val x=y := by
  obtain ⟨z,hxz,hyz,hpz⟩ := common B hx hy hx' hy'
  refine ⟨tr B (z+y)*tr B (x+z),?_,?_⟩
  · rw [act_mul,tr_apply B p (x+z),sym B (x+z),map_add (B.pair p),hx0,hpz,zero_add,zero_smul,
      add_zero,tr_apply,sym B (z+y),map_add,hpz,hy0,zero_add,zero_smul,add_zero]
  · rw [act_mul,move_direct B hxz,move_direct B ((sym B z y).trans hyz)]

theorem move {x y : V} (hx : x≠0) (hy : y≠0) :
    ∃ g : sp B, g.val x=y := by
  obtain ⟨g,_,hg⟩ := move_fix B hx hy hx hy (by simp) (by simp)
  exact ⟨g,hg⟩

theorem move_pair {x y u v : V} (hx : x≠0) (hy : y≠0) (hxy : y≠x) (h1 : B.pair x y=0)
    (hu : u≠0) (hv : v≠0) (huv : v≠u) (h2 : B.pair u v=0) :
    ∃ g : sp B, g.val x=u ∧ g.val y=v := by
  obtain ⟨g,rfl⟩ := move B hx hu
  obtain ⟨h,h1',h2'⟩ := move_fix B (g.val.map_ne_zero_iff.mpr hy) hv
    (g.val.injective.ne hxy) huv ((g.property x y).trans h1) h2
  exact ⟨h*g,h1',h2'⟩

#print axioms move
#print axioms move_pair

end
end HS.AlmostSimple.BinarySp
