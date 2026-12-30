module

public import Witness.SymplecticDegree

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.BinarySp
noncomputable section

variable {V : Type} [AddCommGroup V] [Module F V] (B : Form V)

variable {x y : V}

theorem first_ne (h : B.pair x y=1) : x≠0 := by
  intro hx
  simp [hx] at h

variable {x y r s : V}

private theorem move_in (H : Subgroup (sp B)) (ht : ∀ x, tr B x∈H)
    (hx : x≠0) (hy : y≠0) : ∃ g∈H, g.val x=y := by
  obtain ⟨z,hxz,hyz,_⟩ := common B hx hy hx hy
  exact ⟨tr B (z+y)*tr B (x+z),H.mul_mem (ht _) (ht _),
    by rw [act_mul,move_direct B hxz,move_direct B ((sym B z y).trans hyz)]⟩

theorem frames_in (H : Subgroup (sp B)) (ht : ∀ x, tr B x∈H)
    (h : B.pair x y=1) (h' : B.pair r s=1) : ∃ g∈H, g.val x=r ∧ g.val y=s := by
  obtain ⟨g,hg,rfl⟩ := move_in B H ht (first_ne B h) (first_ne B h')
  have hh := (g.property x y).trans h
  let u := g.val x
  let v := g.val y
  change B.pair u v=1 at hh
  change B.pair u s=1 at h'
  have fix (z : V) (hz : B.pair u z=1) : (tr B (z+s)).val u=u := by
    rw [tr_apply,sym B (z+s),map_add,hz,h',twice,zero_smul,add_zero]
  rcases bits (B.pair v s) with hv|hv
  · have hz : B.pair (v+u) s=1 := by rw [map_add,LinearMap.add_apply,hv,h',zero_add]
    have hx : B.pair u (v+u)=1 := by rw [map_add,hh,B.alt,add_zero]
    refine ⟨tr B (v+u+s)*tr B u*g,H.mul_mem (H.mul_mem (ht _) (ht _)) hg,?_,?_⟩
    · change (tr B (v+u+s)).val ((tr B u).val u)=u
      rw [tr_apply B u u,B.alt,zero_smul,add_zero,fix _ hx]
    · change (tr B (v+u+s)).val ((tr B u).val v)=s
      rw [tr_apply B v u,hh,one_smul,move_direct B hz]
  · exact ⟨tr B (v+s)*g,H.mul_mem (ht _) hg,fix _ hh,move_direct B hv⟩

theorem frame_move {r s : V} (h : B.pair x y=1) (h' : B.pair r s=1) :
    ∃ g : sp B, g.val x=r ∧ g.val y=s := by
  obtain ⟨g,_,he⟩ := frames_in B ⊤ (fun _ => Subgroup.mem_top _) h h'
  exact ⟨g,he⟩

abbrev Frames := {p : NZ V × V // B.pair p.1.val p.2=1}

theorem frames_card [Finite V] : Nat.card (Frames B)=(Nat.card V-1)*(Nat.card V/2) := by
  have hc (v : NZ V) : Nat.card {w // B.pair v.val w=1}=Nat.card V/2 := by
    obtain ⟨t,ht⟩ := partner B v.property
    let e : LinearMap.ker (B.pair v.val) ≃ {w // B.pair v.val w=1} := {
      toFun w := ⟨w.val+t,by rw [map_add,LinearMap.mem_ker.mp w.property,ht,zero_add]⟩
      invFun w := ⟨w.val+t,by rw [LinearMap.mem_ker,map_add,w.property,ht,twice]⟩
      left_inv w := Subtype.ext (by dsimp; rw [add_assoc,twice,add_zero])
      right_inv w := Subtype.ext (by dsimp; rw [add_assoc,twice,add_zero]) }
    exact (Nat.card_congr e).symm.trans (perp_card B v.property)
  exact (card_relation (fun v : NZ V => fun w => B.pair v.val w=1) _ hc).trans (by rw [nz_card])

theorem perp_exact [Finite V] (h : B.pair x y=1) :
    Nat.card V=4*Nat.card (perp B x y) := by
  let L := (B.pair x).prod (B.pair y)
  have ht : LinearMap.range L = ⊤ := by
    apply top_unique
    rintro ⟨a,b⟩ _
    refine ⟨a • y+b • x,?_⟩
    simp [L,LinearMap.prod_apply,map_add,h,sym B y x,B.alt]
  have he := card_linear L
  rw [ht,Nat.card_congr (Submodule.topEquiv (R:=F) (M:=F × F)).toEquiv,Nat.card_prod,
    Nat.card_zmod] at he
  exact he

#print axioms frame_move
#print axioms frames_card
#print axioms perp_exact

end
end HS.AlmostSimple.BinarySp
