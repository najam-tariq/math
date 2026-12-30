module

public import Witness.PolarPlane

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

variable {x y r s : V}

theorem first_ne (h : B.pair x y=1) : x≠0 := by intro he; simp [he] at h

theorem common (hx : x≠0) (hy : y≠0) :
    ∃ z, B.pair z x≠0 ∧ B.pair y z≠0 := by
  obtain ⟨u,hu⟩ := partner B hx
  obtain ⟨v,hv⟩ := partner B hy
  by_cases h : B.pair y u=0
  · by_cases e : B.pair v x=0
    · exact ⟨u+v,by simp [e,skew B u x,hu],by simp [h,hv]⟩
    exact ⟨v,e,hv ▸ one_ne_zero⟩
  exact ⟨u,by simp [skew B u x,hu],h⟩

theorem move_in (H : Subgroup (sp B)) (ht : ∀ v a, tr B v a∈H)
    (hx : x≠0) (hy : y≠0) : ∃ g∈H, g.val x=y := by
  obtain ⟨z,hxz,hyz⟩ := common B hx hy
  exact ⟨tr B (y-z) (B.pair y z)⁻¹ * tr B (z-x) (B.pair z x)⁻¹,H.mul_mem (ht _ _) (ht _ _),
    by rw [act_mul,tr_eq B x z hxz,tr_eq B z y hyz]⟩

theorem frames_in (H : Subgroup (sp B)) (ht : ∀ v a, tr B v a∈H)
    (h : B.pair x y=1) (h' : B.pair r s=1) : ∃ g∈H, g.val x=r ∧ g.val y=s := by
  obtain ⟨g,hg,rfl⟩ := move_in B H ht (first_ne B h) (first_ne B h')
  let u := g.val x
  let v := g.val y
  have hh : B.pair u v=1 := (g.property x y).trans h
  change B.pair u s=1 at h'
  have fix (z : V) (hz : B.pair u z=1) (a : K) : (tr B (s-z) a).val u=u := by
    rw [tr_apply,skew B (s-z),map_sub,hz,h',sub_self,neg_zero,mul_zero,zero_smul,add_zero]
  by_cases hv : B.pair s v=0
  · have hz : B.pair s (v+u)≠0 := by simp [hv,skew B s u,h']
    have hx : B.pair u (v+u)=1 := by rw [map_add,hh,B.alt,add_zero]
    refine ⟨tr B (s-(v+u)) (B.pair s (v+u))⁻¹ * tr B u 1 * g,
      H.mul_mem (H.mul_mem (ht _ _) (ht _ _)) hg,?_,?_⟩
    · change (tr B _ _).val ((tr B u 1).val u)=u
      rw [tr_apply B u 1 u,B.alt,mul_zero,zero_smul,add_zero,fix _ hx]
    · change (tr B _ _).val ((tr B u 1).val v)=s
      rw [tr_apply B u 1 v,hh,one_mul,one_smul,tr_eq B _ _ hz]
  exact ⟨tr B (s-v) (B.pair s v)⁻¹*g,H.mul_mem (ht _ _) hg,fix _ hh _,tr_eq B v s hv⟩

theorem frame_move (h : B.pair x y=1) (h' : B.pair r s=1) :
    ∃ g : sp B, g.val x=r ∧ g.val y=s := by
  obtain ⟨g,_,he⟩ := frames_in B ⊤ (fun _ _ => Subgroup.mem_top _) h h'
  exact ⟨g,he⟩

abbrev Frames := {p : BinarySp.NZ V × V // B.pair p.1.val p.2=1}

theorem frames_card [Finite K] [Finite V] :
    Nat.card (Frames B)=(Nat.card V-1)*(Nat.card V/Nat.card K) := by
  have hc (v : BinarySp.NZ V) : Nat.card {w // B.pair v.val w=1}=Nat.card V/Nat.card K := by
    obtain ⟨t,ht⟩ := partner B v.property
    let e : LinearMap.ker (B.pair v.val) ≃ {w // B.pair v.val w=1} := {
      toFun w := ⟨w.val+t,by rw [map_add,LinearMap.mem_ker.mp w.property,ht,zero_add]⟩
      invFun w := ⟨w.val-t,by rw [LinearMap.mem_ker,map_sub,w.property,ht,sub_self]⟩
      left_inv w := Subtype.ext (add_sub_cancel_right _ _)
      right_inv w := Subtype.ext (sub_add_cancel _ _) }
    have htop : LinearMap.range (B.pair v.val)=⊤ := by
      apply top_unique
      intro a _
      exact ⟨a • t,by rw [map_smul,ht,smul_eq_mul,mul_one]⟩
    have he := card_linear (B.pair v.val)
    rw [htop,Nat.card_congr (Submodule.topEquiv (R:=K) (M:=K)).toEquiv] at he
    rw [←Nat.card_congr e,he,Nat.mul_div_cancel_left _ Nat.card_pos]
  exact (BinarySp.card_relation (fun v : BinarySp.NZ V => fun w => B.pair v.val w=1) _ hc).trans
    (by rw [BinarySp.nz_card])

#print axioms frame_move
#print axioms frames_card

end
end HS.AlmostSimple.Polar
