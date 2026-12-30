module

public import Witness.PolarFrames

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

variable {x y : V}

def stabilizer (x y : V) : Subgroup (sp B) where
  carrier := {g | g.val x=x ∧ g.val y=y}
  one_mem' := ⟨rfl,rfl⟩
  mul_mem' {g h} hg hh := ⟨by rw [act_mul,hh.1,hg.1],by rw [act_mul,hh.2,hg.2]⟩
  inv_mem' {g} hg := by
    have he (z) (h : g.val z=z) : (g⁻¹).val z=z := (congrArg (g⁻¹).val h).symm.trans (act_inv B _ _)
    exact ⟨he x hg.1,he y hg.2⟩

def restrictVec (g : stabilizer B x y) (v : perp B x y) : perp B x y :=
  ⟨g.val.val v.val,by
    change (B.pair x (g.val.val v.val),B.pair y (g.val.val v.val))=(0,0)
    have he := g.val.property x v.val
    have he' := g.val.property y v.val
    rw [g.property.1,perp_left B v] at he
    rw [g.property.2,perp_right B v] at he'
    rw [he,he']⟩

def restrictHom (h : B.pair x y=1) : stabilizer B x y →* sp (residual B h) where
  toFun g := ⟨{
    toFun := restrictVec B g
    invFun := restrictVec B g⁻¹
    left_inv v := Subtype.ext (act_inv B g.val v.val)
    right_inv v := Subtype.ext (inv_act B g.val v.val)
    map_add' v w := Subtype.ext (map_add g.val.val v.val w.val)
    map_smul' c v := Subtype.ext (map_smul g.val.val c v.val) },
    fun v w => g.val.property v.val w.val⟩
  map_one' := sp_ext _ (fun _ => Subtype.ext rfl)
  map_mul' _ _ := sp_ext _ (fun _ => Subtype.ext rfl)

theorem restrict_injective (h : B.pair x y=1) : Function.Injective (restrictHom B h) := by
  intro g k he
  apply Subtype.ext
  apply sp_ext B
  intro t
  let r := t+B.pair y t • x-B.pair x t • y
  have hr : r∈perp B x y := by
    change (B.pair x r,B.pair y r)=(0,0)
    simp [r,map_add,h,skew B y x,B.alt]
  have hh := congrArg (fun f : sp (residual B h) => (f.val ⟨r,hr⟩).val) he
  change g.val.val r=k.val.val r at hh
  simpa only [r,map_sub,sub_left_inj,map_add,map_smul,g.property.1,g.property.2,k.property.1,k.property.2,
    add_left_inj] using hh

theorem frame_count [Finite K] [Finite V] (h : B.pair x y=1) :
    Nat.card (sp B)=(Nat.card V-1)*(Nat.card V/Nat.card K)*Nat.card (stabilizer B x y) := by
  let F : sp B → Frames B := fun g =>
    ⟨(⟨g.val x,g.val.map_ne_zero_iff.mpr (first_ne B h)⟩,g.val y),(g.property x y).trans h⟩
  rw [←frames_card B]
  apply BinarySp.card_fibers F
  intro z
  obtain ⟨g,hg,hy⟩ := frame_move B h z.property
  let P := {k // F k=z}
  let f : stabilizer B x y → P := fun k =>
    ⟨g*k.val,Subtype.ext (Prod.ext (Subtype.ext (by
      change g.val (k.val.val x)=_
      rw [k.property.1,hg])) (by
      change g.val (k.val.val y)=_
      rw [k.property.2,hy]))⟩
  have hi : Function.Injective f := by
    intro a b he
    exact Subtype.ext (mul_left_cancel (congrArg Subtype.val he : g*a.val=g*b.val))
  have hs : Function.Surjective f := by
    rintro ⟨k,hk⟩
    have h1 : k.val x=z.val.1.val := congrArg (fun w : Frames B => w.val.1.val) hk
    have h2 : k.val y=z.val.2 := congrArg (fun w : Frames B => w.val.2) hk
    have hm : g⁻¹*k∈stabilizer B x y := by
      exact ⟨by rw [act_mul,h1,←hg,act_inv],by rw [act_mul,h2,←hy,act_inv]⟩
    exact ⟨⟨_,hm⟩,Subtype.ext (mul_inv_cancel_left g k)⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).symm

#print axioms restrict_injective
#print axioms frame_count

end
end HS.AlmostSimple.Polar
