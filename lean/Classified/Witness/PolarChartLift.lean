module

public import Witness.PolarChart

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

variable [Finite V] {v : V}

theorem extend_chart (hv : v≠0) (F : V → V)
    (hm : ∀ x, B.pair v x=1 → B.pair v (F x)=1)
    (he : ∀ x y, B.pair v x=1 → B.pair v y=1 → B.pair (F x) (F y)=B.pair x y) :
    ∃ g : sp B, g.val v=v ∧ ∀ x, B.pair v x=1 → g.val x=F x := by
  obtain ⟨u,hu⟩ := partner B hv
  let t := fun x => 1-B.pair v x
  let z := fun x => x+t x • u
  have hz (x) : B.pair v (z x)=1 := by
    unfold z t
    rw [map_add,map_smul,hu,smul_eq_mul,mul_one,add_sub_cancel]
  let G := fun x => F (z x)-t x • F u
  have hg (x) (hx : B.pair v x=1) : G x=F x := by simp [G,z,t,hx]
  have hp (x y) : B.pair (G x) (G y)=B.pair x y := by
    unfold G
    simp only [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
      he _ _ (hz x) (hz y),he _ _ hu (hz y),he _ _ (hz x) hu,B.alt]
    simp only [z,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,B.alt]
    ring
  have hi : Function.Injective G := by
    intro x y h
    exact chart_ext B hv (fun w _ => by rw [←hp x w,←hp y w,h])
  have hb := (Nat.bijective_iff_injective_and_card G).mpr ⟨hi,rfl⟩
  have ext (a b : V) (h : ∀ y, B.pair a (G y)=B.pair b (G y)) : a=b := by
    apply chart_ext B hv
    intro y _
    obtain ⟨w,rfl⟩ := hb.2 y
    exact h w
  have ha (x y) : G (x+y)=G x+G y :=
    ext _ _ fun w => by rw [hp,map_add,LinearMap.add_apply,map_add,LinearMap.add_apply,hp,hp]
  have hs (c : K) (x : V) : G (c • x)=c • G x :=
    ext _ _ fun w => by rw [hp,map_smul,LinearMap.smul_apply,map_smul,LinearMap.smul_apply,hp]
  let g : sp B := ⟨{ Equiv.ofBijective G hb with map_add' := ha, map_smul' := hs },hp⟩
  refine ⟨g,ext (G v) v (fun y => ?_),hg⟩
  rw [hp]
  unfold G
  rw [map_sub,map_smul,hm _ (hz _),hm _ hu,smul_eq_mul,mul_one]
  unfold t
  ring

#print axioms extend_chart

end
end HS.AlmostSimple.Polar
