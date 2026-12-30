module

public import Witness.EvenRoots
public import Witness.PolarOrbitAction

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

variable [CharP K 2] {v u : V} {α : Type} [MulAction (sp B) α]

def Shifts (a : α) (v u : V) : Prop :=
  ∀ z : perp B v u, ∃ t : K, shear B v z.val • a=tr B v t • a

def Hit (a : α) (v u : V) (x y : perp B v u) : Prop :=
  ∃ t, tr B x.val 1 • a = tr B v t • (tr B y.val 1 • a)

def Bad (a : α) (v u : V) (x : perp B v u) : Prop :=
  ∃ t, tr B x.val 1 • a=tr B v t • a

omit [CharP K 2] in
theorem perp_tr (x : perp B v u) : (tr B x.val 1).val v=v :=
  (tr_mem B x 1).1

theorem shear_read {a : α} (hs : Shifts B a v u) {x y : perp B v u}
    (h : Hit B a v u x y) (z : perp B v u) (hy : B.pair y.val z.val=0) :
    shear B v ((tr B x.val 1).val z.val) • a=shear B v z.val • a := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨r,hr⟩ := hs z
  let X := tr B x.val 1
  let Y := tr B y.val 1
  let S := shear B v z.val
  have hX : X.val v=v := perp_tr B x
  have hY : Y.val v=v := perp_tr B y
  have hS : S.val v=v := shear_fix B (perp_left B z)
  have hYZ : Y.val z.val=z.val := by simp [Y,tr_apply,hy]
  have hc : Y*S=S*Y := by
    have he := shear_conj B Y v z.val
    rw [hY,hYZ,mul_inv_eq_iff_eq_mul] at he
    exact he
  have hcc : tr B v t*tr B v r=tr B v r*tr B v t := by rw [←tr_add,←tr_add,add_comm]
  have he : S • (X • a)=X • (S • a) := by
    change X • a=tr B v t • (Y • a) at ht
    change S • a=tr B v r • a at hr
    rw [hr,←mul_smul X,(vec_fix_comm B hX r).eq,mul_smul,ht,←mul_smul S,
      (vec_fix_comm B hS t).eq,mul_smul,←mul_smul S,←hc,mul_smul,hr,
      ←mul_smul Y,(vec_fix_comm B hY r).eq,mul_smul,←mul_smul (tr B v t),hcc,mul_smul]
  have hk := shear_conj B X v z.val
  rw [hX] at hk
  rw [←hk,mul_smul,mul_smul,show X⁻¹=X from ev_inv B x.val _,he,←mul_smul,
    show X*X=1 from ev_twice B x.val _,one_smul]

theorem hit_test {a : α} (hs : Shifts B a v u) {x y : perp B v u}
    (h : Hit B a v u x y) (z : perp B v u) (hy : B.pair y.val z.val=0) :
    shear B v (B.pair x.val z.val • x.val) • a=tr B v (B.pair x.val z.val ^ 2) • a := by
  let t := B.pair x.val z.val
  have hh := shear_read B hs h z hy
  rw [tr_apply,one_mul] at hh
  have hm := shear_mul B (perp_left B z) (show B.pair v (t • x.val)=0 by
    rw [map_smul,perp_left B x,smul_zero])
  rw [map_smul,evsym B z.val,smul_eq_mul,show t*B.pair x.val z.val=t^2 from (pow_two _).symm] at hm
  apply MulAction.injective (shear B v z.val)
  dsimp only
  rw [←mul_smul,hm,mul_smul,hh,←mul_smul (shear B v z.val),
    (vec_fix_comm B (shear_fix B (perp_left B z)) _).eq,mul_smul]

#print axioms hit_test
end
end HS.AlmostSimple.Polar
