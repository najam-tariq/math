module

public import Witness.PolarCentralizer

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

variable {v : V} {p : ℕ} [CharP K p]

omit [CharP K p] in
theorem comm_lift (hp : Odd p) (g h : sp B) (hh : h^p=1)
    (hc : Commute (proj B g) (proj B h)) : Commute g h := by
  have he : proj B (g*h*g⁻¹)=proj B h := by
    rw [map_mul,map_mul,map_inv,hc.eq,mul_inv_cancel_right]
  have he' := proj_unique B hp (g:=g*h*g⁻¹) (by rw [conj_pow,hh,mul_one,mul_inv_cancel]) hh he
  exact mul_inv_eq_iff_eq_mul.mp he'

theorem central_root (hp : Odd p) (h2 : (2:K)≠0) (hv : v≠0) (x : P B)
    (hc : ∀ g∈radical B v, Commute x (proj B g)) :
    ∃ a, x=root B v a := by
  obtain ⟨g,rfl⟩ := (show Function.Surjective (proj B) from QuotientGroup.mk'_surjective _) x
  have ht : tr B v 1∈radical B v := ⟨0,by simp,1,by rw [shear_trivial,mul_one]⟩
  have hh := conj_tr B g v 1
  rw [(comm_lift B hp g _ (tr_char B p _ _) (hc _ ht)).eq,mul_inv_cancel_right] at hh
  obtain ⟨a,_,ha⟩ := tr_vector B one_ne_zero (g.val.map_ne_zero_iff.mpr hv) hh.symm
  have hs : a^2=1 := by
    rw [ha,tr_scale,mul_one] at hh
    exact tr_inj B hv hh.symm
  let g' := dilation B a hs * g
  have hg' : g'.val v=v := by
    change a • g.val v=v
    rw [ha,←mul_smul,←pow_two,hs,one_smul]
  have hz : proj B g'=proj B g := by
    change proj B (dilation B a hs*g)=_
    rw [map_mul,show proj B (dilation B a hs)=1 from
      (QuotientGroup.eq_one_iff _).mpr (dilation_center B a hs),one_mul]
  have hfix (w : V) (hw : B.pair v w=0) : g'.val w=w := by
    have ht : shear B v w∈radical B v := ⟨w,hw,0,by rw [tr_zero,one_mul]⟩
    have he := comm_lift B hp g' (shear B v w) (shear_char B p hw) (by rw [hz]; exact hc _ ht)
    have hconj := shear_conj B g' v w
    rw [he.eq,mul_inv_cancel_right,hg'] at hconj
    have hu := (g'.property v w).trans hw
    rw [hg'] at hu
    exact shear_inj B hv h2 hu hw hconj.symm
  obtain ⟨b,hb⟩ := fixed_perp B hv hfix
  exact ⟨b,hz.symm.trans (congrArg (proj B) hb)⟩

omit [CharP K p] in
theorem fixed_vector [Finite V] [Fact p.Prime]
    (hd : p ∣ Nat.card V) (S : Sylow p (sp B)) : ∃ x : V, x≠0 ∧ ∀ g∈S, g.val x=x := by
  letI : MulAction S V := {
    smul := fun g x => g.val.val x
    one_smul := fun _ => rfl
    mul_smul := fun _ _ _ => rfl }
  have hfix : (0:V) ∈ MulAction.fixedPoints S V := by
    intro g
    exact map_zero g.val.val
  obtain ⟨x,hx,hne⟩ := S.isPGroup'.exists_fixed_point_of_prime_dvd_card_of_fixed_point V hd hfix
  exact ⟨x,Ne.symm hne,fun g hg => hx ⟨g,hg⟩⟩

#print axioms central_root
#print axioms fixed_vector

end
end HS.AlmostSimple.Polar
