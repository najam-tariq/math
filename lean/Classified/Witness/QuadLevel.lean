module

public import Witness.QuadKernel

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}


open BinarySp (NZ nz_card)
variable [Finite K] [Finite E] (h : Q.Anisotropic) (hs : Nat.card E=Nat.card K^2)

omit [Finite K] [Finite E] in
theorem moved_fiber (y : level Q v) (hy : v≠y.val) :
    Nat.card {x : NZ E // orbitMap Q h v x=y}=Nat.card Kˣ := by
  have hd : v-y.val≠0 := sub_ne_zero.mpr hy
  let j : Kˣ → {x : NZ E // orbitMap Q h v x=y} := fun b =>
    ⟨⟨b.val • (v-y.val),smul_ne_zero b.ne_zero hd⟩,Subtype.ext (by
      unfold orbitMap
      dsimp only
      rw [reflect_scale Q _ b.ne_zero (fun e => hd (h _ e))]
      exact reflect_diff Q h (Eq.symm y.property) hy)⟩
  have hi : Function.Injective j := by
    intro a b he
    exact Units.ext (smul_left_injective K hd
      (congrArg (fun z : {x : NZ E // orbitMap Q h v x=y} => z.val.val) he))
  have hsur : Function.Surjective j := by
    rintro ⟨x,hx⟩
    have he : (orbitMap Q h v x).val=y.val := congrArg Subtype.val hx
    unfold orbitMap at he
    try dsimp only at he
    rw [reflect_apply] at he
    let t := (Q x.val)⁻¹*polar Q x.val v
    have hh : t • x.val=v-y.val := by rw [←he,sub_sub_cancel]
    have ht : t≠0 := by
      intro e
      exact hd (hh.symm.trans (by rw [e,zero_smul]))
    exact ⟨Units.mk0 t⁻¹ (inv_ne_zero ht),Subtype.ext (Subtype.ext
      (by change t⁻¹ • (v-y.val)=x.val; rw [←hh,inv_smul_smul₀ ht]))⟩
  exact (Nat.card_congr (Equiv.ofBijective j ⟨hi,hsur⟩)).symm

omit [Finite K] [Finite E] in
theorem fixed_fiber (v : E) :
    Nat.card {x : NZ E // orbitMap Q h v x=⟨v,rfl⟩}=Nat.card (NZ (perp Q v)) := by
  apply Nat.card_congr
  exact {
    toFun := fun x => ⟨⟨x.val.val,(orbit_fixed Q h v x.val).mp
      (congrArg Subtype.val x.property)⟩,fun e => x.val.property (congrArg Subtype.val e)⟩
    invFun := fun y => ⟨⟨y.val.val,fun e => y.property (Subtype.ext e)⟩,
      Subtype.ext ((orbit_fixed Q h v _).mpr y.val.property)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

include h hs in
theorem level_card (hv : v≠0) : Nat.card (level Q v)=Nat.card K+1 := by
  have he : Nat.card (NZ E)=Nat.card (level Q v)*(Nat.card K-1) := by
    apply BinarySp.card_fibers (orbitMap Q h v)
    intro y
    by_cases hy : v=y.val
    · rw [show y=⟨v,rfl⟩ from Subtype.ext hy.symm,fixed_fiber,nz_card,perp_count Q h hs hv]
    rw [moved_fiber Q h y hy,Nat.card_units]
  rw [nz_card,hs] at he
  have hk : 1<Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  apply Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hk)
  rw [←he,Nat.mul_sub,mul_one,add_mul,one_mul,pow_two]
  omega

#print axioms level_card

end
end HS.AlmostSimple.Quadratic
