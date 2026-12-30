module

public import Witness.UnitCentral
public import Witness.PolarPlane

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

def orth (v : Vec K n) : Submodule K (Vec K n) :=
  LinearMap.ker (show Vec K n →ₗ[K] K from
    { toFun := pair v
      map_add' := right_add v
      map_smul' := fun r x => right_smul v x r })

theorem orth_size [Finite K] (hv : v≠0) : Nat.card (orth v)=Nat.card K^(n-1) := by
  obtain ⟨u,hu⟩ := partner hv
  let L : Vec K n →ₗ[K] K :=
    { toFun := pair v
      map_add' := right_add v
      map_smul' := fun r x => right_smul v x r }
  have ht : LinearMap.range L=⊤ :=
    top_unique (fun a _ => ⟨a • u,by change pair v _=a; rw [right_smul,hu,mul_one]⟩)
  have he := Polar.card_linear L
  have hn : n≠0 := by rintro rfl; exact hv (Subsingleton.elim _ _)
  rw [ht,Nat.card_congr (Submodule.topEquiv (R:=K) (M:=K)).toEquiv,Nat.card_fun,Nat.card_fin] at he
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α:=K))
  rw [←pow_succ',Nat.sub_add_cancel (by omega)]
  exact he.symm

theorem fixed_subspace [Finite K] [Fact p.Prime] (S : Sylow p (SU K n))
    (W : Submodule K (Vec K n)) (hd : p ∣ Nat.card W)
    (hs : ∀ g∈S, ∀ x∈W, g.val *ᵥ x∈W) :
    ∃ x∈W, x≠0 ∧ ∀ g∈S, g.val *ᵥ x=x := by
  letI : MulAction S W := {
    smul := fun g x => ⟨g.val.val *ᵥ x.val,hs _ g.property _ x.property⟩
    one_smul := fun x => Subtype.ext (act_one x.val)
    mul_smul := fun g k x => Subtype.ext (act_mul g.val k.val x.val) }
  have hz : (0:W)∈MulAction.fixedPoints S W := fun g => Subtype.ext (mulVec_zero g.val.val)
  obtain ⟨x,hx,he⟩ := S.isPGroup'.exists_fixed_point_of_prime_dvd_card_of_fixed_point W hd hz
  exact ⟨x.val,x.property,fun e => he (Subtype.ext e.symm),
    fun g hg => congrArg Subtype.val (hx ⟨g,hg⟩)⟩

#print axioms fixed_subspace

end
end HS.AlmostSimple.Hermitian
