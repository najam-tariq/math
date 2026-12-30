module

public import Witness.QuadPrimary

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}


section
variable {G A : Type} [Group G] [CommGroup A] (f : A →* G)

theorem central_range (p : ℕ) (hp : ∀ x, (f x)^p=1)
    (hu : ∀ {a b : G}, a^p=1 → b^p=1 → centralProjection G a=centralProjection G b → a=b)
    (hc : ∀ g : G, (∀ x, Commute g (f x)) → ∃ y, g*(f y)⁻¹∈Subgroup.center G) :
    Subgroup.centralizer ((centralProjection G).comp f).range=((centralProjection G).comp f).range := by
  let j := (centralProjection G).comp f
  apply le_antisymm
  · intro a ha
    obtain ⟨g,rfl⟩ := (show Function.Surjective (centralProjection G) from
      QuotientGroup.mk'_surjective _) a
    obtain ⟨y,hy⟩ := hc g (fun x => by
      have ht := Subgroup.mem_centralizer_iff.mp ha (j x) ⟨x,rfl⟩
      change centralProjection G (f x)*_= _*centralProjection G (f x) at ht
      rw [commute_iff_eq,←mul_inv_eq_iff_eq_mul]
      apply hu _ (hp x)
      · rw [map_mul,map_mul,map_inv,←ht,mul_inv_cancel_right]
      rw [conj_pow,hp,mul_one,mul_inv_cancel])
    have he : centralProjection G (g*(f y)⁻¹)=1 := (QuotientGroup.eq_one_iff _).mpr hy
    rw [map_mul,map_inv,mul_inv_eq_one] at he
    exact ⟨y,he.symm⟩
  rintro _ ⟨x,rfl⟩
  apply Subgroup.mem_centralizer_iff.mpr
  rintro _ ⟨y,rfl⟩
  rw [←map_mul,←map_mul,mul_comm x y]
end

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

variable (h : TwoPairs Q) (p : ℕ) [Fact p.Prime] [CharP K p]

include p in
theorem point_self_central :
    Subgroup.centralizer (pointGroup Q h)=pointGroup Q h := by
  apply central_range (translation Q h) p (translation_pow Q h p) (primary_equal Q h p)
  intro g hg
  obtain ⟨c,_,x,hx⟩ := comm_push_scalar Q h (g:=g.val) (fun y =>
    congrArg Subtype.val (hg (Multiplicative.ofAdd y)).eq)
  refine ⟨Multiplicative.ofAdd x,scalar_center _ (c:=c) (fun v => ?_)⟩
  rw [Subgroup.coe_mul,act_mul,hx]
  exact congrArg (c • ·) ((push Q x).val.apply_symm_apply v)

theorem point_card : Nat.card (pointGroup Q h)=Nat.card E := by
  exact Nat.card_congr ((MonoidHom.ofInjective (point_injective Q h)).symm.toEquiv.trans
    Multiplicative.toAdd)

#print axioms point_self_central
#print axioms point_card

end
end HS.AlmostSimple.Quadratic
