module

public import Witness.QuadSmallFix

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

include h hs in
theorem binary_order : Nat.card (orth Q)=2*(Nat.card K+1) := by
  letI : Nontrivial E := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [hs]; exact one_lt_pow₀ (Finite.one_lt_card_iff_nontrivial.mpr inferInstance) (by decide))
  obtain ⟨x,hx⟩ := exists_ne (0:E)
  let f : orth Q → level Q x := fun g => ⟨g.val x,g.property x⟩
  rw [mul_comm,←level_card Q h hs hx,←two_fix Q h hs hx]
  apply BinarySp.card_fibers f
  intro y
  obtain ⟨g,hg⟩ : ∃ g : orth Q, g.val x=y.val := by
    by_cases e : x=y.val
    · exact ⟨1,e⟩
    exact ⟨_,reflect_diff Q h (Eq.symm y.property) e⟩
  let j : fixAt Q x → {k // f k=y} := fun k => ⟨g*k.val,Subtype.ext (by
    change (g*k.val).val x=y.val; rw [act_mul,k.property,hg])⟩
  have hi : Function.Injective j := by
    intro a b he
    exact Subtype.ext (mul_left_cancel (congrArg (fun z : {k // f k=y} => z.val) he :
      g*a.val=g*b.val))
  have hsur : Function.Surjective j := by
    rintro ⟨k,hk⟩
    have he : k.val x=y.val := congrArg Subtype.val hk
    have ht : (g⁻¹*k).val x=x := by rw [act_mul,he]; exact inverse_at _ hg
    exact ⟨⟨_,ht⟩,Subtype.ext (mul_inv_cancel_left g k)⟩
  exact (Nat.card_congr (Equiv.ofBijective j ⟨hi,hsur⟩)).symm

include h in
theorem unary_order (hs : Nat.card E=Nat.card K) (h2 : (2:K)≠0) : Nat.card (orth Q)=2 := by
  letI : Nontrivial E := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [hs]; exact Finite.one_lt_card_iff_nontrivial.mpr inferInstance)
  obtain ⟨x,hx⟩ := exists_ne (0:E)
  have he := ((Nat.bijective_iff_injective_and_card (fun c : K => c • x)).mpr
    ⟨smul_left_injective K hx,hs.symm⟩).2
  let r : orth Q := ⟨LinearEquiv.neg K,fun y => Q.map_neg y⟩
  have hr : r≠1 := by
    intro e
    have h0 : -x=x := congrArg (fun g : orth Q => g.val x) e
    exact smul_ne_zero h2 hx (by rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp h0)
  apply (Nat.card_eq_two_iff' (1:orth Q)).mpr
  refine ⟨r,hr,fun g hg => ?_⟩
  obtain ⟨a,ha⟩ := he (g.val x)
  have hh := g.property x
  try dsimp only at ha
  rw [←ha,Q.map_smul,smul_eq_mul] at hh
  have hv : a^2=1 := by
    rw [pow_two]
    exact mul_right_cancel₀ (show Q x≠0 from fun e => hx (h _ e)) (hh.trans (one_mul _).symm)
  rcases sq_eq_one_iff.mp hv with ha'|ha'
  · apply (hg _).elim
    apply ortho_ext Q
    intro y
    obtain ⟨b,rfl⟩ := he y
    change g.val (b • x)=b • x
    rw [map_smul,←ha,ha',one_smul]
  apply ortho_ext Q
  intro y
  obtain ⟨b,rfl⟩ := he y
  change g.val (b • x)= -(b • x)
  rw [map_smul,←ha,ha',neg_one_smul,smul_neg]

#print axioms binary_order
#print axioms unary_order

end
end HS.AlmostSimple.Quadratic
