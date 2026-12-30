module

public import Witness.QuadMirror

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

abbrev fixAt (v : E) := {g : orth Q // g.val v=v}

include h hs in
theorem two_fix (hv : v≠0) : Nat.card (fixAt Q v)=2 := by
  have hq : 1<Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  letI : Nontrivial (perp Q v) := Finite.one_lt_card_iff_nontrivial.mp (by rw [perp_count Q h hs hv]; exact hq)
  obtain ⟨w,hw⟩ := exists_ne (0 : perp Q v)
  have hw0 : w.val≠0 := fun e => hw (Subtype.ext e)
  have hwQ : Q w.val≠0 := fun e => hw0 (h _ e)
  have hperp : polar Q v w.val=0 := w.property
  let R : fixAt Q v := ⟨reflect Q hwQ,by rw [reflect_apply,polar_comm,hperp,mul_zero,zero_smul,sub_zero]⟩
  have hn : R.val≠1 := by
    obtain ⟨z,hz⟩ := no_radical Q h hs hw0
    intro he
    have hh : (reflect Q hwQ).val z=z := congrArg (fun g : orth Q => g.val z) he
    rw [reflect_apply,sub_eq_self] at hh
    exact smul_ne_zero (mul_ne_zero (inv_ne_zero hwQ) hz) hw0 hh
  let f : Bool → fixAt Q v := fun b => if b then R else ⟨1,rfl⟩
  have hf : Function.Injective f := by
    intro i j he
    have h1 := congrArg (fun z : fixAt Q v => z.val) he
    cases i <;> cases j <;> first | rfl | exact (hn h1).elim | exact (hn h1.symm).elim
  have hf' : Function.Surjective f := by
    rintro ⟨g,hg⟩
    by_cases he : g=1
    · exact ⟨false,Subtype.ext he.symm⟩
    exact ⟨true,Subtype.ext (global_mirror Q h hs hv hwQ hperp g hg he).symm⟩
  rw [←Nat.card_congr (Equiv.ofBijective f ⟨hf,hf'⟩),Nat.card_eq_fintype_card]
  decide

#print axioms two_fix

end
end HS.AlmostSimple.Quadratic
