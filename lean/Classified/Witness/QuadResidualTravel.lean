module

public import Witness.QuadIncidence

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}


theorem change_trans {D : Type} [AddCommGroup D] [Module K D] (R : QuadraticForm K D)
    (e : E ≃ₗ[K] D) (he : ∀ x, R (e x)=Q x) (ht : TransNull Q) : TransNull R := by
  intro x y
  let j (z : Singular R) : Singular Q := ⟨e.symm z.val,by
    rw [←he,e.apply_symm_apply,z.property.1],e.symm.map_ne_zero_iff.mpr z.property.2⟩
  obtain ⟨g,hg⟩ := ht (j x) (j y)
  refine ⟨restriction (changeOrth Q R e he).toMonoidHom g,?_⟩
  change e (g.val.val (j x).val)=_
  rw [hg]; exact e.apply_symm_apply _

theorem form_nonempty (d : ℕ) : Nonempty (Singular (form Q (d+1))) := by
  let v := left K (Space K E d)
  have hv : v≠0 := fun e => one_ne_zero (α:=K) (congrArg Prod.fst e)
  exact ⟨⟨insertPair K E d v,(insert_eval Q v).trans (left_zero _),
    (insertPair K E d).map_ne_zero_iff.mpr hv⟩⟩

theorem residual_trans (ha : Q.Anisotropic) (d : ℕ) : TransNull (form Q (d+2)) :=
  change_trans _ _ (insertPair K E (d+1)) (insert_eval Q)
    (plane_trans _ (form_regular Q (fun x hx _ => ha x hx) _) (form_nonempty Q d))

variable [Finite K] [Finite E]

theorem residual_number (ha : Q.Anisotropic) (d : ℕ) :
    Nat.card (Singular (form Q (d+2)))=
      (Nat.card K^(d+2)-1)*(Nat.card K^(d+1+Module.finrank K E)+1) := by
  have ht := singular_card (form Q (d+2))
  rw [null_number Q ha,Module.natCard_eq_pow_finrank (K:=K) (V:=E),←pow_add] at ht
  exact Nat.add_right_cancel ht

omit [Finite K] in
theorem positive_rank (W : Submodule K E) (hne : W≠⊥) : 1≤Module.finrank K W := by
  haveI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hne
  have ht : 1<Nat.card W := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  rw [Module.natCard_eq_pow_finrank (K:=K)] at ht
  by_contra! hz
  rw [show Module.finrank K W=0 by omega,pow_zero] at ht
  omega

theorem incidence_rank {s : ℕ} (hd : 3≤d)
    (hb : SingularBound (plane Q) d)
    (hn : Nat.card (Singular Q)=(Nat.card K^(d-1)-1)*(Nat.card K^(d-2+s)+1))
    (W : Submodule K (PlaneSpace K E)) (hne : W≠⊥) (hw : ∀ x∈W, plane Q x=0)
    (hm : Nat.card K*Nat.card (Singular Q) ∣ (Nat.card W-1)*(Nat.card W-Nat.card K)) :
    Module.finrank K W=1 ∨ (d=4 ∧ s=0 ∧ Module.finrank K W=4) := by
  have hq : 1<Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hr := positive_rank W hne
  apply dimension_from_pairs hq hd hr (bound_rank _ hb W hw)
  let q := Nat.card K
  let r := Module.finrank K W
  have hz : q^r-q=q*(q^(r-1)-1) := by
    rw [Nat.mul_sub,mul_one,←pow_succ',Nat.sub_add_cancel hr]
  rw [hn,Module.natCard_eq_pow_finrank (K:=K) (V:=W),hz,mul_left_comm (q^r-1) q,
    Nat.mul_dvd_mul_iff_left Nat.card_pos] at hm
  exact hm

#print axioms incidence_rank
#print axioms residual_trans
#print axioms residual_number

end
end HS.AlmostSimple.Quadratic
