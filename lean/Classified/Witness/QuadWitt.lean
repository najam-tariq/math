module

public import Witness.QuadTriality

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}


def SingularBound (Q : QuadraticForm K E) (d : ℕ) :=
  ∀ W : Submodule K E, (∀ x∈W, Q x=0) → Nat.card W ≤ Nat.card K ^ d

theorem bound_change {D : Type} [AddCommGroup D] [Module K D] (R : QuadraticForm K D)
    (e : E ≃ₗ[K] D) (he : ∀ x, R (e x)=Q x) (h : SingularBound Q d) :
    SingularBound R d := by
  intro W hw
  let T := W.comap e.toLinearMap
  have ht := h T (fun x hx => (he x).symm.trans (hw _ hx))
  have j : T ≃ W := e.toEquiv.subtypeEquiv (fun _ => Iff.rfl)
  rwa [Nat.card_congr j] at ht

theorem bound_plane [Finite K] [Finite E] (hr : Regular Q) (h : SingularBound Q d) :
    SingularBound (plane Q) (d+1) := by
  intro W hw
  by_cases ht : ∀ x∈W, x=0
  · haveI : Subsingleton W := ⟨fun x y => Subtype.ext
      ((ht _ x.property).trans (ht _ y.property).symm)⟩
    rw [Nat.card_unique]
    exact Nat.one_le_pow _ _ Nat.card_pos
  push Not at ht
  obtain ⟨v,hv,hv0⟩ := ht
  obtain ⟨k,hk⟩ := transitive _ (plane_regular Q hr) (hw _ hv) hv0 (left_zero Q)
    (fun e => one_ne_zero (α:=K) (congrArg Prod.fst e))
  have hy (x : W) : (k.val x.val).2.1=0 := by
    rw [←left_pair Q,←hk,preserve,polar,hw _ (W.add_mem hv x.property),hw _ hv,hw _ x.property]
    simp
  let L : W →ₗ[K] E := {
    toFun x := (k.val x.val).2.2
    map_add' := by intros; simp
    map_smul' := by intros; simp }
  have hl : Nat.card (LinearMap.range L)≤Nat.card K^d := by
    apply h
    rintro _ ⟨x,rfl⟩
    have he := (k.property x.val).trans (hw _ x.property)
    rw [plane_eval,hy x,mul_zero,zero_add] at he
    exact he
  let j : W → K × LinearMap.range L := fun x => ((k.val x.val).1,L.rangeRestrict x)
  have hi : Function.Injective j := by
    intro x y he
    apply Subtype.ext
    apply k.val.injective
    exact Prod.ext (congrArg (fun t : K × LinearMap.range L => t.1) he)
      (Prod.ext ((hy x).trans (hy y).symm) (congrArg (fun t => t.2.val) he))
  have hc := Nat.card_le_card_of_injective j hi
  rw [Nat.card_prod] at hc
  rw [pow_succ']
  exact hc.trans (Nat.mul_le_mul_left _ hl)

theorem bound_form [Finite K] [Finite E] (ha : Q.Anisotropic) (d : ℕ) :
    SingularBound (form Q d) d := by
  induction d with
  | zero =>
    apply bound_change Q _ emptyBlock (empty_eval Q)
    intro W hw
    haveI : Subsingleton W := ⟨fun x y => Subtype.ext
      ((ha _ (hw _ x.property)).trans (ha _ (hw _ y.property)).symm)⟩
    rw [Nat.card_unique,pow_zero]
  | succ d ih =>
    apply bound_change _ _ (insertPair K E d) (insert_eval Q)
    exact bound_plane _ (form_regular _ (fun x hx _ => ha x hx) d) ih

theorem bound_rank [Finite K] [Finite E] (h : SingularBound Q d)
    (W : Submodule K E) (hw : ∀ x∈W, Q x=0) : Module.finrank K W≤d := by
  have he := h W hw
  rw [Module.natCard_eq_pow_finrank (K:=K)] at he
  by_contra! hn
  exact (Nat.pow_lt_pow_right (show 1<Nat.card K from Finite.one_lt_card_iff_nontrivial.mpr inferInstance) hn).not_ge he

#print axioms bound_form
#print axioms bound_rank

end
end HS.AlmostSimple.Quadratic
