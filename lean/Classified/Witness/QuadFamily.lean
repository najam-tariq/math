module

public import Witness.QuadFlatStab

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000


theorem flat_family (ht : TransNull Q) (e : Singular Q) (F : MulAut (project (orth Q)))
    (W : Submodule K E) (hw : ∀ x∈W, Q x=0) (hc : Compatible Q F e.val W) :
    ∃ B : Singular Q → Submodule K E, (∀ x, Nat.card (B x)=Nat.card W) ∧
      (∀ x, ∀ v∈B x, Q v=0) ∧
      ∀ (g k : Omega Q), F (bar Q g)=bar Q k →
        ∀ (x y : Singular Q), g.val.val x.val=y.val → ∀ v, v∈B x ↔ k.val.val v∈B y := by
  choose i hi using ht e
  have hs : Function.Surjective (bar Q) := QuotientGroup.mk'_surjective _
  choose j hj using fun x => hs (F (bar Q (i x)))
  let B (x : Singular Q) := W.comap (j x).val.val.symm.toLinearMap
  have he (x : Singular Q) (v : E) : v∈B x ↔ (j x).val.val.symm v∈W := Iff.rfl
  have step (g k : Omega Q) (h : F (bar Q g)=bar Q k) (x y : Singular Q)
      (hx : g.val.val x.val=y.val) (v) (hv : v∈B x) : k.val.val v∈B y := by
    have hh : F (bar Q ((i y)⁻¹*g*i x))=bar Q ((j y)⁻¹*k*j x) := by
      simp only [map_mul,map_inv,h,hj]
    have ht' : ((i y)⁻¹*g*i x).val.val e.val=e.val := by
      change (i y).val.val.symm (g.val.val ((i x).val.val e.val))=_
      rw [hi,hx]
      exact (i y).val.val.symm_apply_eq.mpr (hi y).symm
    have hz := hc _ _ hh ht' _ ((he x v).mp hv)
    change (j y).val.val.symm (k.val.val ((j x).val.val ((j x).val.val.symm v)))∈W at hz
    rw [LinearEquiv.apply_symm_apply] at hz
    exact hz
  refine ⟨B,fun x => Nat.card_congr ((j x).val.val.symm.toEquiv.subtypeEquiv (he x)),?_,?_⟩
  · intro x v hv
    exact (((j x).val⁻¹).property v).symm.trans (hw _ hv)
  intro g k h x y hx v
  refine ⟨step g k h x y hx v,fun hv => ?_⟩
  have hh : F (bar Q g⁻¹)=bar Q k⁻¹ := by rw [map_inv,map_inv,map_inv,h]
  have hz := step g⁻¹ k⁻¹ hh y x (inverse_at _ hx) _ hv
  change k.val.val.symm (k.val.val v)∈B x at hz
  rwa [LinearEquiv.symm_apply_apply] at hz

#print axioms flat_family

end
end HS.AlmostSimple.Quadratic
