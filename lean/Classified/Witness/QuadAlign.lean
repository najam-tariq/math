module

public import Witness.QuadLineImage
public import Witness.QuadRankResult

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

theorem move_fixed (P : Subgroup (Omega Q)) (k : Omega Q) (v : E) :
    k.val.val v∈fixedSpace Q (P.map (MulAut.conj k).toMonoidHom) ↔ v∈fixedSpace Q P := by
  constructor
  · intro h a ha
    have ht := h _ (show k*a*k⁻¹∈P.map (MulAut.conj k).toMonoidHom from ⟨a,ha,rfl⟩)
    change k.val.val (a.val.val (k.val.val.symm (k.val.val v)))=k.val.val v at ht
    rwa [LinearEquiv.symm_apply_apply,k.val.val.injective.eq_iff] at ht
  intro h
  rintro _ ⟨a,ha,rfl⟩
  change k.val.val (a.val.val (k.val.val.symm (k.val.val v)))=k.val.val v
  rw [LinearEquiv.symm_apply_apply,h a ha]

theorem move_bar (P : Subgroup (Omega Q)) (k : Omega Q) :
    (P.map (MulAut.conj k).toMonoidHom).map (bar Q)=
      (P.map (bar Q)).map (MulAut.conj (bar Q k)).toMonoidHom := by
  rw [Subgroup.map_map,Subgroup.map_map]
  congr 1

theorem align_left (ht : TransNull (plane Q))
    (P : Subgroup (Omega (plane Q))) (W : Submodule K (PlaneSpace K E))
    (hw : ∀ v, v∈W ↔ v∈fixedSpace (plane Q) P ∧ plane Q v=0)
    (hr : Module.finrank K W=1) :
    ∃ k : Omega (plane Q), AtLeft Q (P.map (MulAut.conj k).toMonoidHom) := by
  obtain ⟨x,hx,hs⟩ := finrank_eq_one_iff'.mp hr
  let y : Singular (plane Q) := ⟨x.val,((hw _).mp x.property).2,fun e => hx (Subtype.ext e)⟩
  obtain ⟨k,hk⟩ := ht y ⟨left K E,left_zero Q,fun e => one_ne_zero (α:=K) (congrArg Prod.fst e)⟩
  change k.val.val x.val=left K E at hk
  refine ⟨k,fun v => ?_⟩
  obtain ⟨u,rfl⟩ := k.val.val.surjective v
  rw [move_fixed,k.val.property,←hw,←hk]
  constructor
  · intro hu
    obtain ⟨c,hc⟩ := hs ⟨u,hu⟩
    exact ⟨c,by rw [←map_smul,show c • x.val=u from congrArg Subtype.val hc]⟩
  rintro ⟨c,hc⟩
  rw [←map_smul,k.val.val.injective.eq_iff] at hc
  rw [hc]
  exact W.smul_mem c x.property

#print axioms align_left
#print axioms move_bar

end
end HS.AlmostSimple.Quadratic
