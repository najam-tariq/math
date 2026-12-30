module

public import Witness.QuadInduced

@[expose] public section

open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000


theorem sim_after {L : E ≃+ E} {σ : K ≃+* K} {c : K}
    (hs : Similitude Q L σ c) (k : orth Q) :
    Similitude Q (L.trans k.val.toAddEquiv) σ c := by
  refine ⟨hs.1,fun t x => ?_,fun x => ?_⟩
  · change k.val (L (t • x))=σ t • k.val (L x)
    rw [hs.2.1,map_smul]
  exact (k.property _).trans (hs.2.2 _)

theorem by_inner {L : E ≃+ E} {σ : K ≃+* K} {c : K}
    (hs : Similitude Q L σ c) (k g : Omega Q) :
    simOmega Q (sim_after Q hs k.val) g=k*simOmega Q hs g*k⁻¹ := by
  apply Subtype.ext
  apply ortho_ext
  intro x
  rfl

theorem remove_inner (F : MulAut (project (orth Q))) (a : project (orth Q))
    (h : Induced Q (F.trans (MulAut.conj a))) : Induced Q F := by
  obtain ⟨k,hk⟩ := (show Function.Surjective (bar Q) from QuotientGroup.mk'_surjective _) a
  obtain ⟨L,σ,c,hs,he⟩ := h
  refine ⟨_,_,_,sim_after Q hs (k⁻¹).val,fun g => ?_⟩
  have ht : a*F (bar Q g)*a⁻¹=bar Q (simOmega Q hs g) := he g
  calc
    F (bar Q g) = a⁻¹ * (a * F (bar Q g) * a⁻¹) * a := by group
    _ = a⁻¹ * (bar Q (simOmega Q hs g)) * a := by rw [ht]
    _ = (bar Q) ((k⁻¹) * simOmega Q hs g * k) := by
      rw [map_mul, map_mul, map_inv, hk]
    _ = (bar Q) (simOmega Q (sim_after Q hs (k⁻¹).val) g) := by
      rw [by_inner Q hs (k⁻¹) g, map_mul, map_mul, map_inv]
      simp only [hk]
      rw [← hk]
      simp

theorem class_induced [Finite K] (h : TwoPairs Q) (hr : Regular Q)
    (ht : TransNull (plane Q)) (hp : PreservesParameters Q h)
    (F : MulAut (AxisGroup Q))
    (ha : ∃ a, ((pointGroup Q h).map F.toMonoidHom).map (MulAut.conj a).toMonoidHom=pointGroup Q h) :
    Induced (plane Q) F := by
  obtain ⟨a,ha⟩ := ha
  rw [Subgroup.map_map] at ha
  exact remove_inner _ F a (stable_induced Q h hr ht hp _ ha)

#print axioms class_induced

end
end HS.AlmostSimple.Quadratic
