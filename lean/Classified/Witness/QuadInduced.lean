module

public import Witness.QuadConjugation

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


theorem follows_induced (h : TwoPairs Q) {F : MulAut (AxisGroup Q)}
    {L : PlaneSpace K E ≃+ PlaneSpace K E} {σ : K ≃+* K} {c : K}
    (hs : Similitude (plane Q) L σ c) (hf : Follows Q F L) :
    Induced (plane Q) F := by
  refine ⟨L,σ,c,hs,fun g => ?_⟩
  obtain ⟨k,hk⟩ := (show Function.Surjective (bar (plane Q)) from QuotientGroup.mk'_surjective _)
    (F (bar _ g))
  let t := simOmega _ hs g
  let z := t⁻¹*k
  have hz (x) (hx : plane Q x=0) : ∃ a : K, z.val.val x=a • x := by
    obtain ⟨v,rfl⟩ := L.surjective x
    rw [hs.2.2,mul_eq_zero,or_iff_right hs.1,σ.map_eq_zero_iff] at hx
    obtain ⟨a,ha⟩ := hf g k hk.symm v hx
    refine ⟨a,?_⟩
    change t.val.val.symm (k.val.val (L v))=_
    apply t.val.val.symm_apply_eq.mpr
    rw [map_smul,ha,show t.val.val (L v)=_ from sim_apply _ hs g v]
  obtain ⟨a,ha⟩ := line_kernel Q h z.val hz
  rw [←hk,eq_comm]
  exact QuotientGroup.eq.mpr (scalar_center _ ha)

theorem stable_induced [Finite K] (h : TwoPairs Q) (hr : Regular Q)
    (ht : TransNull (plane Q)) (hp : PreservesParameters Q h)
    (F : MulAut (AxisGroup Q)) (hm : (pointGroup Q h).map F.toMonoidHom=pointGroup Q h) :
    Induced (plane Q) F := by
  have hf : Stable Q h F := by
    intro a
    constructor
    · intro ha
      rw [←hm] at ha
      obtain ⟨b,hb,he⟩ := ha
      exact F.injective he ▸ hb
    intro ha
    rw [←hm]
    exact ⟨a,ha,rfl⟩
  obtain ⟨A,σ,c,hs,ha⟩ := hp F hm
  obtain ⟨L,hL,hl,hc⟩ := chart_extension Q h ht hf A hs ha
  exact follows_induced Q h hL (follow_axes Q ht (from_chart Q h hr hf hL hl hc))

#print axioms stable_induced

end
end HS.AlmostSimple.Quadratic
