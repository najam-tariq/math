module

public import Witness.QuadAffine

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


theorem axis_null (g : Omega (plane Q)) : plane Q (axis Q g)=0 :=
  (g.val.property _).trans (left_zero Q)

theorem axis_ne (g : Omega (plane Q)) : axis Q g≠0 :=
  g.val.val.map_ne_zero_iff.mpr (fun e => one_ne_zero (α:=K) (congrArg Prod.fst e))

theorem to_chart (g : Omega (plane Q)) (hg : (axis Q g).2.1≠0) :
    ∃ t, axis Q g=(axis Q g).2.1 • partnerVec Q t := by
  let b := (axis Q g).2.1
  have he := unique_partner Q (b⁻¹ • axis Q g)
    (by rw [QuadraticMap.map_smul,axis_null,smul_zero]) (by rw [left_pair]; exact inv_mul_cancel₀ hg)
  exact ⟨_,(smul_inv_smul₀ hg (axis Q g)).symm.trans (congrArg (b • ·) he)⟩

def ChartMatch (F : MulAut (AxisGroup Q)) (L : PlaneSpace K E ≃+ PlaneSpace K E) :=
  (∀ x, ∃ g k : Omega (plane Q), Match Q F g k ∧ axis Q g=partnerVec Q x ∧
    ∃ b : K, b≠0 ∧ axis Q k=b • L (partnerVec Q x)) ∧
  (∀ t, ∃ x, L (partnerVec Q x)=partnerVec Q t)

variable [Finite K] {F : MulAut (AxisGroup Q)}

theorem chart_extension (h : TwoPairs Q) (ht : TransNull (plane Q)) (hf : Stable Q h F)
    (A : E ≃+ E) {σ : K ≃+* K} {c : K} (hs : Similitude Q A σ c)
    (ha : ∀ x, F (tr Q h x)=tr Q h (A x)) :
    ∃ L : PlaneSpace K E ≃+ PlaneSpace K E, Similitude (plane Q) L σ c ∧
      (∀ v, (L v).2.1=σ v.2.1) ∧ ChartMatch Q F L := by
  obtain ⟨i,hi⟩ := ht ⟨left K E,left_zero _,fun e => one_ne_zero (α:=K) (congrArg Prod.fst e)⟩
    ⟨right K E,right_zero _,fun e => one_ne_zero (α:=K) (congrArg (fun v => v.2.1) e)⟩
  change axis Q i=right K E at hi
  obtain ⟨j,hj⟩ := (show Function.Surjective (bar (plane Q)) from QuotientGroup.mk'_surjective _)
    (F (bar _ i))
  have hij : Match Q F i j := hj.symm
  have hn : (axis Q j).2.1≠0 := fun e =>
    one_ne_zero (α:=K) (by rw [←match_height Q h hf hij,hi] at e; exact e)
  obtain ⟨z,hz⟩ := to_chart Q j hn
  obtain ⟨L,hL,hv,hl⟩ := extend_parameters Q hs z
  refine ⟨L,hL,hl,fun x => ?_,fun t => ?_⟩
  · let t (y : E) := translation Q h (Multiplicative.ofAdd y)
    refine ⟨t x*i,t (A x)*j,match_mul Q (show Match Q F (t x) (t (A x)) from ha x) hij,
      ?_,_,hn,?_⟩
    · change (push Q x).val (axis Q i)=_
      rw [hi,push_right]
    change (push Q (A x)).val (axis Q j)=_
    conv_lhs => rw [hz,map_smul,shift_partner,add_comm (A x)]
    rw [hv]
  obtain ⟨x,hx⟩ := A.surjective (t-z)
  exact ⟨x,by rw [hv,hx,add_sub_cancel]⟩

#print axioms chart_extension

end
end HS.AlmostSimple.Quadratic
