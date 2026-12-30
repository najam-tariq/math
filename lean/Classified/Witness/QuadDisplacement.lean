module

public import Witness.QuadRecognition

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}


theorem push_distance (x : E) (v : PlaneSpace K E) :
    plane Q ((push Q x).val v-v)=v.2.1^2 * Q x := by
  rw [push_eval,plane_eval]
  simp [QuadraticMap.map_smul,smul_eq_mul,pow_two]

theorem push_partner (hr : Regular Q) {y : PlaneSpace K E}
    (hy : plane Q y=0) (hn : ¬∃ c : K, y=c • left K E) :
    ∃ v, polar (plane Q) y v=0 ∧ v.2.1=1 := by
  by_cases hb : y.2.1=0
  · have ht : y.2.2≠0 := fun h => hn ⟨y.1,by ext <;> simp [left,hb,h]⟩
    rw [plane_eval,hb,mul_zero,zero_add] at hy
    obtain ⟨z,hz⟩ := paired_with Q hr hy ht
    refine ⟨(0,1,(-y.1/polar Q y.2.2 z) • z),?_,rfl⟩
    simp [plane_pair,smul_eq_mul,div_mul_cancel₀ _ hz]
  exact ⟨(-y.1/y.2.1,1,0),by simp [plane_pair,div_mul_cancel₀ _ hb],rfl⟩

theorem push_rigid (hr : Regular Q) {x y : E} (hx : Q x≠0) (g : orth (plane Q))
    (he : g*push Q x*g⁻¹=push Q y) : ∃ c : K, g.val (left K E)=c • left K E := by
  by_contra hn
  have hh : ¬∃ c : K, (g⁻¹).val (left K E)=c • left K E := by
    rintro ⟨c,hc⟩
    have ht : c≠0 := by
      intro hz
      have he' := (g⁻¹).val.map_eq_zero_iff.mp (hc.trans (by rw [hz,zero_smul]))
      exact one_ne_zero (α:=K) (congrArg Prod.fst he')
    have he' := g.val.symm_apply_eq.mp hc
    apply hn
    refine ⟨c⁻¹,?_⟩
    rw [map_smul] at he'
    exact (inv_smul_smul₀ ht _).symm.trans (congrArg (c⁻¹ • ·) he'.symm)
  obtain ⟨v,hv,hb⟩ := push_partner Q hr (((g⁻¹).property _).trans (left_zero Q)) hh
  have ht : (g.val v).2.1=0 := by
    rw [←left_pair Q,←show g.val ((g⁻¹).val (left K E))=left K E from g.val.apply_symm_apply _,
      preserve]
    exact hv
  have ha := push_distance Q y (g.val v)
  rw [←he,act_mul,act_mul,show (g⁻¹).val (g.val v)=v from g.val.symm_apply_apply _,
    ←map_sub,g.property,push_distance,hb,ht] at ha
  exact hx (by simpa using ha)

theorem push_exchanged {x : E} (hx : Q x=0) (g : orth (plane Q))
    (ha : g.val (left K E)=mid K x) (hb : g.val (mid K x)=left K E) :
    g*push Q x*g⁻¹=push Q (-x) := by
  rw [push,shear_conj _ g (left_zero Q) (by simp [mid]),ha,hb]
  apply ortho_ext
  intro v
  rw [shear_apply _ (by rwa [mid_eval]) (by rw [polar_comm,left_pair]; rfl),shift,push_eval]
  ext <;> simp [left,mid,plane_pair,plane_eval,hx]
  abel

#print axioms push_rigid
#print axioms push_exchanged

end
end HS.AlmostSimple.Quadratic
