module

public import Witness.QuadNull
public import Mathlib.LinearAlgebra.Reflection

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}


def reflect (hv : Q v≠0) : orth Q := by
  let f : Module.Dual K E := (Q v)⁻¹ • Q.polarBilin v
  have ht (x) : f x=(Q v)⁻¹ * polar Q v x := rfl
  have hf : f v=2 := by
    rw [ht,polar_self,two_smul,←two_mul,mul_left_comm,inv_mul_cancel₀ hv,mul_one]
  refine ⟨Module.reflection hf,fun x => ?_⟩
  rw [Module.reflection_apply,sub_eq_add_neg,QuadraticMap.map_add Q, Q.map_neg,
    Q.map_smul,polar_neg_right,polar_smul_right,polar_comm Q x v,ht]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem swap_and_fix (hv : Q v=0) (hw : Q w=0) (he : polar Q v w≠0) :
    ∃ g : orth Q, g.val v=w ∧ ∀ t, polar Q v t=0 → polar Q w t=0 → g.val t=t := by
  have hq : Q (v-w)= -polar Q v w := by
    rw [sub_eq_add_neg,QuadraticMap.map_add Q,Q.map_neg,hv,hw,polar_neg_right,zero_add,zero_add]
  have hz : Q (v-w)≠0 := hq.symm ▸ neg_ne_zero.mpr he
  refine ⟨reflect Q hz,?_,?_⟩
  swap
  · intro t hv' hw'
    change t-((Q (v-w))⁻¹*polar Q (v-w) t) • (v-w)=t
    rw [polar_sub_left,hv',hw',sub_self,mul_zero,zero_smul,sub_zero]
  change v-((Q (v-w))⁻¹*polar Q (v-w) v) • (v-w)=w
  rw [polar_sub_left,null_self Q hv,zero_sub,polar_comm Q w v,←hq,inv_mul_cancel₀ hz,one_smul,
    sub_sub_cancel]

theorem swap_singular (hv : Q v=0) (hw : Q w=0) (he : polar Q v w≠0) :
    ∃ g : orth Q, g.val v=w := by
  obtain ⟨g,hg,_⟩ := swap_and_fix Q hv hw he
  exact ⟨g,hg⟩

theorem paired_with (h : Regular Q) (hv : Q v=0) (hv0 : v≠0) : ∃ z, polar Q v z≠0 := by
  by_contra! he
  exact hv0 (h v hv he)

theorem via_partner (R : E → E → Prop) (htR : ∀ {a b c}, R a b → R b c → R a c)
    (step : ∀ {a b}, Q a=0 → Q b=0 → polar Q a b≠0 → R a b)
    (h : Regular Q) (hv : Q v=0) (hv0 : v≠0) (hw : Q w=0) (hw0 : w≠0) :
    R v w := by
  by_cases he : polar Q v w=0
  · obtain ⟨x,hx⟩ := paired_with Q h hv hv0
    obtain ⟨y,hy⟩ := paired_with Q h hw hw0
    obtain ⟨z,hz,ht⟩ : ∃ z, polar Q v z≠0 ∧ polar Q w z≠0 := by
      by_cases h1 : polar Q w x=0
      · by_cases h2 : polar Q v y=0
        · exact ⟨x+y,by simpa [h2] using hx,by simpa [h1] using hy⟩
        exact ⟨y,h2,hy⟩
      exact ⟨x,hx,h1⟩
    let a := -Q z / polar Q v z
    let u := z+a • v
    have hu : Q u=0 := by
      unfold u
      rw [QuadraticMap.map_add Q,Q.map_smul,hv,smul_zero,add_zero,polar_smul_right,
        polar_comm Q z v,smul_eq_mul,show a=_ from rfl,div_mul_cancel₀ _ hz,add_neg_cancel]
    exact htR (step hv hu (by simpa [u,null_self Q hv] using hz))
      (step hu hw (by rw [polar_comm]; simpa [u,polar_comm Q w v,he] using ht))
  exact step hv hw he

theorem transitive (h : Regular Q) (hv : Q v=0) (hv0 : v≠0) (hw : Q w=0) (hw0 : w≠0) :
    ∃ g : orth Q, g.val v=w := by
  refine via_partner Q (fun a b => ∃ g : orth Q, g.val a=b) ?_ (fun {_ _} => swap_singular Q)
    h hv hv0 hw hw0
  rintro a b c ⟨g,hg⟩ ⟨k,hk⟩
  exact ⟨k*g,by rw [act_mul,hg,hk]⟩

#print axioms transitive

end
end HS.AlmostSimple.Quadratic
