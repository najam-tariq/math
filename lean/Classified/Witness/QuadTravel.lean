module

public import Witness.QuadWitt

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}


theorem derived_step (hr : Regular Q) (hv : Q v=0) (hw : Q w=0)
    (he : polar Q v w≠0) (hz : Q z=0) (hz0 : z≠0)
    (hvz : polar Q v z=0) (hwz : polar Q w z=0) :
    ∃ g : Omega Q, g.val.val v=w := by
  obtain ⟨r,hrv,hrz⟩ := swap_and_fix Q hv hw he
  obtain ⟨k,hk⟩ := transitive Q hr hz hz0 hv (by intro e; simp [e] at he)
  refine ⟨⟨⁅r,k⁆,Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩,?_⟩
  change (⁅r,k⁆).val v=w
  rw [commutatorElement_def,act_mul,act_mul,act_mul,inverse_at _ hk,
    inverse_at _ (hrz z hvz hwz),hk,hrv]

theorem derived_transitive (hr : Regular Q) (hs : Nonempty (Singular Q))
    {x y : PlaneSpace K E} (hx : plane Q x=0) (hx0 : x≠0) (hy : plane Q y=0) (hy0 : y≠0) :
    ∃ g : Omega (plane Q), g.val.val x=y := by
  refine via_partner _ (fun a b => ∃ g : Omega (plane Q), g.val.val a=b) ?_ ?_
    (plane_regular Q hr) hx hx0 hy hy0
  · rintro a b c ⟨g,hg⟩ ⟨k,hk⟩
    exact ⟨k*g,by rw [Subgroup.coe_mul,act_mul,hg,hk]⟩
  intro a b ha hb he
  let c := (polar (plane Q) a b)⁻¹
  obtain ⟨k,hk,hk'⟩ := chart_pair Q hr ha (y:=c • b)
    (by rw [QuadraticMap.map_smul,hb,smul_zero]) (by rw [polar_smul_right]; exact inv_mul_cancel₀ he)
  obtain ⟨⟨z,hz,hz0⟩⟩ := hs
  refine derived_step _ (plane_regular _ hr) ha hb he (z:=k.val (mid K z))
    (by rw [k.property,mid_eval,hz])
    (k.val.map_ne_zero_iff.mpr (fun e => hz0 (congrArg (fun t => t.2.2) e))) ?_ ?_
  · rw [←hk,preserve,left_pair]; rfl
  have ht := preserve _ k (right K E) (mid K z)
  rw [hk',polar_smul_left,smul_eq_mul,right_pair] at ht
  exact (mul_eq_zero.mp ht).resolve_left (inv_ne_zero he)

#print axioms derived_transitive

end
end HS.AlmostSimple.Quadratic
