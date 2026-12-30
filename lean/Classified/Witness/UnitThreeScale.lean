module

public import Witness.UnitStretch

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n d q p : ℕ} {v w z : Vec K n}

theorem stretch_three [Finite K] (h : FieldSize K q) {r : K} (hr : norm r= -1)
    {c : K} (hc : c≠0) (a : Vec K 1) :
    let W := frame hr 1
    ∃ g : SU K 3, g.val *ᵥ W.v=c • W.v ∧
      star c • (g.val *ᵥ W.L a)=W.L ((star c*(star c/c)) • a) := by
  let W := frame hr 1
  let u : Vec K 3 := Fin.cons 1 0
  have hu : pair W.v u=1 := by simp [W,u,frame,pair_cons]
  obtain ⟨t,hw⟩ := make_chart h W.null hu
  let w := u+t • W.v
  have hv : pair W.v W.v=0 := W.null
  have hw0 : pair w w=0 := hw.1
  have he : pair w W.v=1 := (flip _ _).symm.trans (by rw [hw.2,star_one])
  have hwL : pair w (W.L a)=0 := by
    rw [show w=u+t • W.v from rfl,left_add,left_smul,W.perp,mul_zero,add_zero]
    simp [W,u,frame,skip,pair_cons]
  let P := stretch W.v w c*stretch w W.v (star c)⁻¹
  let s := star c/c
  let D := diagonal (Fin.cons 1 (Fin.cons 1 (fun _ : Fin 1 => s)))
  have hsc : star c≠0 := by simpa using hc
  have hs : norm s=1 := by
    rw [norm,show s=star c/c from rfl,star_div₀,star_star]
    field_simp
  have hd : D∈U K 3 := by
    apply diag_mem
    intro i
    cases i using Fin.cases
    · simp [norm]
    rename_i i
    cases i using Fin.cases
    · simp [norm]
    simpa using hs
  have hd' : D.det=s := by simp [D,det_diagonal,Fin.prod_univ_succ]
  have hm : (P*D).det=1 := by
    unfold P
    rw [det_mul,det_mul,hd',stretch_det he,stretch_det hw.2]
    unfold s
    field_simp
  have hDv : D *ᵥ W.v=W.v := by
    funext i
    rw [show D=diagonal _ from rfl,mulVec_diagonal]
    cases i using Fin.cases
    · simp [W,frame]
    rename_i i
    cases i using Fin.cases <;> simp [W,frame]
  have hDa : D *ᵥ W.L a=s • W.L a := by
    funext i
    rw [show D=diagonal _ from rfl,mulVec_diagonal]
    cases i using Fin.cases
    · simp [W,frame,skip]
    rename_i i
    cases i using Fin.cases <;> simp [W,frame,skip]
  refine ⟨⟨P*D,mul_mem (stretch_unit hv hw0 he hc) hd,hm⟩,?_,?_⟩
  · change (P*D) *ᵥ W.v=c • W.v
    unfold P
    rw [←mulVec_mulVec,hDv,←mulVec_mulVec,stretch_act w W.v,hv,mul_zero,zero_smul,add_zero,stretch_act,he]
    module
  change star c • ((P*D) *ᵥ W.L a)=W.L ((star c*s) • a)
  unfold P
  rw [←mulVec_mulVec,hDa,mulVec_smul,←mulVec_mulVec,stretch_act w W.v,W.perp,mul_zero,zero_smul,
    add_zero,stretch_act,hwL,mul_zero,zero_smul,add_zero,smul_smul,map_smul]

#print axioms stretch_three

end
end HS.AlmostSimple.Hermitian
