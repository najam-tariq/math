import NT.GeometryAndTopology.LagrangianEnds.EndCurves

open Matrix

namespace FGEnds

theorem SL_trace_conj (g x : SL) : (conjugate g x).val.trace = x.val.trace := by
  change ((g.val*x.val)*(g⁻¹).val).trace = _
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have h : (g⁻¹).val * g.val = (1 : Matrix (Fin 2) (Fin 2) ℂ) := congrArg Subtype.val (inv_mul_cancel g)
  rw [h,Matrix.one_mul]

theorem exact_conjugacy_of_signed (g x : SL) (hx : x.val.trace ≠ 0)
    (h : project (conjugate g x) = project x) : conjugate g x = x := by
  let y := conjugate g x
  have hc : y / x ∈ Subgroup.center SL := QuotientGroup.eq_iff_div_mem.mp h
  obtain ⟨r,_,he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hc
  have hyx : y = (y/x)*x := by simp [div_eq_mul_inv,mul_assoc]
  have hm : y.val = r • x.val := by
    conv_lhs => rw [hyx]
    change (y/x).val * x.val = _
    rw [← he]
    ext i j
    simp [Matrix.scalar,Matrix.diagonal_mul]
  have htr : r*x.val.trace = x.val.trace := by
    have k := congrArg Matrix.trace hm
    simpa [y,SL_trace_conj,Matrix.trace_smul] using k.symm
  have hr : r = 1 := mul_right_cancel₀ hx (htr.trans (one_mul _).symm)
  exact Subtype.ext (by simpa [hr] using hm)

theorem AD_no_common_line (v : Fin 2 → ℂ) (a d : ℂ)
    (ha : A.val *ᵥ v = a • v) (hd : D.val *ᵥ v = d • v) : v = 0 := by
  have h0 := congrFun ha 0
  have h1 := congrFun ha 1
  have hd0 := congrFun hd 0
  have hd1 := congrFun hd 1
  simp [A,diagSL,Matrix.mulVec, dotProduct,Fin.sum_univ_two] at h0 h1
  simp [D,Matrix.mulVec, dotProduct,Fin.sum_univ_two] at hd0 hd1
  have e : v 0 = 0 := by
    by_contra hv
    have hae : (2:ℂ) = a := h0.resolve_right hv
    have hv' : v 1 = 0 := by
      by_contra hne
      have hb : ((2:ℂ)⁻¹) = a := h1.resolve_right hne
      rw [← hae] at hb
      norm_num at hb
    rw [hv'] at hd1
    exact hv (by simpa using hd1)
  have e' : v 1 = 0 := by simpa [e] using hd0
  funext i
  fin_cases i <;> assumption

theorem AD_projective_centralizer (g : PS)
    (ha : Commute g (project A)) (hd : Commute g (project D)) : g = 1 := by
  obtain ⟨s,rfl⟩ : ∃ s : SL, project s = g := QuotientGroup.mk'_surjective _ g
  have hc (x : SL) (ht : x.val.trace ≠ 0) (hx : Commute (project s) (project x)) :
      s*x = x*s := by
    have h : project (conjugate s x) = project x := by
      rw [conjugate,map_mul,map_mul,map_inv,hx.eq,mul_assoc,mul_inv_cancel,mul_one]
    have hh := exact_conjugacy_of_signed s x ht h
    exact mul_inv_eq_iff_eq_mul.mp hh
  have hA := hc A (by norm_num [A,diagSL,Matrix.trace_fin_two]) ha
  have hD := hc D (by norm_num [D,Matrix.trace_fin_two]) hd
  have h01 := congrArg (fun x : SL => x.val 0 1) hA
  have h10 := congrArg (fun x : SL => x.val 1 0) hA
  have hp01 : s.val 0 1 = 0 := by
    norm_num [A,diagSL,Matrix.mul_apply,Fin.sum_univ_two] at h01
    linear_combination -(2/3:ℂ) * h01
  have hp10 : s.val 1 0 = 0 := by
    norm_num [A,diagSL,Matrix.mul_apply,Fin.sum_univ_two] at h10
    linear_combination (2/3:ℂ) * h10
  have hD01 := congrArg (fun x : SL => x.val 0 1) hD
  have he : s.val 0 0 = s.val 1 1 := by
    simpa [D,Matrix.mul_apply,Fin.sum_univ_two,hp01,hp10] using hD01
  have hm : Matrix.scalar (Fin 2) (s.val 0 0) = s.val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.scalar,hp01,hp10,he]
  have hs : (s.val 0 0)^Fintype.card (Fin 2) = 1 := by
    have hd' := s.prop
    rw [← hm] at hd'
    change (Matrix.diagonal (fun _ : Fin 2 => s.val 0 0)).det = 1 at hd'
    simpa [Matrix.det_diagonal] using hd'
  exact (QuotientGroup.eq_one_iff _).mpr
    (Matrix.SpecialLinearGroup.mem_center_iff.mpr ⟨_,hs,hm⟩)

def activeCuff (e : End) : Bool := if e = 0 ∨ e = 2 then false else true

theorem base_end_contains_AD (B : GeometricBook) (e : End) :
    ((planeReps B 0 e).eval (generator (some (activeCuff e,0)))).2 = project A ∧
    ((planeReps B 0 e).eval (generator (some (activeCuff e,1)))).2 = project D := by
  fin_cases e <;>
    simp [planeReps,activeCuff,Rep.pair,Rep.pull,adjacent,move,moving,Rep.make,active]

theorem base_end_second_centralizer (B : GeometricBook) (e : End) (g : PS)
    (hg : ∀ w : BookGroup Bool, Commute g ((planeReps B 0 e).eval w).2) : g = 1 := by
  have h1 := hg (generator (some (activeCuff e,0)))
  have h2 := hg (generator (some (activeCuff e,1)))
  rw [(base_end_contains_AD B e).1] at h1
  rw [(base_end_contains_AD B e).2] at h2
  exact AD_projective_centralizer g h1 h2

#print axioms AD_no_common_line
#print axioms base_end_second_centralizer

end FGEnds
