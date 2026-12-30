import Mathlib

namespace FGEnds

open Matrix Complex
open scoped MatrixGroups

noncomputable section

abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℂ
abbrev PS := PSL(2, ℂ)

def project : SL →* PS := QuotientGroup.mk' (Subgroup.center SL)

theorem continuous_project : Continuous project := QuotientGroup.continuous_mk

def squaredSL (x : SL) : ℂ := (Matrix.trace x.val)^2

theorem squaredSL_equiv (x y : SL) (h : project x = project y) : squaredSL x = squaredSL y := by
  have hc : x / y ∈ Subgroup.center SL := QuotientGroup.eq_iff_div_mem.mp h
  obtain ⟨r,hr,he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hc
  have hr₂ : r^2 = 1 := by simpa using hr
  have hxy : x = (x/y)*y := by simp [div_eq_mul_inv,mul_assoc]
  have hm : x.val = r • y.val := by
    conv_lhs => rw [hxy]
    change (x/y).val * y.val = _
    rw [← he]
    ext i j
    simp [Matrix.scalar,Matrix.diagonal_mul]
  unfold squaredSL
  rw [hm,Matrix.trace_smul,smul_eq_mul,mul_pow,hr₂,one_mul]

/-- The squared trace on the genuine quotient by the center. -/
def squaredTrace : PS → ℂ :=
  Quotient.lift squaredSL (fun _ _ h => squaredSL_equiv _ _ (Quotient.sound h))

@[simp] theorem squaredTrace_project (x : SL) : squaredTrace (project x) = squaredSL x := rfl

theorem squaredSL_conjugation (g x : SL) : squaredSL (g*x*g⁻¹) = squaredSL x := by
  unfold squaredSL
  congr 1
  change Matrix.trace ((g.val*x.val)*(g⁻¹).val) = _
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have hh : (g⁻¹).val * g.val = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    exact congrArg Subtype.val (inv_mul_cancel g)
  rw [hh,Matrix.one_mul]

theorem squaredTrace_conjugation (g x : PS) :
    squaredTrace (g*x*g⁻¹) = squaredTrace x := by
  obtain ⟨u,rfl⟩ : ∃ u : SL, project u = g := QuotientGroup.mk'_surjective _ g
  obtain ⟨v,rfl⟩ : ∃ v : SL, project v = x := QuotientGroup.mk'_surjective _ x
  rw [← map_inv, ← map_mul, ← map_mul, squaredTrace_project, squaredTrace_project]
  exact squaredSL_conjugation u v

def upper (x : ℂ) : SL := ⟨!![1,x;0,1],by simp [Matrix.det_fin_two]⟩
def lower (x : ℂ) : SL := ⟨!![1,0;x,1],by simp [Matrix.det_fin_two]⟩

def diagSL (x : ℂ) (h : x ≠ 0) : SL :=
  ⟨!![x,0;0,x⁻¹],by simp [Matrix.det_fin_two,h]⟩

@[simp] theorem upper_zero : upper 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper]

@[simp] theorem lower_zero : lower 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lower]

theorem continuous_upper : Continuous upper := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

theorem continuous_lower : Continuous lower := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

theorem joined_upper (x : ℂ) : Joined 1 (upper x) := by
  obtain ⟨p⟩ := PathConnectedSpace.joined (0 : ℂ) x
  exact ⟨by simpa using p.map continuous_upper⟩

theorem joined_lower (x : ℂ) : Joined 1 (lower x) := by
  obtain ⟨p⟩ := PathConnectedSpace.joined (0 : ℂ) x
  exact ⟨by simpa using p.map continuous_lower⟩

theorem joined_mul_one {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {a b : G} (ha : Joined 1 a) (hb : Joined 1 b) : Joined 1 (a*b) := by
  obtain ⟨pa⟩ := ha
  obtain ⟨pb⟩ := hb
  exact ⟨by simpa using pa.mul pb⟩

theorem diag_elementary (x : ℂ) (hx : x ≠ 0) :
    diagSL x hx = upper (x-1)*lower 1*upper (x⁻¹-1)*lower (-x) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upper,lower,diagSL,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp [hx] <;> simp [hx]

theorem joined_diag (x : ℂ) (hx : x ≠ 0) : Joined 1 (diagSL x hx) := by
  rw [diag_elementary]
  exact joined_mul_one
    (joined_mul_one (joined_mul_one (joined_upper _) (joined_lower _)) (joined_upper _))
    (joined_lower _)

theorem elimination (x : SL) (hx : x.val 0 0 ≠ 0) :
    x = lower (x.val 1 0 / x.val 0 0) * diagSL (x.val 0 0) hx *
      upper (x.val 0 1 / x.val 0 0) := by
  apply Subtype.ext
  have hd : x.val 0 0 * x.val 1 1 - x.val 0 1 * x.val 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact x.prop
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upper,lower,diagSL,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp [hx]
  linear_combination hd

theorem joined_SL (x : SL) : Joined 1 x := by
  have h (y : SL) (hy : y.val 0 0 ≠ 0) : Joined 1 y := by
    rw [elimination y hy]
    exact joined_mul_one (joined_mul_one (joined_lower _) (joined_diag _ hy)) (joined_upper _)
  by_cases hx : x.val 0 0 = 0
  · have hc : x.val 1 0 ≠ 0 := by
      intro hzero
      have hd := x.prop
      rw [Matrix.det_fin_two,hx,hzero,zero_mul,mul_zero,sub_zero] at hd
      exact zero_ne_one hd
    have hy : (upper 1*x).val 0 0 ≠ 0 := by
      simp [upper,Matrix.mul_apply,Fin.sum_univ_two,hx,hc]
    have hinv : upper (-1)*upper 1 = 1 := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [upper,Matrix.mul_apply,Fin.sum_univ_two]
    have hj := joined_mul_one (joined_upper (-1)) (h _ hy)
    rwa [← mul_assoc,hinv,one_mul] at hj
  · exact h _ hx

theorem joined_PS (x : PS) : Joined 1 x := by
  obtain ⟨g,rfl⟩ : ∃ g : SL, project g = x := QuotientGroup.mk'_surjective _ x
  obtain ⟨p⟩ := joined_SL g
  exact ⟨by simpa using p.map continuous_project⟩

def A : SL := diagSL 2 (by norm_num)

def D : SL := ⟨!![2,1;1,1],by norm_num [Matrix.det_fin_two]⟩

def P (s : ℂ) : SL := ⟨!![1,s;1,1+s],by simp [Matrix.det_fin_two]⟩

theorem continuous_P : Continuous P := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

theorem cross_trace (s : ℂ) : Matrix.trace ((A * (P s*A*(P s)⁻¹)).val) = (17+9*s)/4 := by
  simp [A,P,diagSL,Matrix.trace_fin_two,Matrix.adjugate_fin_two]
  ring

theorem cross_distinguishes :
    squaredTrace (project (A * (P 1*A*(P 1)⁻¹))) ≠
      squaredTrace (project (A * (P 2*A*(P 2)⁻¹))) := by
  rw [squaredTrace_project,squaredTrace_project,squaredSL,squaredSL,cross_trace,cross_trace]
  norm_num

#print axioms cross_distinguishes
#print axioms joined_PS

end

end FGEnds
