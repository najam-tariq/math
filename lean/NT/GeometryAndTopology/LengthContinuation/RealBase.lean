import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.GroupTheory.CoprodI
import Mathlib.Tactic

namespace FGLength

open Matrix Complex Set
open scoped MatrixGroups UpperHalfPlane Pointwise Function

noncomputable section

abbrev SLR := SL(2,ℝ)

def realA : SLR := ⟨!![2,1;1,1], by norm_num [Matrix.det_fin_two_of]⟩
def realB : SLR := ⟨!![2,-1;-1,1], by norm_num [Matrix.det_fin_two_of]⟩

def Aplus : Set ℍ := {z | 1 ≤ z.re}
def Bplus : Set ℍ := {z | z.re ≤ -1}
def Aminus : Set ℍ := {z | Complex.normSq ((z:ℂ)+1) ≤ ((z:ℂ)+1).re}
def Bminus : Set ℍ := {z | Complex.normSq (1-(z:ℂ)) ≤ (1-(z:ℂ)).re}

private theorem plus_ne (z : ℍ) (a : ℝ) : (z:ℂ)+(a:ℂ)≠0 := by
  intro h
  have h' := congrArg Complex.im h
  simp only [Complex.add_im,Complex.ofReal_im,add_zero,Complex.zero_im,UpperHalfPlane.coe_im] at h'
  exact z.im_pos.ne' h'

private theorem minus_ne (z : ℍ) (a : ℝ) : (a:ℂ)-(z:ℂ)≠0 := by
  intro h
  have h' := congrArg Complex.im h
  simp only [Complex.sub_im,Complex.ofReal_im,zero_sub,Complex.zero_im,UpperHalfPlane.coe_im] at h'
  exact z.im_pos.ne' (neg_eq_zero.mp h')

theorem realA_act (z : ℍ) : ((realA • z : ℍ):ℂ)=2-((z:ℂ)+1)⁻¹ := by
  have h : (z:ℂ)+1≠0 := by simpa using plus_ne z 1
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [realA]
  field_simp [h]
  ring

theorem realB_act (z : ℍ) : ((realB • z : ℍ):ℂ) = -2+(1-(z:ℂ))⁻¹ := by
  have h : 1-(z:ℂ)≠0 := by simpa using minus_ne z 1
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [realB]
  rw [show -(z:ℂ)+1=1-(z:ℂ) by ring]
  field_simp [h]
  ring

theorem realA_inv_act (z : ℍ) : ((realA⁻¹ • z : ℍ):ℂ)+1=(2-(z:ℂ))⁻¹ := by
  have h : 2-(z:ℂ)≠0 := by simpa using minus_ne z 2
  rw [UpperHalfPlane.coe_specialLinearGroup_apply,Matrix.SpecialLinearGroup.SL2_inv_expl]
  simp [realA]
  rw [show -(z:ℂ)+2=2-(z:ℂ) by ring]
  field_simp [h]
  ring

theorem realB_inv_act (z : ℍ) : 1-((realB⁻¹ • z : ℍ):ℂ)=((z:ℂ)+2)⁻¹ := by
  have h : (z:ℂ)+2≠0 := by simpa using plus_ne z 2
  rw [UpperHalfPlane.coe_specialLinearGroup_apply,Matrix.SpecialLinearGroup.SL2_inv_expl]
  simp [realB]
  field_simp [h]
  ring

private theorem Aminus_re (z : ℍ) (h : z∈Aminus) : -1<z.re ∧ z.re<0 := by
  unfold Aminus at h
  change Complex.normSq ((z:ℂ)+1)≤((z:ℂ)+1).re at h
  norm_num [Complex.normSq_apply] at h
  have hp := sq_pos_of_pos z.im_pos
  have hs : 0<(-z.re)*(z.re+1) := by nlinarith
  rcases mul_pos_iff.mp hs with hh|hh <;> constructor <;> linarith [hh.1,hh.2]

private theorem Bminus_re (z : ℍ) (h : z∈Bminus) : 0<z.re ∧ z.re<1 := by
  unfold Bminus at h
  change Complex.normSq (1-(z:ℂ))≤(1-(z:ℂ)).re at h
  norm_num [Complex.normSq_apply] at h
  have hp := sq_pos_of_pos z.im_pos
  have hs : 0<z.re*(1-z.re) := by nlinarith
  rcases mul_pos_iff.mp hs with hh|hh <;> constructor <;> linarith [hh.1,hh.2]

theorem A_into_Aplus (z : ℍ) (h : z∉Aminus) : realA • z∈Aplus := by
  change ¬Complex.normSq ((z:ℂ)+1)≤((z:ℂ)+1).re at h
  have hn : 0<Complex.normSq ((z:ℂ)+1) := Complex.normSq_pos.mpr (by simpa using plus_ne z 1)
  have hr : (((z:ℂ)+1)⁻¹).re < 1 := by
    rw [Complex.inv_re,div_lt_iff₀ hn,one_mul]
    exact lt_of_not_ge h
  change 1 ≤ ((realA • z : ℍ):ℂ).re
  rw [realA_act]
  norm_num [Complex.inv_re] at hr ⊢
  linarith

theorem B_into_Bplus (z : ℍ) (h : z∉Bminus) : realB • z∈Bplus := by
  change ¬Complex.normSq (1-(z:ℂ))≤(1-(z:ℂ)).re at h
  have hn : 0<Complex.normSq (1-(z:ℂ)) := Complex.normSq_pos.mpr (by simpa using minus_ne z 1)
  have hr : ((1-(z:ℂ))⁻¹).re < 1 := by
    rw [Complex.inv_re,div_lt_iff₀ hn,one_mul]
    exact lt_of_not_ge h
  change ((realB • z : ℍ):ℂ).re ≤ -1
  rw [realB_act]
  norm_num [Complex.inv_re] at hr ⊢
  linarith

private theorem inv_disk {v : ℂ} (hv : v≠0) (h : 1≤v.re) :
    Complex.normSq v⁻¹≤(v⁻¹).re := by
  rw [Complex.normSq_inv,Complex.inv_re,←one_div]
  exact (div_le_div_iff_of_pos_right (Complex.normSq_pos.mpr hv)).mpr h

theorem Ainv_into_Aminus (z : ℍ) (h : z∉Aplus) : realA⁻¹ • z ∈ Aminus := by
  change ¬ 1≤z.re at h
  change Complex.normSq (((realA⁻¹ • z : ℍ):ℂ)+1) ≤ (((realA⁻¹ • z : ℍ):ℂ)+1).re
  rw [realA_inv_act]
  apply inv_disk (by simpa using minus_ne z 2)
  norm_num
  linarith [lt_of_not_ge h]

theorem Binv_into_Bminus (z : ℍ) (h : z∉Bplus) : realB⁻¹ • z ∈ Bminus := by
  change ¬ z.re≤-1 at h
  change Complex.normSq (1-((realB⁻¹ • z : ℍ):ℂ)) ≤ (1-((realB⁻¹ • z : ℍ):ℂ)).re
  rw [realB_inv_act]
  apply inv_disk (by simpa using plus_ne z 2)
  norm_num
  linarith [lt_of_not_ge h]

def realGenerators (i : Bool) : SLR := if i then realB else realA
def positiveDomains (i : Bool) : Set ℍ := if i then Bplus else Aplus
def negativeDomains (i : Bool) : Set ℍ := if i then Bminus else Aminus

def realAction : SLR →* Equiv.Perm ℍ := MulAction.toPermHom SLR ℍ

theorem real_action_faithful :
    Function.Injective (FreeGroup.lift (fun i => realAction (realGenerators i))) := by
  apply FreeGroup.injective_lift_of_ping_pong _ positiveDomains negativeDomains
  · intro i
    cases i
    · refine ⟨UpperHalfPlane.mk ⟨2,1⟩ (by norm_num),?_⟩
      norm_num [positiveDomains,Aplus]
    · refine ⟨UpperHalfPlane.mk ⟨-2,1⟩ (by norm_num),?_⟩
      norm_num [positiveDomains,Bplus]
  · intro i j hij
    change Disjoint (positiveDomains i) (positiveDomains j)
    apply Set.disjoint_left.mpr
    intro z ha hb
    cases i <;> cases j
    · exact (hij rfl).elim
    · change 1≤z.re at ha
      change z.re≤-1 at hb
      linarith
    · change z.re≤-1 at ha
      change 1≤z.re at hb
      linarith
    · exact (hij rfl).elim
  · intro i j hij
    change Disjoint (negativeDomains i) (negativeDomains j)
    apply Set.disjoint_left.mpr
    intro z ha hb
    cases i <;> cases j
    · exact (hij rfl).elim
    · linarith [(Aminus_re z ha).2,(Bminus_re z hb).1]
    · linarith [(Bminus_re z ha).1,(Aminus_re z hb).2]
    · exact (hij rfl).elim
  · intro i j
    apply Set.disjoint_left.mpr
    intro z ha hb
    cases i <;> cases j <;>
      simp [positiveDomains,negativeDomains,Aplus,Bplus] at ha hb
    · linarith [(Aminus_re z hb).2]
    · linarith [(Bminus_re z hb).2]
    · linarith [(Aminus_re z hb).1]
    · linarith [(Bminus_re z hb).1]
  · intro i
    rintro z ⟨w,hw,rfl⟩
    cases i
    · exact A_into_Aplus w hw
    · exact B_into_Bplus w hw
  · intro i
    rintro z ⟨w,hw,rfl⟩
    cases i
    · exact Ainv_into_Aminus w hw
    · exact Binv_into_Bminus w hw

#print axioms real_action_faithful

end
end FGLength
