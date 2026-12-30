import NT.StatisticsAndLearning.LeastAngleRegression.ExactPath
import Mathlib.Data.Real.Sqrt

namespace LastLasso

open Finset
open scoped BigOperators Matrix

noncomputable section

abbrev Five := Fin 5 → ℝ

/-- Integer Helmert contrasts give a concrete centered orthonormal
basis for the four design coordinates. -/
def raw : Fin 4 → Five := ![
  ![1,-1,0,0,0], ![1,1,-2,0,0], ![1,1,1,-3,0], ![1,1,1,1,-4]]

def denom : Four := ![2,6,12,20]

def basisVec (i : Fin 4) (j : Fin 5) : ℝ := raw i j/Real.sqrt (denom i)

private theorem denom_pos (i : Fin 4) : 0 < denom i := by fin_cases i <;> norm_num [denom]

private theorem raw_centered (i : Fin 4) : (∑ j : Fin 5,raw i j)=0 := by
  fin_cases i <;> norm_num [raw,Fin.sum_univ_succ]

private theorem raw_gram (i k : Fin 4) :
    (∑ j : Fin 5,raw i j*raw k j)=if i=k then denom i else 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [raw,denom,Fin.sum_univ_succ] <;> decide

theorem basis_centered (i : Fin 4) : (∑ j : Fin 5,basisVec i j)=0 := by
  simp only [basisVec,← Finset.sum_div,raw_centered,zero_div]

theorem basis_gram (i k : Fin 4) :
    (∑ j : Fin 5,basisVec i j*basisVec k j)=if i=k then 1 else 0 := by
  simp only [basisVec,div_mul_div_comm,← Finset.sum_div,raw_gram]
  by_cases h : i=k
  · subst k
    rw [if_pos rfl,if_pos rfl,Real.mul_self_sqrt (denom_pos i).le,div_self (denom_pos i).ne']
  · simp [h]

def embed (z : Four) : Five := fit basisVec z

theorem embed_left_inverse (z : Four) (i : Fin 4) :
    correlation basisVec (embed z) i=z i := by
  simp only [correlation,embed,fit,Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (k : Fin 4) :
      (∑ j : Fin 5,basisVec i j*(basisVec k j*z k))=(if i=k then 1 else 0)*z k := by
    rw [← basis_gram,Finset.sum_mul]
    simp only [mul_assoc]
  simp_rw [h,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · simp

theorem embed_injective : Function.Injective embed := by
  intro u v h
  funext i
  rw [← embed_left_inverse u i,← embed_left_inverse v i,h]

theorem embed_inner (u v : Four) :
    (∑ j : Fin 5,embed u j*embed v j)=∑ i : Fin 4,u i*v i := by
  change (∑ j : Fin 5,embed u j*fit basisVec v j)=_
  rw [cross_term]
  simp [embed_left_inverse]

def mix : Four := ![3/5,3/5,1/5,Real.sqrt 6/5]

def reduced : Fin 4 → Four := ![![1,0,0,0],![0,1,0,0],![0,0,1,0],mix]

def design (i : Fin 4) : Five := embed (reduced i)

theorem design_fit (b : Four) : fit design b=embed (fit reduced b) := by
  funext j
  simp only [fit,design,embed,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem design_centered (i : Fin 4) : (∑ j : Fin 5,design i j)=0 := by
  simp only [design,embed,fit]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,basis_centered,zero_mul,Finset.sum_const_zero]

theorem design_unit (i : Fin 4) : (∑ j : Fin 5,(design i j)^2)=1 := by
  simp_rw [pow_two]
  rw [design,embed_inner]
  fin_cases i <;> norm_num [reduced,mix,Fin.sum_univ_succ] <;>
    ring_nf <;> rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤6)] <;> ring

private theorem reduced_injective : Function.Injective (fit reduced) := by
  intro u v h
  have h3 : u 3=v 3 := by
    have he := congrFun h (3:Fin 4)
    have hz : (Real.sqrt 6/5:ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hz
    simpa [fit,reduced,mix,Fin.sum_univ_succ] using he
  funext i
  have hi := congrFun h i
  fin_cases i <;> simpa [fit,reduced,mix,Fin.sum_univ_succ,h3] using hi

theorem design_full_rank : Function.Injective (fit design) := by
  intro u v h
  rw [design_fit,design_fit] at h
  exact reduced_injective (embed_injective h)

private theorem reduced_gram (b : Four) (i : Fin 4) :
    correlation reduced (fit reduced b) i=gramMul b i := by
  have hf : Fin.succ (2:Fin 3)=(3:Fin 4) := by decide
  fin_cases i <;> norm_num [correlation,fit,reduced,mix,gramMul,Fin.sum_univ_succ,hf] <;> try rfl
  all_goals
    try ring_nf
    try rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤6)]
    ring

theorem design_gram (b : Four) (i : Fin 4) :
    correlation design (fit design b) i=gramMul b i := by
  rw [design_fit]
  change (∑ j : Fin 5, embed (reduced i) j*embed (fit reduced b) j)=_
  rw [embed_inner]
  exact reduced_gram b i

def scores (y : Five) : Four := correlation design y

theorem design_kkt_iff (y : Five) (lam : ℝ) (b : Four) :
    KKT design y lam b ↔ GramKKT (scores y) lam b := by
  have he (i : Fin 4) :
      correlation design (residual design y b) i=scores y i-gramMul b i := by
    change (∑ j, design i j * (y j-fit design b j))=scores y i-gramMul b i
    simp only [mul_sub,Finset.sum_sub_distrib]
    change scores y i-correlation design (fit design b) i=_
    rw [design_gram]
  simp only [KKT,GramKKT,he]

#print axioms design_centered
#print axioms design_full_rank
#print axioms design_kkt_iff

end
end LastLasso
