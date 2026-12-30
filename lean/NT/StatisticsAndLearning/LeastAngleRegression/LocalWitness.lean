import NT.StatisticsAndLearning.LeastAngleRegression.Design
import NT.StatisticsAndLearning.LeastAngleRegression.KnotPath

namespace LastLasso

open Finset
open scoped BigOperators Matrix

noncomputable section

def dot5 (y z : Five) : ℝ := ∑ j,y j*z j
def sqNorm5 (y : Five) : ℝ := ∑ j,(y j)^2

def reducedMean : Four := ![3,2,1,-2/Real.sqrt 6]
def mean0 : Five := embed reducedMean

theorem scores_mean0 : scores mean0=center := by
  funext i
  change (∑ j, embed (reduced i) j*embed reducedMean j)=_
  rw [embed_inner]
  have h : (Real.sqrt 6:ℝ) ≠ 0 := by positivity
  fin_cases i <;> norm_num [reduced,reducedMean,mix,center,Fin.sum_univ_succ] <;>
    try (field_simp [h]; ring)

theorem near_scores_of_ball {y : Five} (hy : sqNorm5 (y-mean0)<1/10000) :
    Near (scores y) := by
  intro i
  have he : scores y i-center i=(∑ j, design i j*(y-mean0) j) := by
    have h := congrFun scores_mean0 i
    rw [← h]
    simp [scores,correlation,mul_sub,Finset.sum_sub_distrib]
  have hs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 5))
    (design i) (fun j => (y-mean0) j)
  rw [design_unit,one_mul,← he] at hs
  have hp : |scores y i-center i|^2<1/10000 := by
    rw [sq_abs]
    exact hs.trans_lt hy
  by_contra! hh
  have hh' := mul_le_mul hh hh (by norm_num) (abs_nonneg _)
  nlinarith only [hp,hh']

def normal : Five := fit design ![-3/5,-3/5,1/5,1]

def normalScale : ℝ := Real.sqrt 10/5

def unitNormal : Five := embed ![0,0,2/Real.sqrt 10,Real.sqrt 6/Real.sqrt 10]

theorem normal_scale_pos : 0<normalScale := by unfold normalScale; positivity

theorem normal_score (y : Five) :
    dot5 (normal) y=(2/5:ℝ)*(scores y 2-knotPlus (scores y)) := by
  unfold dot5 normal
  simp_rw [mul_comm (fit design _ _) (y _)]
  change (∑ j, y j*fit design ![-3/5,-3/5,1/5,1] j)=_
  rw [cross_term]
  change (∑ i, scores y i*(![(-3/5:ℝ),-3/5,1/5,1]:Four) i)=_
  simp [Fin.sum_univ_succ,knotPlus,q]
  ring

theorem normal_reduced :
    normal=embed ![0,0,2/5,Real.sqrt 6/5] := by
  unfold normal
  rw [design_fit]
  congr 1
  funext i
  fin_cases i <;> norm_num [fit,reduced,mix,Fin.sum_univ_succ]

theorem unitNormal_sq : sqNorm5 unitNormal=1 := by
  unfold sqNorm5 unitNormal
  simp_rw [pow_two]
  rw [embed_inner]
  norm_num [Fin.sum_univ_succ]
  have h10 : Real.sqrt 10≠0 := by positivity
  field_simp [h10]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤10),Real.sq_sqrt (by norm_num : (0:ℝ)≤6)]
  norm_num

theorem dot_unitNormal_eq (y : Five) :
    normalScale*dot5 unitNormal y=dot5 normal y := by
  unfold dot5
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [normal_reduced]
  unfold unitNormal
  have hz : normalScale * embed ![0,0,2/Real.sqrt 10,Real.sqrt 6/Real.sqrt 10] j =
      embed ![0,0,2/5,Real.sqrt 6/5] j := by
    simp only [embed,fit,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have h10 : Real.sqrt 10 ≠0 := by positivity
    fin_cases i <;> norm_num [normalScale] <;> field_simp [h10] <;> ring
  rw [← mul_assoc,hz]

private theorem center0 : center 0=3 := rfl
private theorem center1 : center 1=2 := rfl
private theorem center2 : center 2=1 := rfl
private theorem center3 : center 3=14/5 := rfl

theorem switch_mean0 : dot5 unitNormal mean0=0 := by
  have h := dot_unitNormal_eq mean0
  rw [normal_score,scores_mean0] at h
  have he : (2/5:ℝ)*(center 2-knotPlus center)=0 := by
    norm_num [knotPlus,q,center0,center1,center2,center3]
  rw [he] at h
  exact (mul_eq_zero.mp h).resolve_left normal_scale_pos.ne'

/-- This is the first fitted model of size two when tracing back from
zero penalty, with the actual objective and unique minimizer. -/
structure FirstTwoFit (y : Five) (lam : ℝ) (b : Four) : Prop where
  nonneg : 0≤lam
  fit : IsLassoFit design y lam b
  size : modelSize b=2
  before : ∀ u, 0≤u → u<lam → ∀ c : Four, IsLassoFit design y u c → 3≤modelSize c
  unique : ∀ c : Four, IsLassoFit design y lam c → c=b

theorem firstTwoFit_of_gram {y : Five} {lam : ℝ} {b : Four}
    (h : FirstTwoGram (scores y) lam b) : FirstTwoFit y lam b := by
  have hk := (design_kkt_iff y lam b).mpr h.kkt
  refine ⟨h.nonneg,kkt_is_minimizer design y lam b h.nonneg hk,h.size,?_,?_⟩
  · intro u hu hu' c hc
    obtain ⟨d,hd,hs⟩ := h.before u hu hu'
    have hd' := (design_kkt_iff y u d).mpr hd
    rw [kkt_unique design y u d design_full_rank hu hd' c hc]
    exact hs
  · exact fun c hc => kkt_unique design y lam b design_full_rank h.nonneg hk c hc

def lowerSideFit (y : Five) : Five := fit design (noReturnFit (scores y))
def upperSideFit (y : Five) : Five := fit design (returnFit (scores y))

/-- At each response strictly on the lower side of the switch in the
archived ball, the displayed knot is the original first two-active fit. -/
theorem lowerSide_firstTwo {y : Five} (hy : sqNorm5 (y-mean0)<1/10000)
    (h : dot5 unitNormal y<0) :
    FirstTwoFit y (scores y 2) (noReturnFit (scores y)) := by
  have he := dot_unitNormal_eq y
  rw [normal_score] at he
  have hp := mul_neg_of_pos_of_neg normal_scale_pos h
  rw [he] at hp
  exact firstTwoFit_of_gram (lastTwo_noReturn (near_scores_of_ball hy) (by linarith only [hp]))

theorem upperSide_firstTwo {y : Five} (hy : sqNorm5 (y-mean0)<1/10000)
    (h : 0<dot5 unitNormal y) :
    FirstTwoFit y (knotE (scores y)) (returnFit (scores y)) := by
  have he := dot_unitNormal_eq y
  rw [normal_score] at he
  have hp := mul_pos normal_scale_pos h
  rw [he] at hp
  exact firstTwoFit_of_gram (lastTwo_return (near_scores_of_ball hy) (by linarith only [hp]))

theorem fit_jump_in_normal :
    dot5 unitNormal (upperSideFit mean0-lowerSideFit mean0)=4/(5*Real.sqrt 10) := by
  have ht : noReturnFit center =(![2,1,0,0]:Four) := by
    funext i
    fin_cases i <;> norm_num [noReturnFit,center0,center1,center2,center3]
  have hu : returnFit center =(![1,0,0,1/2]:Four) := by
    funext i
    fin_cases i <;> norm_num [returnFit,b4_124,knotE,qp,center0,center1,center2,center3]
  simp only [dot5,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,upperSideFit,lowerSideFit,
    scores_mean0,ht,hu,design_fit,unitNormal]
  rw [embed_inner,embed_inner]
  norm_num [fit,reduced,mix,Fin.sum_univ_succ]
  have h10 : Real.sqrt 10≠0 := by positivity
  field_simp [h10]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤6)]
  norm_num

#print axioms lowerSide_firstTwo
#print axioms upperSide_firstTwo
#print axioms fit_jump_in_normal

end
end LastLasso
