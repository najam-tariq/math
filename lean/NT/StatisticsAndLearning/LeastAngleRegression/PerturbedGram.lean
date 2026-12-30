import NT.StatisticsAndLearning.LeastAngleRegression.SignedBranch
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace LastLasso

open Finset Matrix
open scoped BigOperators Topology Matrix

noncomputable section

abbrev Predictors := Fin 4→Five

def FullRank (X : Predictors) : Prop := Function.Injective (fit X)

def gramFor (X : Predictors) (b : Four) : Four :=
  correlation X (fit X b)

def gramEntries (X : Predictors) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => correlation X (X j) i

theorem gramFor_eq_mulVec (X : Predictors) (b : Four) :
    gramFor X b = gramEntries X *ᵥ b := by
  funext i
  simp only [gramFor,correlation,fit,Matrix.mulVec,dotProduct,gramEntries,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem gramFor_sub (X : Predictors) (u v : Four) :
    gramFor X (u-v)=gramFor X u-gramFor X v := by
  simp [gramFor_eq_mulVec,Matrix.mulVec_sub]

theorem gramFor_linear (X : Predictors) (u v : Four) (a : ℝ) :
    gramFor X (u-a•v)=gramFor X u-a•gramFor X v := by
  simp [gramFor_eq_mulVec,Matrix.mulVec_sub,Matrix.mulVec_smul]

theorem gramFor_zero (X : Predictors) : gramFor X 0=0 := by simp [gramFor_eq_mulVec]

theorem gramFor_our_design (b : Four) : gramFor design b=gramMul b := by
  funext i
  exact design_gram b i

theorem gram_energy (X : Predictors) (b : Four) :
    (∑ i,b i*gramFor X b i)=sqNorm5 (fit X b) := by
  change (∑ i,b i*correlation X (fit X b) i)=_
  simp_rw [mul_comm (b _) (correlation X _ _)]
  rw [← cross_term]
  simp [sqNorm5,pow_two]

theorem sqNorm5_eq_zero (x : Five) (h : sqNorm5 x=0) : x=0 := by
  funext i
  have hle : (x i)^2 ≤ sqNorm5 x :=
    Finset.single_le_sum (f:=fun j => (x j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [h] at hle
  change x i=0
  nlinarith only [hle,sq_nonneg (x i)]

theorem fit_zero (X : Predictors) : fit X 0=0 := by
  funext i
  simp [fit]

def PrincipalFor (X : Predictors) (S : Finset (Fin 4)) (t b : Four) : Prop :=
  (∀ i∈S, gramFor X b i=t i) ∧ (∀ i∉S,b i=0)

theorem principalFor_unique {X : Predictors} {S : Finset (Fin 4)} {t b c : Four}
    (hX : FullRank X) (hb : PrincipalFor X S t b) (hc : PrincipalFor X S t c) : b=c := by
  have he : (∑ i,(b-c) i*gramFor X (b-c) i)=0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i∈S
    · simp [gramFor_sub,hb.1 i hi,hc.1 i hi]
    · simp [hb.2 i hi,hc.2 i hi]
  rw [gram_energy] at he
  exact sub_eq_zero.mp (hX ((sqNorm5_eq_zero _ he).trans (fit_zero X).symm))

def masked (S : Finset (Fin 4)) (t : Four) : Four := fun i => if i∈S then t i else 0

def principalMatrix (X : Predictors) (S : Finset (Fin 4)) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => if i∈S then (if j∈S then gramEntries X i j else 0)
             else (if i=j then 1 else 0)

private theorem principalMatrix_on (X : Predictors) (S : Finset (Fin 4)) (b : Four)
    {i : Fin 4} (hi : i∈S) :
    (principalMatrix X S *ᵥ b) i=gramFor X (masked S b) i := by
  rw [gramFor_eq_mulVec]
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j∈S <;> simp [principalMatrix,hi,hj,masked]

private theorem principalMatrix_off (X : Predictors) (S : Finset (Fin 4)) (b : Four)
    {i : Fin 4} (hi : i∉S) :
    (principalMatrix X S *ᵥ b) i=b i := by
  have he : principalMatrix X S i=(1:Matrix (Fin 4) (Fin 4) ℝ) i := by
    funext j
    simp [principalMatrix,hi,Matrix.one_apply]
  change (principalMatrix X S i) ⬝ᵥ b=_
  rw [he]
  exact congrFun (Matrix.one_mulVec b) i

theorem principal_iff_matrix (X : Predictors) (S : Finset (Fin 4)) (t b : Four) :
    PrincipalFor X S t b ↔ principalMatrix X S *ᵥ b=masked S t := by
  constructor
  · intro h
    have he : masked S b=b := by
      funext i
      by_cases hi : i∈S <;> simp [masked,hi,h.2]
    funext i
    by_cases hi : i∈S
    · rw [principalMatrix_on X S b hi, he,h.1 i hi]
      simp [masked,hi]
    · rw [principalMatrix_off X S b hi,h.2 i hi]
      simp [masked,hi]
  · intro h
    have hOff (i : Fin 4) (hi : i∉S) : b i=0 := by
      have he := congrFun h i
      rw [principalMatrix_off X S b hi] at he
      simpa [masked,hi] using he
    have he : masked S b=b := by
      funext i
      by_cases hi : i∈S <;> simp [masked,hi,hOff]
    refine ⟨fun i hi => ?_, hOff⟩
    have hh := congrFun h i
    rw [principalMatrix_on X S b hi,he] at hh
    simpa [masked,hi] using hh

theorem principalMatrix_isUnit (X : Predictors) (S : Finset (Fin 4)) (hX : FullRank X) :
    IsUnit (principalMatrix X S) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  rw [← Matrix.coe_mulVecLin,← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_eq_bot_iff]
  intro x hx
  change principalMatrix X S *ᵥ x=0 at hx
  have hmasked : masked S (0:Four)=0 := by funext i; by_cases h : i∈S <;> simp [masked,h]
  have hfit : PrincipalFor X S 0 x :=
    (principal_iff_matrix _ _ _ _).mpr (hx.trans hmasked.symm)
  exact principalFor_unique hX hfit ⟨fun i _ => congrFun (gramFor_zero X) i,fun _ _ => rfl⟩

def principalAt (X : Predictors) (S : Finset (Fin 4)) (t : Four) : Four :=
  (principalMatrix X S)⁻¹ *ᵥ masked S t

theorem principalAt_solves {X : Predictors} (hX : FullRank X) (S : Finset (Fin 4)) (t : Four) :
    PrincipalFor X S t (principalAt X S t) := by
  apply (principal_iff_matrix _ _ _ _).mpr
  unfold principalAt
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (principalMatrix_isUnit X S hX)),
    Matrix.one_mulVec]

theorem principalAt_design (S : Finset (Fin 4)) (t : Four) :
    principalAt design S t=principal S t := by
  apply principalFor_unique design_full_rank (principalAt_solves design_full_rank S t)
  obtain ⟨hs,hf⟩ := principal_solves S t
  exact ⟨fun i hi => congrFun (gramFor_our_design _) i ▸ hs i hi, hf⟩

theorem continuous_gramFor : Continuous (fun z : Predictors×Four => gramFor z.1 z.2) := by
  unfold gramFor correlation fit
  fun_prop

theorem continuous_scoresFor : Continuous (fun z : Predictors×Five => correlation z.1 z.2) := by
  unfold correlation
  fun_prop

theorem continuous_fitFor : Continuous (fun z : Predictors×Four => fit z.1 z.2) := by
  unfold fit
  fun_prop

theorem continuous_principalMatrix (S : Finset (Fin 4)) : Continuous (fun X : Predictors => principalMatrix X S) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  by_cases hi : i∈S
  · by_cases hj : j∈S
    · simp only [principalMatrix,if_pos hi,if_pos hj]
      unfold gramEntries correlation
      fun_prop
    · simp only [principalMatrix,if_pos hi,if_neg hj]
      exact continuous_const
  · simp only [principalMatrix,if_neg hi]
    exact continuous_const

theorem continuous_masked (S : Finset (Fin 4)) : Continuous (masked S) := by
  apply continuous_pi
  intro i
  by_cases hi : i∈S
  · simpa [masked,hi] using (continuous_apply i : Continuous (fun t : Four => t i))
  · simp only [masked,if_neg hi]
    exact continuous_const

theorem principalAt_continuousAt (S : Finset (Fin 4)) {X : Predictors} (hX : FullRank X) (t : Four) :
    ContinuousAt (fun z : Predictors×Four => principalAt z.1 S z.2) (X,t) := by
  have hdet : (principalMatrix X S).det≠0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (principalMatrix_isUnit _ _ hX)).ne_zero
  have hA : Continuous (fun z : Predictors×Four => principalMatrix z.1 S) :=
    (continuous_principalMatrix S).comp continuous_fst
  have hI : ContinuousAt (fun z : Predictors×Four => ((principalMatrix z.1 S)⁻¹ : Matrix (Fin 4) (Fin 4) ℝ)) (X,t) :=
    (continuousAt_matrix_inv _ (by simpa only [Ring.inverse_eq_inv'] using (continuousAt_inv₀ hdet))).comp hA.continuousAt
  have hM : Continuous (fun z : Predictors×Four => masked S z.2) :=
    (continuous_masked S).comp continuous_snd
  have hmul : Continuous (fun z : Matrix (Fin 4) (Fin 4) ℝ × Four => z.1 *ᵥ z.2) := by
    unfold Matrix.mulVec dotProduct
    fun_prop
  exact hmul.continuousAt.comp (hI.prodMk hM.continuousAt)

#print axioms principalAt_solves
#print axioms principalAt_design
#print axioms principalAt_continuousAt

end
end LastLasso
