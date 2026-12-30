import Witness.LanfordRotatedComplexNorm
import Witness.LanfordGelfandPower

namespace FeigenbaumTangency
open RotatedJetPair
noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The complex-linear extension of a bounded real operator in the rotation norm. -/
def rotatedPairMap (A : X →L[ℝ] X) : RotatedJetPair X →L[ℂ] RotatedJetPair X :=
  LinearMap.mkContinuous
    { toFun := fun x => ofPair (realPairMap A (asPair x))
      map_add' := fun x y => asPair_injective ((realPairMap A).map_add (asPair x) (asPair y))
      map_smul' := fun z x => asPair_injective (realPairMap_commutes_scale A z (asPair x)) }
    ((3:ℝ)/2 * ‖A‖) (fun x => by
      change ‖ofPair (realPairMap A (asPair x))‖ ≤ _
      calc
        _ ≤ (3:ℝ)/2 * ‖realPairMap A (asPair x)‖ := norm_le_pair _
        _ ≤ (3:ℝ)/2 * (‖A‖ * ‖asPair x‖) :=
          mul_le_mul_of_nonneg_left (realPairMap_norm_le (norm_nonneg _) A.le_opNorm _) (by norm_num)
        _ ≤ ((3:ℝ)/2 * ‖A‖) * ‖x‖ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left (pair_le_norm x) (mul_nonneg (by norm_num) (norm_nonneg _)))

theorem asPair_rotatedPairMap (A : X →L[ℝ] X) (x : RotatedJetPair X) :
    asPair (rotatedPairMap A x)=realPairMap A (asPair x) := rfl

theorem asPair_rotatedPairMap_pow (A : X →L[ℝ] X) (n : ℕ) (x : X) :
    asPair ((rotatedPairMap A ^ n) (ofPair (x,0)))=((A^[n]) x,0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ']
    change asPair (rotatedPairMap A ((rotatedPairMap A ^ n) (ofPair (x,0))))=_
    rw [asPair_rotatedPairMap,ih,realPairMap_apply,map_zero,Function.iterate_succ_apply']

theorem asPair_rotatedPairMap_residual (A : X →L[ℝ] X) (z : ℂ) (x : RotatedJetPair X) :
    asPair ((algebraMap ℂ (RotatedJetPair X →L[ℂ] RotatedJetPair X) z - rotatedPairMap A) x)
    = complexPairScale z (asPair x) - realPairMap A (asPair x) := rfl

theorem real_power_bound_of_pair_resolvent [CompleteSpace X] (A : X →L[ℝ] X)
    {r q : ℝ} (hr : 0≤r) (hrq : r<q)
    (hR : ∀ z : ℂ, r<‖z‖ →
      Function.Bijective (fun x : X×X => complexPairScale z x - realPairMap A x)) :
    ∃ C : ℝ, 1≤C ∧ ∀ (x : X) (n : ℕ), ‖(A^[n]) x‖ ≤ C*q^n*‖x‖ := by
  have hSpec (z : ℂ) (hz : r<‖z‖) : z ∈ resolventSet ℂ (rotatedPairMap A) := by
    rw [spectrum.mem_resolventSet_iff,ContinuousLinearMap.isUnit_iff_bijective]
    refine ⟨fun a b hab => asPair_injective ((hR z hz).1 ?_), fun y => ?_⟩
    · simpa only [asPair_rotatedPairMap_residual] using congrArg asPair hab
    · obtain ⟨x,hx⟩ := (hR z hz).2 (asPair y)
      refine ⟨ofPair x,asPair_injective ?_⟩
      rwa [asPair_rotatedPairMap_residual]
  obtain ⟨C,hC,hpow⟩ := power_bound_of_complex_resolvent (rotatedPairMap A) hr hrq hSpec
  have hnon (n : ℕ) : 0≤C*q^n :=
    mul_nonneg (by linarith) (pow_nonneg (hr.trans hrq.le) n)
  refine ⟨(3:ℝ)/2*C,by linarith,fun x n => ?_⟩
  have hPair (w : X) : ‖(w,(0:X))‖=‖w‖ := by simp [Prod.norm_def]
  calc
    ‖(A^[n]) x‖ = ‖asPair ((rotatedPairMap A ^ n) (ofPair (x,0)))‖ := by
      rw [asPair_rotatedPairMap_pow,hPair]
    _ ≤ ‖(rotatedPairMap A ^ n) (ofPair (x,0))‖ := pair_le_norm _
    _ ≤ ‖rotatedPairMap A ^ n‖ * ‖ofPair (x,0)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (C*q^n) * ‖ofPair (x,0)‖ := mul_le_mul_of_nonneg_right (hpow n) (norm_nonneg _)
    _ ≤ (C*q^n) * ((3:ℝ)/2*‖x‖) := by
      refine mul_le_mul_of_nonneg_left ?_ (hnon n)
      simpa only [show asPair (ofPair (x,0)) = (x,0) from rfl,hPair] using norm_le_pair (ofPair (x,0))
    _ = (3:ℝ)/2*C*q^n*‖x‖ := by ring

#print axioms real_power_bound_of_pair_resolvent
end
end FeigenbaumTangency
