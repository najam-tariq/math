import NT.NetworkScience.DeletionOrdering.InternalDegreeLaw
import NT.NetworkScience.DeletionOrdering.Reversal

open Finset Filter
open scoped BigOperators Topology

namespace Newman
noncomputable section
namespace Pairing

open SubsetSample

def superType (plus : Bool) : Type3 := if plus then 1 else 2

def superRetention (plus : Bool) : Chance :=
  if plus then targeted targetPlusCut (superType plus) else uniform randomMinusCut (superType plus)

def binomialFirst (d : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (d+1), (k:ℝ)*binomialMass d k p

def binomialSecondFactorial (d : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (d+1), (k:ℝ)*((k:ℝ)-1)*binomialMass d k p

lemma internalParameter_plus : internalParameter true (superType true)=1541/2750 := by
  norm_num [internalParameter,superType,diagonalRate,poolCounts,plusNumerator,rowRate]

lemma internalParameter_minus : internalParameter false (superType false)=24/25 := by
  norm_num [internalParameter,superType,diagonalRate,poolCounts,minusNumerator,rowRate,
    Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]

lemma superRetention_plus : (superRetention true:ℝ)=9/10 := by
  simp [superRetention,superType,targeted_plus_values]

lemma superRetention_minus : (superRetention false:ℝ)=2/5 := by
  norm_num [superRetention,superType,uniform,randomMinusCut]

/-- The exact retained-law mean-excess inputs for the two supercritical
cuts. This verifies the moment inequality on the binomial law itself,
not existence of a giant in the finite configuration model. -/
theorem supercritical_moment_inputs (plus : Bool) :
    0 < binomialFirst (degree (superType plus)) (internalParameter plus (superType plus)) ∧
    1 < (superRetention plus:ℝ) *
      (binomialSecondFactorial (degree (superType plus)) (internalParameter plus (superType plus)) /
        binomialFirst (degree (superType plus)) (internalParameter plus (superType plus))) := by
  cases plus
  · rw [internalParameter_minus,superRetention_minus]
    have h : degree (superType false)=5 := rfl
    rw [h]
    norm_num [binomialFirst,binomialSecondFactorial,binomialMass,Finset.sum_range_succ,Nat.choose]
  · rw [internalParameter_plus,superRetention_plus]
    have h : degree (superType true)=3 := rfl
    rw [h]
    norm_num [binomialFirst,binomialSecondFactorial,binomialMass,Finset.sum_range_succ,Nat.choose]

#print axioms supercritical_moment_inputs

end Pairing
end
end Newman
