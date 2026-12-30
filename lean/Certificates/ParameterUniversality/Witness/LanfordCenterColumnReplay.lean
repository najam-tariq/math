import Witness.LanfordColumnPolynomials

namespace FeigenbaumTangency

open Polynomial Set Filter Function
open scoped Polynomial BigOperators
noncomputable section

theorem lanfordWeightedCenter_HPolynomial :
    lanfordUnweight lanfordWeightedCenter=lanfordRatWiener lanfordCenterHPolynomial := by
  apply lp.ext
  funext n
  change lanfordUnweight lanfordWeightedCenter n=lanfordRatWiener lanfordCenterHPolynomial n
  rw [lanfordRatWiener_apply,lanfordCenterHPolynomial,lanfordListPolynomial_coeff]
  cases n with
  | zero =>
    rw [lanfordUnweight_zero,lanfordWeightedCenter_zero]
    exact lanford_residual_center_matches_enclosure.1.symm
  | succ n =>
    rw [lanfordUnweight_tail,lanfordWeightedCenter_tail]
    exact (lanford_residual_center_matches_enclosure.2 n).symm

theorem lanfordPolynomialUnitDirection_wiener (j : ℕ) :
    lanfordRatWiener (lanfordPolynomialUnitDirection j)=lanfordUnweight (wienerMonomial j 1) := by
  apply lp.ext
  funext n
  change lanfordRatWiener (lanfordPolynomialUnitDirection j) n =
    lanfordUnweight (wienerMonomial j 1) n
  rw [lanfordRatWiener_apply,lanfordPolynomialUnitDirection,coeff_monomial]
  cases n with
  | zero =>
    rw [lanfordUnweight_zero,wienerMonomial_apply]
    by_cases h : j=0 <;> simp [h,eq_comm]
  | succ n =>
    rw [lanfordUnweight_tail,wienerMonomial_apply]
    by_cases h : j=n+1
    · simp [h]
    · have h' : n+1≠j := Ne.symm h
      simp [h,h']

private theorem lanfordCenterHPolynomial_scale_nonzero : lanfordCenterHPolynomial.coeff 0-1≠0 := by
  have h := lanfordCenterRatScale
  rw [lanfordCenterHPolynomial,lanfordListPolynomial_coeff]
  change lanfordCenterRatScale ≠ 0
  decide +kernel

/-- The corrected polynomial's constant term is in the
weighted output coordinate. All nonconstant terms are
those of the return tangent quotient. -/
def lanfordCenterColumnHead (j : ℕ) (Q : ℚ[X]) : ℚ :=
  (if j=0 then 1+1000/3669 else 0)-(10000/3669)*Q.coeff 0

def lanfordCenterWeightedColumnPolynomial (j : ℕ) (Q : ℚ[X]) : ℚ[X] :=
  Q+C (lanfordCenterColumnHead j Q-Q.coeff 0)

theorem lanfordCenterColumn_polynomial (j : ℕ) (Q : ℚ[X])
    (h : lanfordCenteredInput*Q=
      lanfordPolynomialTangentNumerator lanfordCenterHPolynomial (lanfordPolynomialUnitDirection j)) :
    lanfordWeightedNewtonTangent lanfordWeightedCenter (wienerMonomial j 1) =
      lanfordRatWiener (lanfordCenterWeightedColumnPolynomial j Q) := by
  let η := lanfordUnweight (wienerMonomial j 1)
  let q := lanfordRatWiener Q
  have hη : η 0=if j=0 then 1/10 else 0 := by
    change lanfordUnweight (wienerMonomial j 1) 0=_
    rw [lanfordUnweight_zero,wienerMonomial_apply]
    by_cases h : j=0 <;> simp [h,eq_comm]
  unfold lanfordWeightedNewtonTangent
  dsimp only
  rw [lanfordWeightedCenter_HPolynomial,←lanfordPolynomialUnitDirection_wiener j,
    lanfordWienerReturnTangent_polynomial _ _ _ h]
  rw [lanfordPolynomialUnitDirection_wiener]
  apply lp.ext
  funext n
  change lanfordWeight (η-lanfordWienerPreconditioner (q-η)) n =
    lanfordRatWiener (lanfordCenterWeightedColumnPolynomial j Q) n
  rw [lanfordRatWiener_apply,lanfordCenterWeightedColumnPolynomial,coeff_add,coeff_C]
  cases n with
  | zero =>
    rw [lanfordWeight_zero]
    change 10*(η 0-(-(q 0-η 0)+wienerMonomial 0 ((1+(1000:ℝ)/3669)*(q 0-η 0)) 0))=_
    rw [wienerMonomial_apply,if_pos rfl,hη,show q 0 = (↑(Q.coeff 0):ℝ) from lanfordRatWiener_apply _ _]
    by_cases hj : j=0
    · simp [lanfordCenterColumnHead,hj]
      ring
    · simp [lanfordCenterColumnHead,hj]
      ring
  | succ n =>
    rw [lanfordWeight_tail]
    change η (n+1)-(-(q (n+1)-η (n+1))+
      wienerMonomial 0 ((1+(1000:ℝ)/3669)*(q 0-η 0)) (n+1))=_
    rw [wienerMonomial_apply,if_neg (by omega)]
    simp only [Nat.succ_ne_zero,if_false,add_zero,Rat.cast_zero,Rat.cast_add]
    rw [show q (n+1)=(↑(Q.coeff (n+1)):ℝ) from lanfordRatWiener_apply _ _]
    ring

/-- Existence and exact semantics of the full polynomial
for each weighted column at the center. -/
theorem exists_lanfordCenterColumn_polynomial (j : ℕ) :
    ∃ Q : ℚ[X], lanfordCenteredInput*Q=
      lanfordPolynomialTangentNumerator lanfordCenterHPolynomial (lanfordPolynomialUnitDirection j) ∧
      lanfordWeightedNewtonTangent lanfordWeightedCenter (wienerMonomial j 1) =
        lanfordRatWiener (lanfordCenterWeightedColumnPolynomial j Q) := by
  obtain ⟨Q,hQ⟩ := exists_lanfordPolynomialTangentQuotient _ _ lanfordCenterHPolynomial_scale_nonzero
  exact ⟨Q,hQ,lanfordCenterColumn_polynomial j Q hQ⟩

#print axioms lanfordCenterColumn_polynomial
#print axioms exists_lanfordCenterColumn_polynomial

end
end FeigenbaumTangency
