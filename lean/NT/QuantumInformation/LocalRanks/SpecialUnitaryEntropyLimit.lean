import NT.QuantumInformation.LocalRanks.SpecialUnitaryPolynomialLogLip
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.ContinuousMap.Compact

open BoundedContinuousFunction Filter Matrix MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator Topology ContDiff

namespace SeparableVolume
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
local notation "G" => MatSU J
local notation "B" => G →ᵇ ℝ
local notation "nuSU" => specialUnitaryHaar J

omit [Nonempty J] in
/-- Entropy is continuous on bounded continuous tests in uniform norm.
The scalar function `x log x` is continuous even at zero. -/
theorem suEntropy_continuous : Continuous (fun f : B => testEntropy nuSU f) := by
  let φ : C(ℝ,ℝ) := ⟨fun x => x * Real.log x, Real.continuous_mul_log⟩
  let e := ContinuousMap.isometryEquivBoundedOfCompact G ℝ
  let T (f : B) : B := e (φ.comp (e.symm f))
  have hT : Continuous T := e.continuous.comp ((ContinuousMap.continuous_postcomp φ).comp e.symm.continuous)
  have h := ((suMean (J := J)).continuous.comp hT).sub
    (Real.continuous_mul_log.comp (suMean (J := J)).continuous)
  convert h using 1
  funext f
  change (∫ U, f U * Real.log (f U) ∂nuSU) -
      Real.log (∫ U, f U ∂nuSU) * (∫ U, f U ∂nuSU) =
    (∫ U, f U * Real.log (f U) ∂nuSU) - (∫ U, f U ∂nuSU) * Real.log (∫ U, f U ∂nuSU)
  rw [mul_comm (Real.log _) _]

/-- Uniform approximation by positive polynomials with the same logarithmic
Lipschitz bound passes the checked polynomial entropy inequality to the limit. -/
theorem suLogLip_entropy_of_poly_tendsto (p : B) (L : ℝ) (n : ℕ → ℕ)
    (c : (k : ℕ) → SUPolynomialCoeffs J (n k))
    (hT : Tendsto (fun k => suPolynomialRestriction (J := J) (n k) (c k)) atTop (𝓝 p))
    (hp : ∀ (k : ℕ) (U : G), 0 < suPolynomialRestriction (J := J) (n k) (c k) U)
    (hlog : ∀ (k : ℕ) (U V : G),
      |Real.log (suPolynomialRestriction (J := J) (n k) (c k) U) -
        Real.log (suPolynomialRestriction (J := J) (n k) (c k) V)| ≤
      L * hs (specialUnitaryMatrix U - specialUnitaryMatrix V)) :
    testEntropy nuSU p ≤ (L^2/(Fintype.card J : ℝ)) * ∫ U : G, p U ∂nuSU := by
  have hl := (suEntropy_continuous (J := J)).continuousAt.tendsto.comp hT
  have hr := (((suMean (J := J)).continuous.continuousAt (x := p)).tendsto.comp hT).const_mul
    (L^2/(Fintype.card J : ℝ))
  exact le_of_tendsto_of_tendsto hl hr (Eventually.of_forall fun k =>
    suPolynomial_logLip_entropy (J := J) (n := n k) (c k) (hp k) (hlog k))

/-- The remaining approximation question uses the actual group and chordal
Hilbert–Schmidt distance, and requires no control of ambient derivatives. -/
def SUPositivePolynomialApprox (J : Type*) [Fintype J] [DecidableEq J] : Prop :=
  ∀ (p : (MatSU J) →ᵇ ℝ) (L : ℝ), 0 ≤ L → (∀ U, 0 < p U) →
    (∀ U V, |Real.log (p U) - Real.log (p V)| ≤ L * hs (specialUnitaryMatrix U - specialUnitaryMatrix V)) →
    ∃ (n : ℕ → ℕ) (c : (k : ℕ) → SUPolynomialCoeffs J (n k)),
      Tendsto (fun k => suPolynomialRestriction (J := J) (n k) (c k)) atTop (𝓝 p) ∧
      (∀ k U, 0 < suPolynomialRestriction (J := J) (n k) (c k) U) ∧
      ∀ k U V, |Real.log (suPolynomialRestriction (J := J) (n k) (c k) U) -
        Real.log (suPolynomialRestriction (J := J) (n k) (c k) V)| ≤
        L * hs (specialUnitaryMatrix U - specialUnitaryMatrix V)

/-- The single remaining approximation statement would discharge the exact
exponential entropy input used by the archived Haar concentration proof. -/
theorem specialUnitaryExpEntropy_of_positive_poly_approx (hA : SUPositivePolynomialApprox J) :
    SpecialUnitaryExpEntropy J := by
  intro f hf L hL hlip t ht
  let p : B := BoundedContinuousFunction.mkOfCompact ⟨fun U => Real.exp (t * f U),
    Real.continuous_exp.comp (continuous_const.mul hf)⟩
  have hpos (U : G) : 0 < p U := Real.exp_pos _
  have hlog (U V : G) : |Real.log (p U) - Real.log (p V)| ≤
      (t*L) * hs (specialUnitaryMatrix U - specialUnitaryMatrix V) := by
    change |Real.log (Real.exp (t*f U)) - Real.log (Real.exp (t*f V))| ≤ _
    rw [Real.log_exp, Real.log_exp, ← mul_sub, abs_mul, abs_of_pos ht, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlip U V) ht.le
  obtain ⟨n,c,hn,hp,hc⟩ := hA p (t*L) (mul_nonneg ht.le hL.le) hpos hlog
  have h := suLogLip_entropy_of_poly_tendsto (J := J) p (t*L) n c hn hp hc
  change testEntropy nuSU (fun U => Real.exp (t*f U)) ≤
    ((t*L)^2/(Fintype.card J : ℝ)) * mgf f nuSU t at h
  rw [exponentialEntropy_eq]
  change testEntropy nuSU (fun U => Real.exp (t*f U)) ≤ _
  have hcoeff : (t*L)^2/(Fintype.card J : ℝ) ≤ (3*L^2/(Fintype.card J : ℝ))*t^2 := by
    have hr : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hr.le
    nlinarith only [mul_nonneg (sq_nonneg L) (sq_nonneg t)]
  exact h.trans (mul_le_mul_of_nonneg_right hcoeff (integral_nonneg (fun U => (Real.exp_pos (t*f U)).le)))

#print axioms suEntropy_continuous
#print axioms suLogLip_entropy_of_poly_tendsto
#print axioms specialUnitaryExpEntropy_of_positive_poly_approx

end
end SeparableVolume
