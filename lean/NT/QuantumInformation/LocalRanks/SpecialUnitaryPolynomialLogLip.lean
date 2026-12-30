import NT.QuantumInformation.LocalRanks.SpecialUnitaryPolynomialLimit
import NT.QuantumInformation.LocalRanks.SpecialUnitarySlopeEnergy

open Finset Matrix MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator ContDiff

namespace SeparableVolume
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
local notation "S" => specialUnitaryAlgebra J
local notation "G" => MatSU J
local notation "M" => Matrix J J ℂ
local notation "nuSU" => specialUnitaryHaar J

/-- A positive polynomial density whose logarithm is Hilbert–Schmidt Lipschitz
has the corresponding entropy bound on the actual Haar group. This is the
form stable under the intended positive convolution approximation. -/
theorem suPolynomial_logLip_entropy {n : ℕ} (c : SUPolynomialCoeffs J n) {L : ℝ}
    (hp : ∀ U : G, 0 < suPolynomialEval (J := J) (n := n) c (specialUnitaryMatrix (J := J) U))
    (hlog : ∀ U V : G,
      |Real.log (suPolynomialEval (J := J) (n := n) c (specialUnitaryMatrix (J := J) U)) -
        Real.log (suPolynomialEval (J := J) (n := n) c (specialUnitaryMatrix (J := J) V))| ≤
      L * hs (specialUnitaryMatrix U - specialUnitaryMatrix V)) :
    testEntropy nuSU (suPolynomialEval (J := J) (n := n) c ∘ specialUnitaryMatrix (J := J)) ≤
      (L^2/(Fintype.card J : ℝ)) * ∫ U : G, suPolynomialEval (J := J) (n := n) c (specialUnitaryMatrix U) ∂nuSU := by
  obtain ⟨b,hb⟩ := specialUnitary_orthonormal_frame (J := J)
  have hb' : SUFrameIsOrthonormal b := by
    intro i j
    by_cases h : i = j <;> simpa only [h, if_true, if_false] using hb i j
  let f := suPolynomialEval (J := J) (n := n) c
  have hf : ContDiff ℝ ∞ f := suPolynomialEval_contDiff (J := J) (n := n) c
  have hfc : Continuous (f ∘ specialUnitaryMatrix (J := J)) := hf.continuous.comp specialUnitaryMatrix_continuous
  have hec : Continuous (fun U : G => suEnergy b f f (specialUnitaryMatrix U)) := by
    apply continuous_finset_sum
    intro i _
    have h := (suDerive_contDiff (b i) hf).continuous.comp (specialUnitaryMatrix_continuous (J := J))
    exact h.mul h
  have hA : Continuous (fun U : G => suEnergy b f f (specialUnitaryMatrix U) / f (specialUnitaryMatrix U)) :=
    hec.div hfc (fun U => (hp U).ne')
  have hB : Continuous (fun U : G => L^2 * f (specialUnitaryMatrix U)) := continuous_const.mul hfc
  have hi : suFisher b f ≤ ∫ U : G, L^2 * f (specialUnitaryMatrix U) ∂nuSU := by
    apply integral_mono (hA.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hB.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    exact fun U => suLogLip_energy b hb' hf hp hlog U
  have hr : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  calc
    _ ≤ suFisher b f / (Fintype.card J : ℝ) := suPolynomial_logSobolev b hb' c hp
    _ ≤ (∫ U : G, L^2 * f (specialUnitaryMatrix U) ∂nuSU) / (Fintype.card J : ℝ) :=
      div_le_div_of_nonneg_right hi hr.le
    _ = _ := by rw [integral_const_mul]; ring

#print axioms suPolynomial_logLip_entropy

end
end SeparableVolume
