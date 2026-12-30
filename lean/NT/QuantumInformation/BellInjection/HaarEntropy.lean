import NT.QuantumInformation.BellInjection.EntropySpectrum
import NT.QuantumInformation.BellInjection.HaarTraceLipschitz
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open Finset Matrix MeasureTheory
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
namespace FastScramblers
noncomputable section

variable {A B X : Type*} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B]
variable [Fintype X] [DecidableEq X] [Nonempty X]

lemma trace_outer_self_size {I : Type*} [Fintype I] [DecidableEq I] (v : I → ℂ) :
    Matrix.trace (outer v v) = (euclideanSize v:ℂ)^2 := by
  rw [← dotProduct_self_euclideanSize]
  unfold Matrix.trace
  change (∑ i,v i * star (v i)) = ∑ i,star (v i)*v i
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma traceOutRight_outer_posSemidef (v : A×B → ℂ) :
    (traceOutRight (outer v v)).PosSemidef := by
  let L : Matrix A B ℂ := fun a b => v (a,b)
  exact Matrix.posSemidef_self_mul_conjTranspose L

lemma haarOutputCut_posSemidef (W : Matrix (A×B) X ℂ) (ξ : ComplexUnitSphere X) :
    (haarOutputCut W ξ).PosSemidef :=
  traceOutRight_outer_posSemidef (W *ᵥ sphereCoordinates X ξ)

lemma haarOutputCut_trace_one [DecidableEq B] (W : Matrix (A×B) X ℂ) (hW : Wᴴ*W=1)
    (ξ : ComplexUnitSphere X) : Matrix.trace (haarOutputCut W ξ)=1 := by
  unfold haarOutputCut
  rw [traceOutRight_trace,trace_outer_self_size,euclideanSize_mulVec_of_gram _ hW,
    sphereCoordinates_size,Complex.ofReal_one,one_pow]

lemma continuous_vonNeumannEntropy_density {T : Type*} [TopologicalSpace T]
    (M : T → Matrix A A ℂ) (hc : Continuous M)
    (hp : ∀ t,(M t).PosSemidef) (ht : ∀ t,(M t).trace=1) :
    Continuous (fun t => vonNeumannEntropy (M t)) := by
  letI : CStarAlgebra (Matrix A A ℂ) := {}
  have hC : Continuous (fun t => cfc Real.negMulLog (M t)) :=
    (continuousOn_cfc (p := IsSelfAdjoint) (Matrix A A ℂ) (s := Set.Icc (0:ℝ) 1) isCompact_Icc
      Real.negMulLog Real.continuous_negMulLog.continuousOn).comp_continuous hc
        (fun t => ⟨(hp t).isHermitian,density_spectrum_subset (hp t) (ht t)⟩)
  have hentry (i j : A) : Continuous (fun t => (cfc Real.negMulLog (M t)) i j) :=
    continuous_pi_iff.mp (continuous_pi_iff.mp hC i) j
  exact Complex.continuous_re.comp (continuous_finset_sum _ (fun i _ => hentry i i))

lemma continuous_haarOutputCut (W : Matrix (A×B) X ℂ) : Continuous (haarOutputCut W) :=
  continuous_pi (fun i => continuous_pi (fun j => continuous_haarOutputCut_entry W i j))

def haarCutPurity (W : Matrix (A×B) X ℂ) (ξ : ComplexUnitSphere X) : ℝ :=
  (squareTrace (haarOutputCut W ξ)).re

lemma continuous_haarCutPurity (W : Matrix (A×B) X ℂ) : Continuous (haarCutPurity W) :=
  Complex.continuous_re.comp (continuous_haar_sqtrace W)

/-- Eq. (2), first identity, in real purities for subsequent entropy and
probability estimates. -/
theorem complexHaar_expected_real_cut_purity (W : Matrix (A×B) X ℂ) :
    (∫ ξ,haarCutPurity W ξ ∂complexHaarInput X) =
      ((Fintype.card X:ℝ)/(Fintype.card X+1:ℕ))*
        ((squareTrace (traceOutRight (averageIsometryOutput W))).re+
          (squareTrace (traceOutLeft (averageIsometryOutput W))).re) := by
  let f := fun ξ => squareTrace (haarOutputCut W ξ)
  have hf := integrable_haar_continuous (continuous_haar_sqtrace W)
  have he : (∫ ξ,haarCutPurity W ξ ∂complexHaarInput X) =
      (∫ ξ,f ξ ∂complexHaarInput X).re :=
    integral_re hf
  rw [he]
  have hp := complexHaar_expected_cut_purity W
  change (∫ ξ,f ξ ∂complexHaarInput X)=_ at hp
  rw [hp]
  rw [show ((Fintype.card X:ℂ)/(Fintype.card X+1:ℕ)) =
    Complex.ofReal ((Fintype.card X:ℝ)/(Fintype.card X+1:ℕ)) by
      rw [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast]]
  rw [Complex.re_ofReal_mul,Complex.add_re]

/-- The source's Jensen step for the actual entropy, on the same Haar
measure as the exact purity formula. This is a bound on the expectation
of the absolute deficit since each density has entropy at most log |A|. -/
theorem complexHaar_expected_entropyDeficit [DecidableEq B] (W : Matrix (A×B) X ℂ) (hW : Wᴴ*W=1) :
    (∫ ξ,Real.log (Fintype.card A:ℝ)-vonNeumannEntropy (haarOutputCut W ξ) ∂complexHaarInput X)
      ≤ Real.log ((Fintype.card A:ℝ)*(∫ ξ,haarCutPurity W ξ ∂complexHaarInput X)) := by
  let μ := complexHaarInput X
  let N : ℝ := Fintype.card A
  let f := fun ξ => N*haarCutPurity W ξ
  let g := fun ξ => Real.log N-vonNeumannEntropy (haarOutputCut W ξ)
  have hN : 0<N := Nat.cast_pos.mpr Fintype.card_pos
  have hcut ξ := haarOutputCut_posSemidef W ξ
  have hnorm ξ := haarOutputCut_trace_one W hW ξ
  have hf₁ (ξ : ComplexUnitSphere X) : 1 ≤ f ξ := by
    have h := density_purity_lower (hcut ξ).isHermitian (hnorm ξ)
    have h' := (div_le_iff₀ hN).mp h
    change 1 ≤ N*haarCutPurity W ξ
    change 1 ≤ haarCutPurity W ξ*N at h'
    simpa only [mul_comm N (haarCutPurity W ξ)] using h'
  have hf : Continuous f := continuous_const.mul (continuous_haarCutPurity W)
  have hlog : Continuous (fun ξ => Real.log (f ξ)) :=
    hf.log (fun ξ => (zero_lt_one.trans_le (hf₁ ξ)).ne')
  have hg : Continuous g := continuous_const.sub
    (continuous_vonNeumannEntropy_density _ (continuous_haarOutputCut W) hcut hnorm)
  have hfint := integrable_haar_real_continuous hf
  have hlogint := integrable_haar_real_continuous hlog
  have hconc : ConcaveOn ℝ (Set.Ici (1:ℝ)) Real.log :=
    strictConcaveOn_log_Ioi.concaveOn.subset
      (fun x hx => show 0<x from zero_lt_one.trans_le (show 1≤x from hx)) (convex_Ici _)
  calc
    _ ≤ ∫ ξ,Real.log (f ξ) ∂μ := integral_mono (integrable_haar_real_continuous hg) hlogint
      (fun ξ => by
        have hp : 0 < haarCutPurity W ξ := by
          have h := hf₁ ξ
          change 1 ≤ N*haarCutPurity W ξ at h
          by_contra! hn
          nlinarith [mul_nonpos_of_nonneg_of_nonpos hN.le hn]
        rw [show f ξ=N*haarCutPurity W ξ from rfl,Real.log_mul hN.ne' hp.ne']
        have h := (vonNeumannEntropy_bounds (hcut ξ) (hnorm ξ)).1
        change -Real.log (haarCutPurity W ξ) ≤ _ at h
        change Real.log N-vonNeumannEntropy (haarOutputCut W ξ) ≤ _
        linarith)
    _ ≤ Real.log (∫ ξ,f ξ ∂μ) :=
      hconc.le_map_integral (Real.continuousOn_log.mono (fun x hx =>
        (show 0<x from zero_lt_one.trans_le (show 1≤x from hx)).ne')) isClosed_Ici
          (Filter.Eventually.of_forall hf₁) hfint hlogint
    _ = _ := congrArg Real.log (integral_const_mul N (haarCutPurity W))

#print axioms complexHaar_expected_real_cut_purity
#print axioms complexHaar_expected_entropyDeficit

end
end FastScramblers
