import NT.QuantumInformation.LocalRanks.SpectrumEmbedding
import NT.QuantumInformation.LocalRanks.HaarSpectralSplit

open Matrix MeasureTheory
open scoped BigOperators Matrix ENNReal
namespace SeparableVolume
noncomputable section

/-- The stronger Corollary 17 formulation, with no scalar-invariance
restriction and uniform in the finite index type. -/
def FiniteUnitaryConcentration : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J], Nonempty J → HaarConcentration J

/-- Only phase-invariant probes are needed by the archived experiment. -/
def FiniteOrbitConcentration : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J], Nonempty J → HaarOrbitConcentration J

theorem finiteOrbitConcentration_of_unitary (h : FiniteUnitaryConcentration) :
    FiniteOrbitConcentration := by
  intro J _ _ hJ f hf _ L hL hl t ht
  exact h J hJ f hf L hL hl t ht

/-- The entropy premise on the determinant-one groups is sufficient
for every size and finite tail-label type used by the original
Haar/spectrum experiment. -/
theorem finiteOrbitConcentration_of_special_entropy
    (h : ∀ (J : Type) [Fintype J] [DecidableEq J], Nonempty J → SpecialUnitaryExpEntropy J) :
    FiniteOrbitConcentration := by
  intro J _ _ hJ
  letI := hJ
  exact haarOrbitConcentration_of_special_entropy J (h J hJ)

#print axioms finiteOrbitConcentration_of_special_entropy

variable {A D : Type} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype D] [DecidableEq D] [Nonempty D]

def spectralState (lam : A×D→ℝ) (U : FullU A D) : DensityMatrix A D :=
  fullOrbit (Matrix.diagonal (fun i => (lam i:ℂ))) U

/-- Every nonflat spectrum gets the same fiber estimate for its
actual tail rank. The Haar experiment here is on the entire space,
with the tail unitary introduced by the checked right average. -/
theorem nonflat_spectrum_Haar_bound (hconc : FiniteOrbitConcentration)
    (lam : A×D→ℝ) (hlam : lam∈stdSimplex ℝ (A×D)) {ε : ℝ} (hε : 0<ε)
    (hflat : ε≤tailDeviation lam)
    (hbudget : smallNetBudget ε (Fintype.card A) (Fintype.card D) (tailSet lam).card≤1/2) :
    unitaryHaar (A×D) {U | sepDistance (spectralState lam U)=0} ≤
      ENNReal.ofReal (Real.exp (-((tailSet lam).card:ℝ)*(Fintype.card (A×D):ℝ)*ε^2/12288)) := by
  let S := tailSet lam
  have hn : 0<Fintype.card (A×D) := Fintype.card_pos
  have hcard := tail_card_lower hlam
  have hSlarge : 0<(S.card:ℝ) := ((by positivity : 0<3*(Fintype.card (A×D):ℝ)/4).trans_le hcard)
  have hSpos : 0<S.card := Nat.cast_pos.mp hSlarge
  letI : Nonempty ↥S := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp hSpos
    exact ⟨⟨i,hi⟩⟩
  have ha : (∑ i : ↥S,(lam (i:A×D))^2)≤4/(Fintype.card (A×D):ℝ) := by
    rw [Finset.sum_coe_sort S (fun i => (lam i)^2)]
    exact bounded_tail_square_sum hlam
  have hdev : ε≤∑ i : ↥S, |lam i-mean (fun j : ↥S => lam j)| := by
    rw [tail_deviation_restrict]
    exact hflat
  have hh := fullOrbit_tail_separability_bound (hconc ↥S inferInstance) hn
    (coordinateEmbedding S) (coordinateEmbedding_gram S) (outsideDiagonal S lam)
    (outsideDiagonal_mul_embedding S lam) (outsideDiagonal_hermitian S lam)
    (fun i : ↥S => lam i) hε ha hdev (by rwa [Fintype.card_coe])
  rw [Fintype.card_coe] at hh
  simpa only [spectralState,diagonal_partition S lam] using hh

#print axioms nonflat_spectrum_Haar_bound
end
end SeparableVolume
