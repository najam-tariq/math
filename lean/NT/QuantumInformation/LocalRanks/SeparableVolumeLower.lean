import NT.QuantumInformation.LocalRanks.PauliBall
import NT.QuantumInformation.LocalRanks.SpectralBandProbability
import NT.QuantumInformation.LocalRanks.BalancedExperiment

open Finset Set Matrix MeasureTheory Filter
open scoped BigOperators Matrix ENNReal
namespace SeparableVolume
noncomputable section
set_option linter.unusedSectionVars false

variable {A D J : Type} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype J]

def frameSepVolume (m : ℕ) (e : A×D≃Fin (m+1)) : ℝ≥0∞ :=
  ((uniformSimplexChart m).prod (unitaryHaar (A×D)))
    {p : (Fin m→ℝ)×FullU A D | spectralState (completedSpectrum p.1 ∘ e) p.2∈separableDensities}

/-- Every orientation contributes on the whole spectral band. This
bound uses the exact Haar × uniform-simplex law, including the
simplex coordinate reconstructed from normalization. -/
theorem frameSepVolume_lower (m : ℕ) (hm : 0<m) (e : A×D≃Fin (m+1))
    (P : PauliFrame A J) :
    (frameSepVolume m e).toReal ≥
      ((((Fintype.card A:ℝ)^2)⁻¹)/Real.exp 1)^m/(2*(2*(m:ℝ)+1)) := by
  let s := (Fintype.card A:ℝ)
  let c := (s^2)⁻¹
  let S := {p : (Fin m→ℝ)×FullU A D | spectralState (completedSpectrum p.1 ∘ e) p.2∈separableDensities}
  let μ := (uniformSimplexChart m).prod (unitaryHaar (A×D))
  have hs : 0<s := Nat.cast_pos.mpr Fintype.card_pos
  have hc : 0<c := inv_pos.mpr (pow_pos hs _)
  have hc₁ : c≤1 := by
    have hs₁ : 1≤s := by unfold s; exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α:=A)))
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hs₁)
  have hN : Fintype.card (A×D)=m+1 := (Fintype.card_congr e).trans (Fintype.card_fin _)
  have hsubset : spectralBand m c ×ˢ (Set.univ : Set (FullU A D)) ⊆ S := by
    rintro ⟨v,U⟩ ⟨hv,_⟩
    change spectralState (completedSpectrum v∘e) U∈separableDensities
    have hz : ∑ i, (completedSpectrum v ∘ e) i=1 := by
      change (∑ i,completedSpectrum v (e i))=1
      rw [e.sum_comp]
      rw [Fin.sum_univ_succ]
      change 1-(∑ i,v i)+(∑ i,v i)=1
      ring
    apply every_orientation_separable P _ hz _ U
    intro i
    rw [hN]
    exact hv (e i)
  change _≤μ.real S
  refine (spectralBand_simple_lower hm hc hc₁).trans ?_
  have h := measureReal_mono (μ:=μ) hsubset (measure_ne_top _ _)
  simpa only [μ,Measure.real,Measure.prod_prod,measure_univ,mul_one] using h

/-- A real Pauli basis and its exact resolution are independent of
how the physical basis coordinates are enumerated. -/
def PauliFrame.relabel {B : Type} [Fintype B] [DecidableEq B]
    (P : PauliFrame A J) (e : B≃A) : PauliFrame B J where
  basis j := (P.basis j).submatrix e e
  hermitian j := by rw [Matrix.conjTranspose_submatrix,P.hermitian]
  gram j := by
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,P.gram,Matrix.submatrix_one_equiv]
  count := by rw [P.count,Fintype.card_congr e]
  completeness := by
    intro i j k l
    simp only [Matrix.submatrix_apply,P.completeness,e.injective.eq_iff,Fintype.card_congr e]

def frameFinPow2 (k : ℕ) : PauliFrame (Fin (2^k)) (Paulis k) := by
  let e : Fin (2^k)≃Qubits k := Fintype.equivOfCardEq (by rw [Fintype.card_fin,card_qubits])
  haveI : Nonempty (Qubits k) := ⟨e ⟨0,pow_pos (by decide) _⟩⟩
  exact (qubitsFrame k).relabel e

lemma real_lower_rate (s : ℝ) (hs : 1≤s) (m : ℕ) (hm : 4≤m) :
    Real.exp (-((m+1:ℕ):ℝ)*(2+2*Real.log s)) ≤
      (((s^2)⁻¹)/Real.exp 1)^m/(2*(2*(m:ℝ)+1)) := by
  have hs₀ : 0<s := zero_lt_one.trans_le hs
  have hlog : 0≤Real.log s := Real.log_nonneg hs
  have hm' : (4:ℝ)≤m := by exact_mod_cast hm
  have hm₀ : 0≤(m:ℝ) := Nat.cast_nonneg _
  have hden : 2*(2*(m:ℝ)+1)≤Real.exp ((m:ℝ)+2) := by
    calc
      _ ≤ ((m:ℝ)+2)^2/2 := by nlinarith only [sq_nonneg (m-4:ℝ),
        mul_le_mul_of_nonneg_right hm' hm₀,hm']
      _ ≤ _ := by
        simpa only [show (2:ℕ).factorial=2 by decide,Nat.cast_ofNat] using
          Real.pow_div_factorial_le_exp ((m:ℝ)+2) (by positivity) 2
  have hbase : (((s^2)⁻¹)/Real.exp 1)=Real.exp (-(2*Real.log s+1)) := by
    have he := Real.exp_log hs₀
    nth_rw 1 [← he]
    rw [← Real.exp_nat_mul,Real.exp_neg,div_eq_mul_inv,← mul_inv,← Real.exp_add]
    norm_num
  calc
    _ ≤ Real.exp ((m:ℝ)*(-(2*Real.log s+1))-((m:ℝ)+2)) := by
      apply Real.exp_le_exp.mpr
      push_cast
      linarith only [hlog]
    _ = Real.exp ((m:ℝ)*(-(2*Real.log s+1)))/Real.exp ((m:ℝ)+2) := Real.exp_sub _ _
    _ = (((s^2)⁻¹)/Real.exp 1)^m/Real.exp ((m:ℝ)+2) := by rw [hbase,← Real.exp_nat_mul]
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hden

/-- At fixed qubit size, any partner dimension b≥3 has separable
volume at least exp(−(2+2 log 2)·2b) under the source law. -/
theorem qubit_volume_exponential_lower (b : ℕ) (hb : 3≤b) :
    let m := 2*b-1
    let e : Fin 2×Fin b≃Fin (m+1) :=
      (Fintype.equivFin (Fin 2×Fin b)).trans (finCongr (by
        rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]; omega))
    (frameSepVolume m e).toReal ≥ Real.exp (-(2:ℝ)*(b:ℝ)*(2+2*Real.log 2)) := by
  dsimp only
  letI : Nonempty (Fin b) := ⟨⟨0,by omega⟩⟩
  have h := frameSepVolume_lower (m:=2*b-1) (by omega)
    ((Fintype.equivFin (Fin 2×Fin b)).trans (finCongr (by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]; omega))) (frameFinPow2 1)
  simp only [Fintype.card_fin,Nat.cast_ofNat] at h
  calc
    _ = Real.exp (-((2*b-1+1:ℕ):ℝ)*(2+2*Real.log 2)) := by
      rw [show 2*b-1+1=2*b by omega,Nat.cast_mul]
      norm_num
    _ ≤ _ := (real_lower_rate 2 (by norm_num) (2*b-1) (by omega)).trans h

/-- On balanced powers of two the lower bound matches the order of
the separately checked upper bound, with the source constant 2
inside the exponent N(2 + log N). -/
theorem balanced_power_two_volume_lower (k : ℕ) (hk : 2≤k) :
    let d := 2^k
    let hd : 0<d := pow_pos (by decide) _
    (balancedSepVolume d hd).toReal ≥
      Real.exp (-((d^2:ℕ):ℝ)*(2+Real.log ((d^2:ℕ):ℝ))) := by
  dsimp only
  let d := (2:ℕ)^k
  have hd : 0<d := pow_pos (by decide) _
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have h4 : 4≤d := by
    change 2^2≤2^k
    exact Nat.pow_le_pow_right (by decide) hk
  have hM : 4≤ChartDim d := by
    have hh : 16≤d^2 := by simpa only [pow_two,show 4*4=16 by decide] using Nat.mul_le_mul h4 h4
    unfold ChartDim
    omega
  have hb := frameSepVolume_lower (m:=ChartDim d) (by omega) (spectrumLabels d hd) (frameFinPow2 k)
  change (balancedSepVolume d hd).toReal ≥ _ at hb
  simp only [Fintype.card_fin] at hb
  have hs : (1:ℝ)≤d := by exact_mod_cast (show 1≤d by omega)
  have he := (real_lower_rate (d:ℝ) hs (ChartDim d) hM).trans hb
  rw [chart_reconstruct d hd] at he
  have hl : Real.log ((d^2:ℕ):ℝ)=2*Real.log (d:ℝ) := by
    rw [Nat.cast_pow,Real.log_pow]
    norm_num
  rw [hl]
  exact he

def qubitSepVolume (b : ℕ) (hb : 0<b) : ℝ≥0∞ :=
  frameSepVolume (2*b-1) ((Fintype.equivFin (Fin 2×Fin b)).trans (finCongr (by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]; omega)))

lemma qubitSepVolume_lower (b : ℕ) (hb : 3≤b) :
    ENNReal.ofReal (Real.exp (-(2:ℝ)*(b:ℝ)*(2+2*Real.log 2)))≤
      qubitSepVolume b (by omega) := by
  apply (ENNReal.ofReal_le_iff_le_toReal ?_).mpr
  · exact qubit_volume_exponential_lower b hb
  · unfold qubitSepVolume frameSepVolume
    exact measure_ne_top _ _

/-- Two factorizations of the same total dimension have different
probabilities in the original experiment, using the stated published
concentration input only for the balanced upper bound. -/
theorem balanced_vs_qubit_same_total (hconc : FiniteOrbitConcentration) :
    ∀ᶠ k : ℕ in atTop, ∃ (b : ℕ) (hd : 0<(2:ℕ)^k) (hb : 0<b),
      2*b=((2:ℕ)^k)^2 ∧ balancedSepVolume ((2:ℕ)^k) hd < qubitSepVolume b hb := by
  have hdtop : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hup := hdtop.eventually (balanced_volume_below_every_exponential hconc (2+2*Real.log 2))
  filter_upwards [eventually_ge_atTop (2:ℕ),hup] with k hk h
  obtain ⟨hd,h⟩ := h
  let b := (2:ℕ)^(2*k-1)
  have hb : 3≤b := by
    calc
      3 ≤ (2:ℕ)^2 := by decide
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hdim : 2*b=((2:ℕ)^k)^2 := by
    unfold b
    rw [← pow_succ',← pow_mul,show 2*k-1+1=k*2 by omega]
  refine ⟨b,hd,by omega,hdim,h.trans_le ?_⟩
  rw [← hdim,Nat.cast_mul]
  convert qubitSepVolume_lower b hb using 3 <;> ring

#print axioms frameSepVolume_lower
#print axioms qubit_volume_exponential_lower
#print axioms balanced_power_two_volume_lower
#print axioms balanced_vs_qubit_same_total
end
end SeparableVolume
