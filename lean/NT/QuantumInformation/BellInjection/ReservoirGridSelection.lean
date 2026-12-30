import NT.QuantumInformation.BellInjection.ReservoirGridBudget
import NT.QuantumInformation.BellInjection.ReservoirCutLayout
import NT.QuantumInformation.BellInjection.UniformReservoirSelection

open Finset MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal NNReal
namespace FastScramblers

abbrev ScramblingInitialLargestCut (n : ℕ) :=
  {S : Finset (Fin (n+1)) // S.card=n/2}

/-- Two types of tests (trace and entropy), both before injection
and for each combination of cut, normalized input, and time. -/
abbrev ScramblingGridIndex (n : ℕ) (Input Time : Type*) :=
  Fin 2 × (ScramblingInitialLargestCut n ⊕ (ScramblingLargestCut n × Input × Time))

theorem scrambling_grid_card_le (n : ℕ) (Input Time : Type*)
    [Fintype Input] [Nonempty Input] [Fintype Time] [Nonempty Time] :
    Fintype.card (ScramblingGridIndex n Input Time) ≤
      4*2^(n+2)*Fintype.card Input*Fintype.card Time := by
  let N := 2^(n+2)
  let K := Fintype.card Input*Fintype.card Time
  have hK : 1≤K := Nat.mul_pos Fintype.card_pos Fintype.card_pos
  have hi : Fintype.card (ScramblingInitialLargestCut n)≤N := by
    calc
      _ ≤ Fintype.card (Finset (Fin (n+1))) := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      _ = 2^(n+1) := by rw [Fintype.card_finset,Fintype.card_fin]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hf := Nat.mul_le_mul_right K (card_scrambling_largest_cuts n)
  change Fintype.card (ScramblingLargestCut n)*K≤N*K at hf
  change Fintype.card (Fin 2 × (ScramblingInitialLargestCut n ⊕ (ScramblingLargestCut n × Input × Time)))≤_
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_sum,Fintype.card_prod,Fintype.card_prod]
  change 2*(Fintype.card (ScramblingInitialLargestCut n)+Fintype.card (ScramblingLargestCut n)*K)≤_
  calc
    _ ≤ 2*(N+N*K) := Nat.mul_le_mul_left _ (Nat.add_le_add hi hf)
    _ ≤ 2*(N*K+N*K) := Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hK) _)
    _ = _ := by unfold K N; ring

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]

/-- Feed the numerical budget into the checked finite-selection
theorem. The cardinality and variance hypotheses are the actual net
count and the upper envelope of the four cut-variance estimates. -/
theorem exists_reservoir_of_grid_budget (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : I → Ω → ℝ) (n d : ℕ) (T : ℝ) (hn : 0<n) (hd : 0<d) (hT : 0≤T)
    (hmes : ∀ i,AEStronglyMeasurable (f i) μ)
    (hcard : (Fintype.card I:ℝ)≤4*2^(n+2)*(1+2*(n:ℝ)^5)^(2*d^2)*(1+T*(n:ℝ)^5))
    (hvar : ∀ i,evariance (f i) μ≤
      ENNReal.ofReal (64000*(1+(n:ℝ)*Real.log (d:ℝ))^2/(d:ℝ)^(n+1)))
    (hbudget : reservoirGridVarianceBudget n d T<1) :
    ∃ ω,∀ i,|f i ω-(∫ x,f i x ∂μ)| < ((n:ℝ)^2)⁻¹ := by
  let x : ℝ := n
  let V : ℝ := 64000*(1+x*Real.log (d:ℝ))^2/(d:ℝ)^(n+1)
  let K : ℝ := 4*2^(n+2)*(1+2*x^5)^(2*d^2)*(1+T*x^5)
  let ε : ℝ≥0 := Real.toNNReal ((x^2)⁻¹)
  have hx : 0<x := Nat.cast_pos.mpr hn
  have hε' : (ε:ℝ)=((x^2)⁻¹) := Real.coe_toNNReal _ (by positivity)
  have hεpos : 0<(ε:ℝ) := hε' ▸ (inv_pos.mpr (sq_pos_of_pos hx))
  have hε : ε≠0 := by
    intro he
    rw [he,NNReal.coe_zero] at hεpos
    exact (lt_irrefl _ hεpos)
  have hV : 0≤V := by unfold V; positivity
  have hterm (i : I) : evariance (f i) μ/(ε:ℝ≥0∞)^2≤ENNReal.ofReal (V*x^4) := by
    calc
      _ ≤ ENNReal.ofReal V/(ε:ℝ≥0∞)^2 := by gcongr; exact hvar i
      _ = _ := by
        rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_pow ε.coe_nonneg,
          ← ENNReal.ofReal_div_of_pos (sq_pos_of_pos hεpos),hε']
        congr 1
        field_simp
        <;> ring
  have hsum : (∑ i,evariance (f i) μ/(ε:ℝ≥0∞)^2)<1 := by
    calc
      _ ≤ ∑ _i : I,ENNReal.ofReal (V*x^4) := Finset.sum_le_sum (fun i _ => hterm i)
      _ = ENNReal.ofReal ((Fintype.card I:ℝ)*(V*x^4)) := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (K*(V*x^4)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (by positivity))
      _ = ENNReal.ofReal (reservoirGridVarianceBudget n d T) := by
        congr 1
        unfold K V reservoirGridVarianceBudget
        change _ = _
        ring
      _ < 1 := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : 0<(1:ℝ))).mpr hbudget
  obtain ⟨ω,hω⟩ := exists_simultaneous_of_variance_budget μ f (fun _ => ε) (fun _ => hε) hmes hsum
  exact ⟨ω,fun i => (hω i).trans_eq hε'⟩

#print axioms scrambling_grid_card_le
#print axioms exists_reservoir_of_grid_budget

end FastScramblers
