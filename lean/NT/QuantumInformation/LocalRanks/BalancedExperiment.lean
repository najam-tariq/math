import NT.QuantumInformation.LocalRanks.SpectrumMeasurable
import NT.QuantumInformation.LocalRanks.BalancedBudget
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Matrix Finset MeasureTheory Filter Set
open scoped Matrix BigOperators Topology ENNReal
namespace SeparableVolume
noncomputable section

abbrev ChartDim (d : ℕ) := d^2-1
abbrev Chart (d : ℕ) := Fin (ChartDim d)→ℝ

lemma chart_reconstruct (d : ℕ) (hd : 0<d) : ChartDim d+1=d^2 := by
  unfold ChartDim
  have hh : 0<d^2 := pow_pos hd _
  omega

def spectrumLabels (d : ℕ) (hd : 0<d) : Fin d×Fin d ≃ Fin (ChartDim d+1) :=
  (Fintype.equivFin (Fin d×Fin d)).trans (finCongr (by
    rw [Fintype.card_prod,Fintype.card_fin,chart_reconstruct d hd,pow_two]))

def chartSpectrum (d : ℕ) (hd : 0<d) (x : Chart d) : Fin d×Fin d→ℝ :=
  completedSpectrum x ∘ spectrumLabels d hd

def balancedExperiment (d : ℕ) : Measure (Chart d×FullU (Fin d) (Fin d)) :=
  (uniformSimplexChart (ChartDim d)).prod (unitaryHaar (Fin d×Fin d))

/-- The paper's original Haar × uniform-simplex volume: the omitted
coordinate and Haar measure are realized by the checked constructions. -/
def balancedSepVolume (d : ℕ) (hd : 0<d) : ℝ≥0∞ :=
  balancedExperiment d {p | spectralState (chartSpectrum d hd p.1) p.2 ∈ separableDensities}

instance chartProbability (m : ℕ) : IsProbabilityMeasure (uniformSimplexChart m) :=
  ⟨uniformSimplexChart_univ m⟩

lemma chartSpectrum_continuous (d : ℕ) (hd : 0<d) : Continuous (chartSpectrum d hd) := by
  apply continuous_pi
  exact fun i => (continuous_apply (spectrumLabels d hd i)).comp (continuous_completedSpectrum _)

theorem balanced_finite_volume_split (hconc : FiniteOrbitConcentration)
    (d : ℕ) (hd : 0<d) {ε : ℝ} (hε : 0<ε)
    (hbud : ∀ r : ℕ,3*((d^2:ℕ):ℝ)/4≤r → smallNetBudget ε d d r≤1/2) :
    balancedSepVolume d hd ≤
      uniformSimplexChart (ChartDim d) {x | tailDeviation (completedSpectrum x)≤ε} +
      ENNReal.ofReal (Real.exp (-((d^2:ℕ):ℝ)^2*ε^2/16384)) := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  let μ := uniformSimplexChart (ChartDim d)
  let ν := unitaryHaar (Fin d×Fin d)
  let S := {p : Chart d×FullU (Fin d) (Fin d) |
    sepDistance (spectralState (chartSpectrum d hd p.1) p.2)=0}
  let bad := {x : Chart d | tailDeviation (completedSpectrum x)≤ε}
  let cutoff := ENNReal.ofReal (Real.exp (-((d^2:ℕ):ℝ)^2*ε^2/16384))
  have hbad : MeasurableSet bad :=
    measurableSet_le (measurable_tailDeviation.comp (continuous_completedSpectrum _).measurable) measurable_const
  have hσ : Continuous (fun p : Chart d×FullU (Fin d) (Fin d) => spectralState (chartSpectrum d hd p.1) p.2) := by
    have hD : Continuous (fun p : Chart d×FullU (Fin d) (Fin d) =>
        Matrix.diagonal (fun i => (chartSpectrum d hd p.1 i:ℂ))) := by
      apply Continuous.matrix_diagonal
      apply continuous_pi
      exact fun i => Complex.continuous_ofReal.comp
        ((continuous_apply i).comp ((chartSpectrum_continuous d hd).comp continuous_fst))
    have hU : Continuous (fun p : Chart d×FullU (Fin d) (Fin d) => (p.2:DensityMatrix (Fin d) (Fin d))) :=
      continuous_subtype_val.comp continuous_snd
    exact (hU.matrix_mul hD).matrix_mul hU.matrix_conjTranspose
  have hS : MeasurableSet S := measurableSet_eq_fun (continuous_sepDistance.comp hσ).measurable measurable_const
  have hsub : balancedSepVolume d hd≤(μ.prod ν) S :=
    measure_mono fun _ h => sepDistance_eq_zero_on_separable _ h
  refine hsub.trans ?_
  rw [Measure.prod_apply hS]
  have hpoint : ∀ᵐ x ∂μ, ν (Prod.mk x ⁻¹' S)≤bad.indicator (fun _ => (1:ℝ≥0∞)) x+cutoff := by
    have hz : ∀ᵐ x ∂μ,x∈simplexBody (ChartDim d) 1 := by
      rw [ae_iff]
      change uniformSimplexChart (ChartDim d) (simplexBody (ChartDim d) 1)ᶜ=0
      rw [uniformSimplexChart,Measure.smul_apply,Measure.restrict_apply' (measurable_simplexBody _ _),
        Set.compl_inter_self,measure_empty,smul_zero]
    filter_upwards [hz] with x hx
    by_cases hb : x∈bad
    · rw [indicator_of_mem hb]
      exact (measure_mono (Set.subset_univ _)).trans (by rw [measure_univ]; exact le_self_add)
    · rw [indicator_of_notMem hb,zero_add]
      let lam := chartSpectrum d hd x
      have hlam : lam∈stdSimplex ℝ (Fin d×Fin d) :=
        simplex_reindex _ (completedSpectrum_simplex hx)
      have hdev : ε≤tailDeviation lam := by
        change ε≤tailDeviation (completedSpectrum x∘spectrumLabels d hd)
        rw [tailDeviation_reindex]
        exact (lt_of_not_ge hb).le
      have hlarge := tail_card_lower hlam
      have hN : Fintype.card (Fin d×Fin d)=d^2 := by simp [Fintype.card_prod,pow_two]
      change 3*(Fintype.card (Fin d×Fin d):ℝ)/4≤((tailSet lam).card:ℝ) at hlarge
      rw [hN] at hlarge
      have h := nonflat_spectrum_Haar_bound hconc lam hlam hε hdev (by simpa only [Fintype.card_fin] using hbud _ hlarge)
      rw [hN] at h
      apply h.trans
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have he : 0≤((d^2:ℕ):ℝ)*ε^2 := by positivity
      have hm := mul_le_mul_of_nonneg_right hlarge he
      nlinarith only [hm]
  refine (lintegral_mono_ae hpoint).trans_eq ?_
  rw [lintegral_add_left (measurable_const.indicator hbad),lintegral_indicator_const hbad (1:ℝ≥0∞),
    lintegral_const,measure_univ,mul_one,one_mul]

/-- The assembled upper bound for the actual normalized chart × Haar
experiment. The published unitary concentration inequality is an
explicit hypothesis, and the simplex step uses no such hypothesis. -/
theorem balanced_volume_two_scale (hconc : FiniteOrbitConcentration) :
    ∀ᶠ d : ℕ in atTop, ∃ hd : 0<d,
      balancedSepVolume d hd≤
        ENNReal.ofReal (Real.exp (-((d^2:ℕ):ℝ)*Real.log ((d^2:ℕ):ℝ)/128))+
        ENNReal.ofReal (Real.exp (-((d^2:ℕ):ℝ)^(7/4:ℝ)/16384)) := by
  have hdtop : Tendsto (fun d : ℕ => ChartDim d) atTop atTop := by
    unfold ChartDim
    apply tendsto_atTop_atTop.mpr
    intro m
    refine ⟨m+2,fun d hd => ?_⟩
    have h : d≤d^2 := by
      have h₁ : 1≤d := by omega
      simpa [pow_two] using Nat.mul_le_mul_left d h₁
    omega
  filter_upwards [eventually_gt_atTop (0:ℕ),balanced_smallNetBudget,hdtop.eventually flatTail_superexponential]
    with d hd hbud hflat
  refine ⟨hd,?_⟩
  have hflat' := hflat
  have heq := chart_reconstruct d hd
  have ht := congrArg tailTolerance heq
  have hrhs := congrArg (fun n : ℕ => ENNReal.ofReal (Real.exp (-(n:ℝ)*Real.log (n:ℝ)/128))) heq
  dsimp only at hrhs
  rw [ht,hrhs] at hflat'
  have h := balanced_finite_volume_split hconc d hd
    (show 0<tailTolerance (d^2) from Real.rpow_pos_of_pos (by positivity) _) hbud
  refine h.trans (add_le_add hflat' ?_)
  have hN : 0<((d^2:ℕ):ℝ) := by positivity
  have he : ((d^2:ℕ):ℝ)^2*(tailTolerance (d^2))^2=((d^2:ℕ):ℝ)^(7/4:ℝ) := by
    unfold tailTolerance
    rw [← Real.rpow_natCast ((d^2:ℕ):ℝ) 2,← Real.rpow_mul_natCast hN.le (-(1/8:ℝ)) 2,
      ← Real.rpow_add hN]
    norm_num
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  nlinarith only [he]

lemma balancedSize_tendsto : Tendsto (fun d : ℕ => ((d^2:ℕ):ℝ)) atTop atTop := by
  simp only [Nat.cast_pow]
  exact (tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp tendsto_natCast_atTop_atTop

/-- A superexponential upper bound in the composite dimension, on
the original product measure and subject to the stated Haar input. -/
theorem balanced_volume_superexponential (hconc : FiniteOrbitConcentration) :
    ∀ᶠ d : ℕ in atTop, ∃ hd : 0<d,
      balancedSepVolume d hd≤
        ENNReal.ofReal (Real.exp (-((d^2:ℕ):ℝ)*Real.log ((d^2:ℕ):ℝ)/256)) := by
  have hlo := balancedSize_tendsto.eventually
    ((isLittleO_log_rpow_atTop (by norm_num : 0<(3/4:ℝ))).def (by norm_num : 0<(1/128:ℝ)))
  have hln := (Real.tendsto_log_atTop.comp balancedSize_tendsto).eventually_ge_atTop 256
  filter_upwards [balanced_volume_two_scale hconc,hlo,hln] with d h hl hln
  obtain ⟨hd,h⟩ := h
  refine ⟨hd,h.trans ?_⟩
  let n := ((d^2:ℕ):ℝ)
  have hn : 0<n := Nat.cast_pos.mpr (pow_pos hd _)
  have hn₁ : 1≤n := by unfold n; exact_mod_cast (show 1≤d^2 by simpa using pow_pos hd 2)
  have hlog : 256≤Real.log n := hln
  change ‖Real.log n‖ ≤ 1/128 * ‖n^(3/4:ℝ)‖ at hl
  rw [Real.norm_of_nonneg (Real.log_nonneg hn₁),Real.norm_of_nonneg (Real.rpow_nonneg hn.le _)] at hl
  have hmul : n*n^(3/4:ℝ)=n^(7/4:ℝ) := by
    nth_rw 1 [← Real.rpow_one n]
    rw [← Real.rpow_add hn]
    norm_num
  have ht : Real.exp (-n^(7/4:ℝ)/16384)≤Real.exp (-n*Real.log n/128) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left hl hn.le
    rw [← mul_assoc,mul_comm n (1/128:ℝ),mul_assoc (1/128:ℝ) n,hmul] at hh
    linarith only [hh]
  change ENNReal.ofReal (Real.exp (-n*Real.log n/128))+
    ENNReal.ofReal (Real.exp (-n^(7/4:ℝ)/16384))≤_
  rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have h₀ : 1≤n*Real.log n/256 := by
    have hh := mul_le_mul_of_nonneg_left hlog hn.le
    nlinarith only [hh,hn₁]
  calc
    _ ≤ 2*Real.exp (-n*Real.log n/128) := by linarith only [ht]
    _ ≤ Real.exp (n*Real.log n/256)*Real.exp (-n*Real.log n/128) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      have h' := Real.add_one_le_exp (n*Real.log n/256)
      linarith only [h',h₀]
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Consequently this balanced subsequence cannot have a positive
finite exponential scale, under the same published concentration
input. This uses no convention about the logarithm at probability zero. -/
theorem balanced_volume_below_every_exponential (hconc : FiniteOrbitConcentration) (C : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∃ hd : 0<d,
      balancedSepVolume d hd<ENNReal.ofReal (Real.exp (-C*((d^2:ℕ):ℝ))) := by
  have hln := (Real.tendsto_log_atTop.comp balancedSize_tendsto).eventually_gt_atTop (256*C)
  filter_upwards [balanced_volume_superexponential hconc,hln] with d h hl
  obtain ⟨hd,h⟩ := h
  refine ⟨hd,h.trans_lt ?_⟩
  apply (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr
  apply Real.exp_lt_exp.mpr
  change 256*C<Real.log ((d^2:ℕ):ℝ) at hl
  have hh := mul_lt_mul_of_pos_left hl (show 0<((d^2:ℕ):ℝ) by positivity)
  linarith only [hh]

#print axioms balanced_finite_volume_split
#print axioms balanced_volume_two_scale
#print axioms balanced_volume_below_every_exponential
end
end SeparableVolume
