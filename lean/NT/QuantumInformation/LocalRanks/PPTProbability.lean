import NT.QuantumInformation.LocalRanks.PPTHaarBound

open Matrix Finset Set MeasureTheory Filter
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder ENNReal Topology
namespace SeparableVolume
noncomputable section
set_option linter.unusedSectionVars false

variable {A D : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype D] [DecidableEq D] [Nonempty D]

def scaledWeights (lam : A×D→ℝ) : A×D→ℝ :=
  fun i => (Fintype.card (A×D):ℝ)*lam i-1

lemma scaledWeights_sum (lam : A×D→ℝ) (h : ∑ i,lam i=1) :
    ∑ i,scaledWeights lam i=0 := by
  unfold scaledWeights
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,h,mul_one,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,sub_self]

lemma orbit_scaledWeights (lam : A×D→ℝ) (U : FullU A D) :
    fullOrbit (Matrix.diagonal (fun i => (scaledWeights lam i:ℂ))) U =
      (Fintype.card (A×D):ℂ) • spectralState lam U-1 := by
  have he :
      Matrix.diagonal (fun i => (scaledWeights lam i:ℂ)) =
        (Fintype.card (A×D):ℂ) • Matrix.diagonal (fun i => (lam i:ℂ))-1 := by
    ext i j
    by_cases h : i=j
    · subst j
      simp [scaledWeights,Matrix.smul_apply,smul_eq_mul]
    · simp [Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_apply_ne,Matrix.one_apply_ne,h]
  unfold fullOrbit spectralState
  rw [he,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,matU_cogram]
  rfl

theorem ppt_of_good_norm (lam : A×D→ℝ) (U : FullU A D)
    (h : ‖partialTranspose (fullOrbit (Matrix.diagonal (fun i => (scaledWeights lam i:ℂ))) U)‖≤2/3) :
    (partialTranspose (spectralState lam U)).PosSemidef := by
  let W := partialTranspose (fullOrbit (Matrix.diagonal (fun i => (scaledWeights lam i:ℂ))) U)
  have hdiag : (Matrix.diagonal (fun i => (scaledWeights lam i:ℂ))).IsHermitian := by
    apply Matrix.isHermitian_diagonal_of_self_adjoint
    funext i
    simp
  have hW : W.IsHermitian := by
    unfold Matrix.IsHermitian W
    rw [partialTranspose_adjoint,(fullOrbit_hermitian _ hdiag U).eq]
  have hbridge : (1:DensityMatrix A D)+W=(Fintype.card (A×D):ℂ) • partialTranspose (spectralState lam U) := by
    unfold W
    rw [orbit_scaledWeights,partialTranspose_sub,partialTranspose_one,add_comm,sub_add_cancel]
    rfl
  have hpos := positive_identity_shift W hW (c:=1) (h.trans (by norm_num))
  rw [Complex.ofReal_one,one_smul,hbridge] at hpos
  have hn : 0≤(Fintype.card (A×D):ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.zero_le_real]
    positivity
  have hn₀ : (Fintype.card (A×D):ℂ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simpa only [inv_smul_smul₀ hn₀] using hpos.smul hn

def balancedPPTVolume (d : ℕ) (hd : 0<d) : ℝ≥0∞ :=
  balancedExperiment d {p | (partialTranspose (spectralState (chartSpectrum d hd p.1) p.2)).PosSemidef}

/-- A separate exponential lower bound for PPT under the same
spectral ensemble. On the band of radius 1/100 the good Haar fiber
has probability at least one half. -/
theorem balanced_ppt_exponential_lower (hconc : FiniteOrbitConcentration)
    (d : ℕ) (hd : 3≤d) :
    ENNReal.ofReal (Real.exp (-((d^2:ℕ):ℝ)*(3+2*Real.log 10)))≤
      balancedPPTVolume d (by omega) := by
  have hd₀ : 0<d := by omega
  letI : Nonempty (Fin d) := ⟨⟨0,hd₀⟩⟩
  let m := ChartDim d
  let μ := uniformSimplexChart m
  let ν := unitaryHaar (Fin d×Fin d)
  let B := spectralBand m (1/100)
  let lamOf := chartSpectrum d hd₀
  let SZ := fun p : Chart d×FullU (Fin d) (Fin d) =>
    partialTranspose (fullOrbit
      (Matrix.diagonal (fun i => (scaledWeights (lamOf p.1) i:ℂ))) p.2)
  let G := {p : Chart d×FullU (Fin d) (Fin d) | p.1∈B ∧ ‖SZ p‖≤2/3}
  have hB : MeasurableSet B := by
    have hN (i : Fin (m+1)) :
        Continuous (fun v : Fin m→ℝ => |(((m+1:ℕ):ℝ)*completedSpectrum v i)-1|) :=
      ((continuous_const.mul ((continuous_apply i).comp (continuous_completedSpectrum m))).sub
        continuous_const).abs
    have h : B=⋂ i : Fin (m+1),{v : Fin m→ℝ |
          |(((m+1:ℕ):ℝ)*completedSpectrum v i)-1|≤1/100} := by
      ext v
      simp [B,spectralBand,m]
    rw [h]
    exact MeasurableSet.iInter fun i => measurableSet_le (hN i).measurable measurable_const
  have hSZ : Continuous SZ := by
    have hD : Continuous (fun p : Chart d×FullU (Fin d) (Fin d) =>
        Matrix.diagonal (fun i => (scaledWeights (lamOf p.1) i:ℂ))) := by
      apply Continuous.matrix_diagonal
      apply continuous_pi
      intro i
      exact Complex.continuous_ofReal.comp ((continuous_const.mul
        ((continuous_apply i).comp ((chartSpectrum_continuous d hd₀).comp continuous_fst))).sub
        continuous_const)
    have hU : Continuous (fun p : Chart d×FullU (Fin d) (Fin d) => (p.2:DensityMatrix (Fin d) (Fin d))) :=
      continuous_subtype_val.comp continuous_snd
    exact continuous_partialTranspose.comp ((hU.matrix_mul hD).matrix_mul hU.matrix_conjTranspose)
  have hG : MeasurableSet G := (hB.preimage measurable_fst).inter
    (measurableSet_le hSZ.norm.measurable measurable_const)
  have hsub : (μ.prod ν) G ≤ balancedPPTVolume d hd₀ :=
    measure_mono fun p hp => ppt_of_good_norm (lamOf p.1) p.2 hp.2
  have hz : ∀ᵐ x ∂μ,x∈simplexBody m 1 := by
    rw [ae_iff]
    change uniformSimplexChart m (simplexBody m 1)ᶜ=0
    rw [uniformSimplexChart,Measure.smul_apply,Measure.restrict_apply' (measurable_simplexBody _ _),
      Set.compl_inter_self,measure_empty,smul_zero]
  have hpoint : ∀ᵐ x ∂μ, B.indicator (fun _ => ((2:ℝ≥0∞)⁻¹)) x≤ν (Prod.mk x ⁻¹' G) := by
    filter_upwards [hz] with x hx
    by_cases hb : x∈B
    · rw [indicator_of_mem hb]
      let lam := lamOf x
      have hlam : lam∈stdSimplex ℝ (Fin d×Fin d) :=
        simplex_reindex _ (completedSpectrum_simplex hx)
      have hw := scaledWeights_sum lam hlam.2
      have hN : Fintype.card (Fin d×Fin d)=m+1 := by
        rw [Fintype.card_prod,Fintype.card_fin,chart_reconstruct d hd₀,pow_two]
      have hband (i : Fin d×Fin d) : |scaledWeights lam i|≤1/100 := by
        unfold scaledWeights lam lamOf chartSpectrum
        rw [hN]
        exact hb (spectrumLabels d hd₀ i)
      have hh := partialTranspose_orbit_norm_good (hconc (Fin d×Fin d) inferInstance)
        (scaledWeights lam) hw hband
      have hs : {U | ‖partialTranspose
          (fullOrbit (Matrix.diagonal (fun i => (scaledWeights lam i:ℂ))) U)‖≤2/3} =
          Prod.mk x ⁻¹' G := by
        ext U
        change ‖SZ (x,U)‖≤2/3 ↔ x∈B ∧ ‖SZ (x,U)‖≤2/3
        simp only [hb,true_and]
      rw [hs] at hh
      refine le_trans ?_ hh
      have hNpos : (1:ℝ)≤Fintype.card (Fin d×Fin d) := by
        exact_mod_cast (Fintype.card_pos (α:=Fin d×Fin d))
      have hexp : Real.exp (-(Fintype.card (Fin d×Fin d):ℝ))≤1/2 := by
        rw [Real.exp_neg,one_div,inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
        have h := Real.add_one_le_exp (Fintype.card (Fin d×Fin d):ℝ)
        linarith only [h,hNpos]
      have he : ENNReal.ofReal (Real.exp (-(Fintype.card (Fin d×Fin d):ℝ)))≤(2:ℝ≥0∞)⁻¹ := by
        simpa only [one_div,ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2),ENNReal.ofReal_ofNat]
          using ENNReal.ofReal_le_ofReal hexp
      have hh' := tsub_le_tsub_left he (1:ℝ≥0∞)
      norm_num at hh' ⊢
      exact hh'
    · rw [indicator_of_notMem hb]
      exact bot_le
  have hP : (2:ℝ≥0∞)⁻¹*μ B≤(μ.prod ν) G := by
    rw [Measure.prod_apply hG]
    have he := lintegral_mono_ae hpoint
    rw [lintegral_indicator_const hB] at he
    exact he
  have h4 : 4≤m := by
    unfold m ChartDim
    have hh : 9≤d^2 := by simpa only [pow_two,show 3*3=9 by decide] using Nat.mul_le_mul hd hd
    omega
  have hlreal := real_lower_rate 10 (by norm_num) m h4
  have hh : ((((10:ℝ)^2)⁻¹)/Real.exp 1)^m/(2*(2*(m:ℝ)+1)) ≤ (μ B).toReal := by
    have h := spectralBand_simple_lower (m:=m) (by omega) (c:=1/100) (by norm_num) (by norm_num)
    simpa only [show ((10:ℝ)^2)⁻¹=1/100 by norm_num,μ,B,Measure.real] using h
  have hbase := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ B)).mpr (hlreal.trans hh)
  have hdim : m+1=d^2 := chart_reconstruct d hd₀
  have hn : (1:ℝ)≤((d^2:ℕ):ℝ) := by exact_mod_cast (pow_pos hd₀ 2)
  have h₁ : ENNReal.ofReal (Real.exp (-((d^2:ℕ):ℝ)))≤(2:ℝ≥0∞)⁻¹ := by
    have he : Real.exp (-((d^2:ℕ):ℝ))≤1/2 := by
      rw [Real.exp_neg,one_div,inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
      have hx := Real.add_one_le_exp ((d^2:ℕ):ℝ)
      linarith only [hx,hn]
    simpa only [one_div,ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2),ENNReal.ofReal_ofNat]
      using ENNReal.ofReal_le_ofReal he
  have hbase' : ENNReal.ofReal (Real.exp (-((d^2:ℕ):ℝ)*(2+2*Real.log 10)))≤μ B := by
    simpa only [hdim] using hbase
  have hprod : ENNReal.ofReal (Real.exp (-((d^2:ℕ):ℝ)*(3+2*Real.log 10)))≤(2:ℝ≥0∞)⁻¹*μ B := by
    have h₀ := mul_le_mul' h₁ hbase'
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add] at h₀
    convert h₀ using 3 <;> ring
  exact hprod.trans (hP.trans hsub)

/-- In the same balanced experiment the PPT probability is strictly
larger than the separable probability. It exceeds it even after
multiplication by any fixed positive exponential penalty, eventually. -/
theorem ppt_vs_separable_exponential_gap (hconc : FiniteOrbitConcentration) (C : ℝ) :
    ∀ᶠ d : ℕ in atTop,∃ hd : 0<d,
      balancedSepVolume d hd<
        ENNReal.ofReal (Real.exp (-C*((d^2:ℕ):ℝ)))*balancedPPTVolume d hd := by
  filter_upwards [eventually_ge_atTop (3:ℕ),
    balanced_volume_below_every_exponential hconc (C+3+2*Real.log 10)] with d hd h
  obtain ⟨hd₀,h⟩ := h
  refine ⟨hd₀,h.trans_le ?_⟩
  have hP := balanced_ppt_exponential_lower hconc d hd
  have hh := mul_le_mul_right hP (ENNReal.ofReal (Real.exp (-C*((d^2:ℕ):ℝ))))
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add] at hh
  have he : -(C+3+2*Real.log 10)*((d^2:ℕ):ℝ)=
      -C*((d^2:ℕ):ℝ) + -((d^2:ℕ):ℝ)*(3+2*Real.log 10) := by ring
  rwa [he]

#print axioms balanced_ppt_exponential_lower
#print axioms ppt_vs_separable_exponential_gap
end
end SeparableVolume
