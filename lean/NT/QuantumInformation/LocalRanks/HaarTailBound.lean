import NT.QuantumInformation.LocalRanks.OrbitPhaseInvariance
import NT.QuantumInformation.LocalRanks.SpecialUnitaryConcentration
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open Finset Set Matrix MeasureTheory
open scoped ENNReal NNReal Matrix BigOperators
namespace SeparableVolume
noncomputable section
set_option linter.unusedSectionVars false

/-- The precise one-sided Haar concentration input on the actual
matrix group, using the Hilbert–Schmidt metric of Meckes–Meckes
Corollary 17. The result below takes this property as a hypothesis. -/
def HaarConcentration (J : Type*) [Fintype J] [DecidableEq J] : Prop :=
  ∀ (f : MatU J→ℝ), Continuous f →
    ∀ L : ℝ, 0<L →
      (∀ U V, |f U-f V|≤L*hs ((U:Matrix J J ℂ)-(V:Matrix J J ℂ))) →
      ∀ t : ℝ, 0<t →
        unitaryHaar J {U | (∫ V,f V ∂unitaryHaar J)+t≤f U}≤
          ENNReal.ofReal (Real.exp (-(Fintype.card J:ℝ)*t^2/(12*L^2)))

variable {A D J : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype J] [DecidableEq J] [Nonempty J]

def smallNetBudget (ε : ℝ) (a b r : ℕ) : ℝ :=
  (1+128/ε)^(2*a+2*b)*Real.exp (-(r:ℝ)*(ε/8)^2/(12*4^2))

/-- On a nonflat spectrum, if the product-net union has probability
at most one half, concentration gives the asserted tail bound with
the small trace-distance Lipschitz constant. -/
theorem nonflat_orbit_separability_bound
    (hconc : HaarOrbitConcentration J) {N : ℕ} (hN : 0<N)
    (E : Matrix (A×D) J ℂ) (hE : Eᴴ*E=1)
    (Q : DensityMatrix A D) (hQ : Q*E=0) (a : J→ℝ)
    {ε : ℝ} (hε : 0<ε) (ha : ∑ i,(a i)^2≤4/(N:ℝ))
    (hdev : ε≤∑ j,|a j-mean a|)
    (hbudget : smallNetBudget ε (Fintype.card A) (Fintype.card D) (Fintype.card J)≤1/2) :
    unitaryHaar J {U | sepDistance (orbitState E Q a U)=0} ≤
      ENNReal.ofReal (Real.exp (-(Fintype.card J:ℝ)*(N:ℝ)*ε^2/12288)) := by
  let δ : ℝ≥0 := ⟨ε/64,by positivity⟩
  have hδ : 0<δ := by exact hε |> (fun h => div_pos h (by norm_num : (0:ℝ)<64))
  obtain ⟨P,hP,hPc⟩ := exists_complex_input_net (I:=A) hδ
  obtain ⟨R,hR,hRc⟩ := exists_complex_input_net (I:=D) hδ
  let f (x : ComplexUnitSphere A) (y : ComplexUnitSphere D) (U : MatU J) :=
    productTest (orbitWitness E a U) (x,y)
  let b (x : ComplexUnitSphere A) (y : ComplexUnitSphere D) := {U | ε/8≤f x y U}
  let bad := ⋃ x∈P,⋃ y∈R,b x y
  let good := badᶜ
  let cutoff := Real.exp (-(Fintype.card J:ℝ)*(ε/8)^2/(12*4^2))
  have hsingle (x : ComplexUnitSphere A) (y : ComplexUnitSphere D) :
      unitaryHaar J (b x y)≤ENNReal.ofReal cutoff := by
    have hphase : PhaseInvariant J (f x y) :=
      (orbitWitness_phaseInvariant E a).comp (fun M => productTest M (x,y))
    have hh := hconc (f x y) (continuous_productProbe E a (x,y)) hphase 4 (by norm_num)
      (productProbe_hs_bound E hE a (x,y)) (ε/8) (by positivity)
    have hz : (∫ U,f x y U ∂unitaryHaar J)=0 := productProbe_mean_zero E a (x,y)
    rwa [hz,zero_add] at hh
  have hbmeas : MeasurableSet bad := by
    refine MeasurableSet.biUnion P.countable_toSet (fun x _ => ?_)
    refine MeasurableSet.biUnion R.countable_toSet (fun y _ => ?_)
    exact measurableSet_le measurable_const (continuous_productProbe E a (x,y)).measurable
  have hgb : MeasurableSet good := hbmeas.compl
  have hbprob : unitaryHaar J bad≤(2:ℝ≥0∞)⁻¹ := by
    calc
      _ ≤ ∑ x∈P,unitaryHaar J (⋃ y∈R,b x y) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _x∈P,∑ _y∈R,ENNReal.ofReal cutoff := by
        exact Finset.sum_le_sum fun x _ =>
          (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun y _ => hsingle x y)
      _ = ENNReal.ofReal ((P.card:ℝ)*(R.card:ℝ)*cutoff) := by
        rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]
        simp [mul_assoc]
      _ ≤ ENNReal.ofReal (smallNetBudget ε (Fintype.card A) (Fintype.card D) (Fintype.card J)) := by
        apply ENNReal.ofReal_le_ofReal
        have hd : 1+2/(δ:ℝ)=1+128/ε := by
          change 1+2/(ε/64)=1+128/ε
          ring
        rw [hd] at hPc hRc
        have hp := hPc
        have hr := hRc
        unfold smallNetBudget
        rw [pow_add]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hp hr (Nat.cast_nonneg _) (by positivity))
          (Real.exp_nonneg _)
      _ ≤ _ := by simpa only [one_div,ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2),
          ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hbudget
  have hgprob : (2:ℝ≥0∞)⁻¹≤unitaryHaar J good := by
    unfold good
    rw [measure_compl hbmeas (measure_ne_top _ _),measure_univ]
    have h := tsub_le_tsub_left hbprob 1
    norm_num at h ⊢
    exact h
  let F := fun U => sepDistance (orbitState E Q a U)
  have hFc : Continuous F := continuous_orbitDistance E Q a
  have hFn (U : MatU J) : 0≤F U :=
    sepDistance_lower _ fun _ _ => traceNorm_nonneg _
  have hFgood (U : MatU J) (hU : U∈good) : ε/4≤F U := by
    have hn (x : ComplexUnitSphere A) (hx : x∈P) (y : ComplexUnitSphere D) (hy : y∈R) :
        f x y U≤ε/8 := by
      by_contra! h
      exact hU (mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hx,mem_iUnion.mpr
        ⟨y,mem_iUnion.mpr ⟨hy,h.le⟩⟩⟩⟩)
    have hprod := pureProduct_bound_from_net (orbitWitness E a U) (s:=ε/8) (δ:=(δ:ℝ))
      (orbitWitness_norm E hE a U) δ.property P R hP hR hn
    have hzero : Q*(E*(U:Matrix J J ℂ))=0 := by rw [← Matrix.mul_assoc,hQ,Matrix.zero_mul]
    have hh := sepDistance_lower_from_spectral_witness (E*(U:Matrix J J ℂ))
      (orbitEmbed_gram E hE U) Q hzero a _ hprod
    change _≤F U at hh
    change ((∑ k,|a k-mean a|)-(ε/8+8*(ε/64)))/2≤F U at hh
    linarith only [hdev,hh,hε]
  have hFint : Integrable F (unitaryHaar J) :=
    hFc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmean : ε/8≤∫ U,F U ∂unitaryHaar J := by
    have h1 : ∫ U,good.indicator (fun _ => ε/4) U ∂unitaryHaar J ≤
        ∫ U,F U ∂unitaryHaar J := by
      apply integral_mono ((integrable_const _).indicator hgb) hFint
      intro U
      by_cases hU : U∈good
      · simpa [hU] using hFgood U hU
      · simpa [hU] using hFn U
    rw [integral_indicator_const _ hgb,smul_eq_mul,Measure.real] at h1
    have hh := ENNReal.toReal_mono (measure_ne_top _ _) hgprob
    norm_num at hh
    nlinarith only [h1,mul_le_mul_of_nonneg_right hh (show 0≤ε/4 by positivity)]
  have hL : 0<4/Real.sqrt (N:ℝ) := by positivity
  have hlip := orbitDistance_hs_bound hN E hE Q a ha
  have hphase : PhaseInvariant J (fun U => -F U) :=
    (orbitState_phaseInvariant E Q a).comp (fun P => -sepDistance P)
  have htail := hconc (fun U => -F U) hFc.neg hphase _ hL (by
    intro U V
    rw [neg_sub_neg,abs_sub_comm]
    exact hlip U V) (ε/8) (by positivity)
  have hsub : {U | F U=0} ⊆ {U | (∫ V,-F V ∂unitaryHaar J)+ε/8≤-F U} := by
    intro U hU
    change F U=0 at hU
    change (∫ V,-F V ∂unitaryHaar J)+ε/8≤-F U
    rw [integral_neg,hU,neg_zero]
    linarith only [hmean]
  refine (measure_mono hsub).trans (htail.trans_eq ?_)
  congr 2
  have hN' : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  simp only [div_pow,Real.sq_sqrt hN'.le]
  field_simp
  <;> ring

#print axioms nonflat_orbit_separability_bound
end
end SeparableVolume
