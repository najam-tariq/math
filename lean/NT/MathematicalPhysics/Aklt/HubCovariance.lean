import NT.MathematicalPhysics.Aklt.ActualHubComparison
import NT.MathematicalPhysics.Aklt.HubObservableComparison
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory Matrix

namespace AKLT.CoarseRegion

open FiniteTensor

variable {d : ℕ}

/-- The same Gibbs density, with its external weight multiplied
by the specified bounded observable and normalized. -/
theorem coarseLaw_tilt (U : Finset (Base d)) (r : ℕ) (B : HubDirections U → ℝ)
    (hB : Measurable B) (hBnonneg : ∀ h, 0 ≤ B h)
    (g : UnitObservable (HubDirections U)) (z : ℝ) :
    (coarseBoundaryLaw U r B).withDensity (fun h => ENNReal.ofReal (g.f h / z)) =
      coarseBoundaryLaw U r (fun h => B h * (g.f h / z)) := by
  rw [show coarseBoundaryLaw U r B =
    (hubSphereLaw U).withDensity (coarseBoundaryDensity U r B) from rfl,
    ←withDensity_mul (hubSphereLaw U) (coarseBoundaryDensity_measurable U r B hB) (g.measurable_f.div_const z).ennreal_ofReal]
  apply congrArg ((hubSphereLaw U).withDensity)
  funext h
  have hprod : 0≤ ∏ c : Eligible U, coarseTransferWeight U r h c :=
    prod_nonneg (fun c _ => coarseTransferWeight_nonneg U r h c)
  change ENNReal.ofReal (B h * ∏ c : Eligible U, coarseTransferWeight U r h c) *
    ENNReal.ofReal (g.f h/z) =
    ENNReal.ofReal (B h * (g.f h/z) * ∏ c : Eligible U, coarseTransferWeight U r h c)
  rw [←ENNReal.ofReal_mul (mul_nonneg (hBnonneg h) hprod)]
  congr 1
  ac_rfl

private theorem tilt_probability {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (g : UnitObservable X) (hz : 0 < ∫ x, g.f x ∂μ) :
    IsProbabilityMeasure (μ.withDensity (fun h => ENNReal.ofReal (g.f h / ∫ x, g.f x ∂μ))) := by
  let Z := ∫ x, g.f x ∂μ
  constructor
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  change (∫⁻ h, ENNReal.ofReal (g.f h / Z) ∂μ) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal ((g.integrable μ).div_const Z)
    (ae_of_all _ (fun h => div_nonneg (g.nonneg h) hz.le))]
  simp_rw [div_eq_mul_inv,integral_mul_const]
  exact (congrArg ENNReal.ofReal (mul_inv_cancel₀ hz.ne')).trans ENNReal.ofReal_one

private theorem tilt_expectation {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f g : UnitObservable X) (z : ℝ) (hz : 0 < z) :
    (∫ x, f.f x ∂μ.withDensity (fun h => ENNReal.ofReal (g.f h/z))) =
      (∫ x, f.f x * g.f x ∂μ) / z := by
  rw [integral_withDensity_eq_integral_toReal_smul (g.measurable_f.div_const _).ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (g.nonneg _) hz.le),smul_eq_mul,div_eq_mul_inv]
  rw [←integral_mul_const]
  apply integral_congr_ae
  exact ae_of_all _ (fun _ => by ac_rfl)

/-- For separated supports in the actual coarse Gibbs model, compare
to the exact nonnegative tilt at the second support. No conditioning
on individual spin values or regular conditional probability is needed. -/
theorem coarseLaw_covariance (U : Finset (Base d)) (H A T : Finset (HubSlots U)) (n : ℕ)
    (hA : A⊆hubLayer U H n) (hHT : Disjoint H T)
    (B : HubDirections U → ℝ) (hB : Measurable B)
    (hBnonneg : ∀ h, 0 ≤ B h)
    (hBconst : ∀ v∈H, ∀ h w, B (siteReplace U v h w)=B h)
    [IsProbabilityMeasure (coarseBoundaryLaw U (8*(d+1)) B)]
    (f g : UnitObservable (HubDirections U)) (hf : HubSupport A f.f) (hg : HubSupport T g.f) :
    let μ := coarseBoundaryLaw U (8*(d+1)) B
    |(∫ h, f.f h * g.f h ∂μ) - (∫ h, f.f h ∂μ) * (∫ h, g.f h ∂μ)| ≤
      (A.card : ℝ) * (1/2 : ℝ)^n := by
  classical
  dsimp only
  let r := 8*(d+1)
  let μ := coarseBoundaryLaw U r B
  let Z := ∫ h, g.f h ∂μ
  let K := (A.card : ℝ) * (1/2 : ℝ)^n
  change |(∫ h, f.f h * g.f h ∂μ) - (∫ h, f.f h ∂μ) * Z| ≤ K
  have hZnonneg : 0 ≤ Z := integral_nonneg g.nonneg
  have hK : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
  rcases le_iff_eq_or_lt.mp hZnonneg with hzero|hz
  · have hzero' : g.f =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg g.nonneg (g.integrable μ)).mp hzero.symm
    have hm : (∫ h, f.f h * g.f h ∂μ) = 0 := by
      calc
        _ = ∫ h, (0:ℝ) ∂μ := integral_congr_ae (hzero'.mono (fun h he => by simp [he]))
        _ = 0 := integral_zero _ _
    rw [hm,←hzero,mul_zero,sub_zero,abs_zero]
    exact hK
  · let B' h := B h*(g.f h/Z)
    let ν := coarseBoundaryLaw U r B'
    have hν : μ.withDensity (fun h => ENNReal.ofReal (g.f h/Z)) = ν :=
      coarseLaw_tilt U r B hB hBnonneg g Z
    have hνprob : IsProbabilityMeasure ν := hν ▸ tilt_probability μ g hz
    letI := hνprob
    have hμstat (v : HubSlots U) (hv : v∈H) : singleHubUpdate U r v ∘ₘ μ = μ :=
      singleHubUpdate_preserves_coarseLaw U r v B hB hBnonneg (hBconst v hv)
    have hνstat (v : HubSlots U) (hv : v∈H) : singleHubUpdate U r v ∘ₘ ν = ν := by
      apply singleHubUpdate_preserves_coarseLaw U r v B'
        (hB.mul (g.measurable_f.div_const _))
        (fun h => mul_nonneg (hBnonneg h) (div_nonneg (g.nonneg h) hz.le))
      intro h w
      have he (a : HubSlots U) (ha : a∈T) : a≠v := by
        intro he
        exact (Finset.disjoint_left.mp hHT hv) (he ▸ ha)
      have hg' := hg (siteReplace U v h w) h (fun a ha => siteReplace_away U v a h w (he a ha))
      dsimp only [B']
      rw [hBconst v hv,hg']
    have cmp := finite_hub_observable_comparison U H A n hA ν μ hνstat hμstat f hf
    have he : (∫ h, f.f h ∂ν) = (∫ h, f.f h * g.f h ∂μ)/Z :=
      hν ▸ tilt_expectation μ f g Z hz
    have hZle : Z ≤ 1 := by
      change (∫ h, g.f h ∂μ) ≤ _
      simpa using integral_mono (g.integrable μ) (integrable_const 1) g.le_one
    change |(∫ h, f.f h ∂ν) - _| ≤ K at cmp
    rw [he] at cmp
    let A₀ := ∫ h, f.f h ∂μ
    let A₁ := ∫ h, f.f h * g.f h ∂μ
    change |A₁/Z - A₀| ≤ K at cmp
    change |A₁ - A₀*Z| ≤ K
    calc
      _ = Z * |A₁/Z - A₀| := by
        rw [←abs_of_pos hz,←abs_mul,abs_of_pos hz]
        congr 1
        field_simp
      _ ≤ Z * K := mul_le_mul_of_nonneg_left cmp hz.le
      _ ≤ K := mul_le_of_le_one_left hK hZle

/-- Finite covariance for bounded observables of the literal staggered
hub measure. The protected updates avoid all of the marked support. -/
theorem actualStaggeredHub_covariance (U : Finset (Base d)) (H A T : Finset (HubSlots U)) (n : ℕ)
    (hH : H⊆interiorHubs U (8*(d+1))) (hA : A⊆hubLayer U H n) (hHT : Disjoint H T)
    (ψ : State (Region U (8*(d+1))) (2*(d+1))) (hψ : ψ≠0)
    (hs : LocalSymmetry ψ) (hu : (∑ w, Complex.normSq (ψ w))=1)
    (hk : finiteHamiltonian (internalBonds U (8*(d+1))) (2*(d+1)) *ᵥ ψ=0)
    (f g : UnitObservable (HubDirections U)) (hf : HubSupport A f.f) (hg : HubSupport T g.f) :
    let μ := actualStaggeredHubLaw U (8*(d+1)) ψ
    |(∫ h, f.f h * g.f h ∂μ) - (∫ h, f.f h ∂μ) * (∫ h, g.f h ∂μ)| ≤
      (A.card : ℝ) * (1/2 : ℝ)^n := by
  let r := 8*(d+1)
  let ρ := actualStaggeredHubLaw U r ψ
  letI := actualStaggeredHubLaw_probability U r ψ hs hu
  obtain ⟨B,hB,hBnonneg,hdep,hρ⟩ := region_staggered_hub_gibbs U r ψ hψ hs hk
  change ρ=coarseBoundaryLaw U r B at hρ
  have hprob : IsProbabilityMeasure ρ := inferInstanceAs (IsProbabilityMeasure (actualStaggeredHubLaw U r ψ))
  letI : IsProbabilityMeasure (coarseBoundaryLaw U r B) := hρ ▸ hprob
  have hc (v : HubSlots U) (hv : v∈H) (h : HubDirections U) (w : Sphere) :
      B (siteReplace U v h w)=B h := by
    apply hdep
    intro a ha
    have hv' := (mem_interiorHubs U r v).mp (hH hv)
    exact siteReplace_away U v a h w (fun he => hv' (he ▸ ha))
  dsimp only
  change |(∫ h, f.f h * g.f h ∂ρ) - (∫ h, f.f h ∂ρ) * (∫ h, g.f h ∂ρ)| ≤ _
  rw [hρ]
  exact coarseLaw_covariance U H A T n hA hHT B hB hBnonneg hc f g hf hg

#print axioms coarseLaw_tilt
#print axioms coarseLaw_covariance
#print axioms actualStaggeredHub_covariance

end AKLT.CoarseRegion
