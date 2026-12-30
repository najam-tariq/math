import NT.QuantumInformation.BellInjection.GrowingScramblingErrors
import NT.QuantumInformation.BellInjection.ReservoirFinalAllCuts

open Filter Set MeasureTheory Matrix
open scoped Classical Topology
namespace FastScramblers
noncomputable section

def cutGridInterpolationError (n : ℕ) (γ : ℝ) : ℝ :=
  (1+|collectiveScale γ n| *(n:ℝ))*(scramblingMesh n:ℝ)

lemma cutGridInterpolationError_le {n : ℕ} (hn : 0<n) {γ : ℝ} (hγ : 0≤γ) (hγ₁ : γ≤1) :
    cutGridInterpolationError n γ≤2/((n:ℝ)^4) := by
  let x : ℝ := n
  have hx : 0<x := Nat.cast_pos.mpr hn
  have hx₁ : 1≤x := by unfold x; exact_mod_cast (show 1≤n from hn)
  have hs : 1≤Real.sqrt x := (Real.le_sqrt zero_le_one hx.le).mpr (by simpa using hx₁)
  have hg : 0≤collectiveScale γ n := div_nonneg hγ (Real.sqrt_nonneg _)
  have hg₁ : collectiveScale γ n≤1 :=
    (div_le_one (Real.sqrt_pos.mpr hx)).mpr (hγ₁.trans hs)
  unfold cutGridInterpolationError
  rw [abs_of_nonneg hg,scramblingMesh_coe]
  change (1+collectiveScale γ n*x)*(x^5)⁻¹≤2/x^4
  calc
    _ ≤ (2*x)*(x^5)⁻¹ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith only [hx₁,mul_le_mul_of_nonneg_right hg₁ hx.le]
    _ = _ := by field_simp [hx.ne']

def growingInitialTraceError (n : ℕ) : ℝ :=
  Real.sqrt (1/(growingScramblingDimension n:ℝ))+((n:ℝ)^2)⁻¹

def growingInitialEntropyError (n : ℕ) : ℝ :=
  Real.log (1+1/(growingScramblingDimension n:ℝ))+((n:ℝ)^2)⁻¹

def growingEvolvedTraceError (n : ℕ) : ℝ :=
  scramblingTraceBudget (growingScramblingDimension n) (growingScramblingCoupling n) (growingScramblingTime n)+
    ((n:ℝ)^2)⁻¹+4*cutGridInterpolationError n (growingScramblingCoupling n)+
    uniformCutError (growingScramblingDimension n) (growingScramblingCoupling n) (growingScramblingTime n)

def growingEvolvedEntropyError (n : ℕ) : ℝ :=
  scramblingEntropyBudget (growingScramblingDimension n) (growingScramblingCoupling n) (growingScramblingTime n)+
    ((n:ℝ)^2)⁻¹+20*(1+(n/2:ℕ)*Real.log (growingScramblingDimension n:ℝ))*
      cutGridInterpolationError n (growingScramblingCoupling n)

theorem growingPhysicalErrorLimits :
    Tendsto growingInitialTraceError atTop (𝓝 0) ∧
    Tendsto growingInitialEntropyError atTop (𝓝 0) ∧
    Tendsto growingEvolvedTraceError atTop (𝓝 0) ∧
    Tendsto growingEvolvedEntropyError atTop (𝓝 0) := by
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hp2 : Tendsto (fun n : ℕ => ((n:ℝ)^2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : 2≠0)).comp hcast)
  have hp4 : Tendsto (fun n : ℕ => ((n:ℝ)^4)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : 4≠0)).comp hcast)
  have hlog := (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 1
  have hgamma : ∀ᶠ n in atTop, (0≤growingScramblingCoupling n ∧ growingScramblingCoupling n≤1) := by
    filter_upwards [hlog] with n hn
    change 1≤Real.log (n:ℝ) at hn
    exact ⟨Real.rpow_nonneg (by linarith) _,Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)⟩
  have hg : ∀ᶠ n in atTop,cutGridInterpolationError n (growingScramblingCoupling n)≤2/((n:ℝ)^4) := by
    filter_upwards [eventually_gt_atTop (0:ℕ),hgamma] with n hn hg
    exact cutGridInterpolationError_le hn hg.1 hg.2
  have hn0 (n : ℕ) : 0≤cutGridInterpolationError n (growingScramblingCoupling n) := by
    unfold cutGridInterpolationError
    positivity
  have hδ : Tendsto (fun n => cutGridInterpolationError n (growingScramblingCoupling n)) atTop (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall hn0) hg ?_
    simpa only [div_eq_mul_inv,mul_zero] using (tendsto_const_nhds (x := (2:ℝ))).mul hp4
  have hL : ∀ᶠ n in atTop, 0≤20*(1+(n/2:ℕ)*Real.log (growingScramblingDimension n:ℝ)) ∧
      20*(1+(n/2:ℕ)*Real.log (growingScramblingDimension n:ℝ)) * cutGridInterpolationError n
        (growingScramblingCoupling n) ≤ 200/((n:ℝ)^2) := by
    filter_upwards [hg,hlog,growing_window_premises] with n hn hlog hw
    change 1≤Real.log (n:ℝ) at hlog
    let x : ℝ := n
    let D : ℝ := growingScramblingDimension n
    have hx : 0<x := Nat.cast_pos.mpr (by have h := hw.1; omega)
    have hx₁ : 1≤x := by unfold x; exact_mod_cast (show 1≤n from (by have h := hw.1; omega))
    have hD : 1≤D := by
      have hh := hw.2.1
      unfold D
      exact_mod_cast (show 1≤growingScramblingDimension n by rw [growingScramblingDimension_eq]; omega)
    have hl : 0≤Real.log D := Real.log_nonneg hD
    have hDz : 0<D := by linarith
    have hDx : D≤4*x := by
      have hpow := Real.rpow_le_self_of_one_le hlog (by norm_num : (1/32:ℝ)≤1)
      have hLx := Real.log_le_sub_one_of_pos hx
      have hh := growing_localDimension_upper hlog
      change D≤4*Real.log x^(1/32:ℝ) at hh
      linarith only [hpow,hLx,hh]
    have hLD : Real.log D≤4*x := (Real.log_le_sub_one_of_pos hDz).trans (by linarith)
    have hs : ((n/2:ℕ):ℝ)≤x := by unfold x; exact_mod_cast Nat.div_le_self n 2
    have hsD : ((n/2:ℕ):ℝ)*Real.log D≤4*x^2 := by
      have h := mul_le_mul hs hLD hl hx.le
      nlinarith only [h]
    have hX2 : 1≤x^2 := by simpa using pow_le_pow_left₀ zero_le_one hx₁ 2
    have hC : 20*(1+(n/2:ℕ)*Real.log D)≤100*x^2 := by linarith only [hsD,hX2]
    refine ⟨by change 0≤20*(1+(n/2:ℕ)*Real.log D); positivity,?_⟩
    calc
      _ ≤ (100*x^2)*(2/x^4) := mul_le_mul hC hn (hn0 n) (by positivity)
      _ = _ := by change _ = 200/x^2; field_simp [hx.ne'] <;> norm_num
  have hEd : Tendsto (fun n => 20*(1+(n/2:ℕ)*Real.log (growingScramblingDimension n:ℝ))*
      cutGridInterpolationError n (growingScramblingCoupling n)) atTop (𝓝 0) := by
    refine squeeze_zero' (hL.mono fun n hn => mul_nonneg hn.1 (hn0 n)) (hL.mono fun n hn => hn.2) ?_
    simpa only [div_eq_mul_inv,mul_zero] using (tendsto_const_nhds (x := (200:ℝ))).mul hp2
  obtain ⟨hit,hie,het,hee⟩ := growing_initial_and_final_budget_limits
  refine ⟨?_,?_,?_,?_⟩
  · unfold growingInitialTraceError
    simpa only [add_zero] using hit.add hp2
  · unfold growingInitialEntropyError
    simpa only [add_zero] using hie.add hp2
  · unfold growingEvolvedTraceError
    simpa only [add_zero,mul_zero] using
      ((het.add hp2).add ((tendsto_const_nhds (x := (4:ℝ))).mul hδ)).add growing_uniformCutError_tendsto_zero
  · unfold growingEvolvedEntropyError
    simpa only [add_zero] using (hee.add hp2).add hEd

/-- All of the physical cut observables are within a single prescribed
tolerance, for one reservoir, before and in the evolved window. -/
def AllPhysicalCutPrecision (d : ℕ) [NeZero d] (n m : ℕ) [NeZero m]
    {R : Type*} [Fintype R] [DecidableEq R] [Nonempty R]
    (hdm : d=2*m) (γ T ε : ℝ) (ξ : ComplexUnitSphere (GlobalReservoirBasis d m n)) : Prop :=
  let g := collectiveScale γ n
  (∀ S : Finset (Fin (n+1)),S.card≤n/2 →
      dualTraceNorm (siteMarginal S (initialPhysicalDensity d m hdm ξ)-
        cutUniformMatrix (CutSitesBasis (Site d) S))≤ε ∧
      (S.card:ℝ)*Real.log (d:ℝ)-vonNeumannEntropy (siteMarginal S (initialPhysicalDensity d m hdm ξ))≤ε) ∧
    (∀ (S : Finset (ScramblingSites n)) (ψ : ComplexUnitSphere (R×Site d)) (t : ℝ),
      S.card≤n/2 → t∈Icc T (2*T) →
      let P := finalPhysicalDensity d m hdm g t ψ ξ
      dualTraceNorm (referenceSiteMarginal S P-withUniform (CutSitesBasis (Site d) S)
        (referenceMarginal d (outer (sphereCoordinates _ ψ) (sphereCoordinates _ ψ))))≤ε ∧
      (S.card:ℝ)*Real.log (d:ℝ)-vonNeumannEntropy (siteMarginal S (traceOutLeft P))≤ε)

theorem eventually_growing_allPhysical_precision (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,
      ∃ (_hm : NeZero (growingScramblingHalfDimension n))
        (_hd : NeZero (growingScramblingDimension n)),
        Even n →
        ∃ ξ, @AllPhysicalCutPrecision (growingScramblingDimension n) _hd n
          (growingScramblingHalfDimension n) _hm (Site (growingScramblingDimension n)) _ _ _
          (growingScramblingDimension_eq n) (growingScramblingCoupling n) (growingScramblingTime n) ε ξ := by
  obtain ⟨hit,hie,het,hee⟩ := growingPhysicalErrorLimits
  filter_upwards [eventually_growing_joint_largestCut,hit.eventually (eventually_lt_nhds hε),
    hie.eventually (eventually_lt_nhds hε),het.eventually (eventually_lt_nhds hε),
    hee.eventually (eventually_lt_nhds hε)] with n hw hit hie het hee
  obtain ⟨hm,hd,hw⟩ := hw
  refine ⟨hm,hd,fun hn => ?_⟩
  letI := hm
  letI := hd
  obtain ⟨ξ,hξ⟩ := hw hn
  have h := joint_largestCut_to_allPhysical (growingScramblingDimension n) (growingScramblingHalfDimension n)
    (growingScramblingDimension_eq n) (growingScramblingCoupling n) (growingScramblingTime n) ξ hξ
  refine ⟨ξ,?_,?_⟩
  · intro S hS
    exact ⟨(h.1 S hS).1.trans hit.le,(h.1 S hS).2.trans hie.le⟩
  · intro S ψ t hs ht
    exact ⟨(h.2 S ψ t hs ht).1.trans het.le,(h.2 S ψ t hs ht).2.trans hee.le⟩

#print axioms eventually_growing_allPhysical_precision
#print axioms growingPhysicalErrorLimits

end
end FastScramblers
