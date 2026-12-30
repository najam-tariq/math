import NT.DynamicalSystems.BasinCrisis.PlaqueEmpiricalSelector
import Mathlib.Probability.Kernel.CondDistrib

namespace BasinCrisis

open Filter Function Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal BoundedContinuousFunction ProbabilityTheory

noncomputable section

section

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem integral_orbitEmpirical_test {m : Measure X} [IsFiniteMeasure m]
    (T : X→X) (hT : MeasurePreserving T m m) (f : X →ᵇ ℝ) (n : ℕ) :
    (∫ x, (∫ y, f y ∂(orbitEmpirical T x n : Measure X)) ∂m)=∫ x, f x ∂m := by
  simp_rw [orbitEmpirical_test T _ f n, real_birkhoffAverage_eq_div,birkhoffSum,div_eq_mul_inv]
  rw [integral_mul_const,integral_finset_sum]
  · have he (i : ℕ) : (∫ x, f ((T^[i]) x) ∂m)=∫ x, f x ∂m := by
      have H := integral_map (μ:=m) ((hT.iterate i).measurable.aemeasurable) (f:=f) f.continuous.aestronglyMeasurable
      rw [(hT.iterate i).map_eq] at H
      exact H.symm
    simp only [he,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    have hp : ((n+1:ℕ):ℝ)≠0 := by positivity
    rw [mul_comm _ (((n+1:ℕ):ℝ)⁻¹),←mul_assoc,inv_mul_cancel₀ hp,one_mul]
  · intro i _
    exact (hT.iterate i).integrable_comp_of_integrable (f.integrable (μ:=m))

private theorem integral_limit_of_orbitEmpirical {m : Measure X} [IsFiniteMeasure m]
    (T : X→X) (hT : MeasurePreserving T m m) (f : X →ᵇ ℝ)
    (q : X→ProbabilityMeasure X)
    (hq : ∀ᵐ x ∂m, Tendsto (orbitEmpirical T x) atTop (𝓝 (q x))) :
    (∫ x, (∫ y, f y ∂(q x : Measure X)) ∂m)=∫ x, f x ∂m := by
  have hLim := tendsto_integral_of_dominated_convergence (μ:=m)
    (F:=fun n x => ∫ y, f y ∂(orbitEmpirical T x n : Measure X))
    (f:=fun x => ∫ y, f y ∂(q x : Measure X)) (fun _ => ‖f‖)
    (fun n => by
      simp_rw [orbitEmpirical_test]
      exact (measurable_real_birkhoffAverage hT.measurable f.continuous.measurable (n+1)).aestronglyMeasurable)
    (integrable_const _)
    (fun n => Eventually.of_forall fun x => by
      change ‖∫ y, f y ∂(orbitEmpirical T x n : Measure X)‖≤‖f‖
      rw [orbitEmpirical_test,Real.norm_eq_abs]
      exact abs_birkhoffAverage_le T (fun x => by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x) x (n+1))
    (hq.mono fun {x} hx => (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hx) f)
  simp_rw [integral_orbitEmpirical_test T hT f] at hLim
  exact tendsto_nhds_unique hLim tendsto_const_nhds

private theorem ergodic_of_ae_orbitEmpirical (T : X→X) (m : ProbabilityMeasure X)
    (hT : MeasurePreserving T (m : Measure X) m)
    (hEmp : ∀ᵐ x ∂(m : Measure X), Tendsto (orbitEmpirical T x) atTop (𝓝 m)) :
    Ergodic T (m : Measure X) := by
  refine ⟨hT,⟨?_⟩⟩
  intro S hS hTS
  apply eventuallyConst_set.2
  by_cases hZero : (m : Measure X) S=0
  · exact Or.inr (ae_iff.mpr (by simpa only [not_not] using hZero))
  · left
    have hPres := hT.restrict_preimage hS
    rw [hTS] at hPres
    let mass : ℝ≥0∞ := (m : Measure X) S
    have hTop : mass≠∞ := measure_ne_top _ _
    let p : ProbabilityMeasure X := ⟨mass⁻¹ • (m : Measure X).restrict S,⟨by
      rw [Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,univ_inter,smul_eq_mul]
      exact ENNReal.inv_mul_cancel hZero hTop⟩⟩
    obtain ⟨test,hTest⟩ := exists_countable_probability_tests (X:=X)
    have hp : p=m := by
      apply hTest
      funext j
      have he := integral_limit_of_orbitEmpirical T hPres (test j) (fun _ => m) (ae_restrict_of_ae hEmp)
      change (∫ x, test j x ∂(mass⁻¹ • (m : Measure X).restrict S))=∫ x, test j x ∂(m:Measure X)
      rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,←he,integral_const,smul_eq_mul,
        measureReal_restrict_apply_univ]
      let A := ∫ x, test j x ∂(m:Measure X)
      change mass.toReal⁻¹*(mass.toReal*A)=A
      rw [←mul_assoc,inv_mul_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hZero,hTop⟩),one_mul]
    have hz : (m : Measure X) Sᶜ=0 := by
      have he := congrArg (fun (p : ProbabilityMeasure X) => (p : Measure X) Sᶜ) hp
      change (mass⁻¹ • (m : Measure X).restrict S) Sᶜ=(m : Measure X) Sᶜ at he
      rw [Measure.smul_apply,Measure.restrict_apply hS.compl,compl_inter_self,measure_empty,smul_zero] at he
      exact he.symm
    exact ae_iff.mpr hz

set_option maxHeartbeats 900000 in
/-- Where a measurable invariant assignment is the weak
empirical limit, the regular conditional law given that
assignment is exactly its assigned probability, almost surely.
The assigned probabilities are ergodic. -/
theorem empirical_selector_conditional_ergodic [Nonempty X]
    (T : X→X) (hT : Continuous T) (μ : ProbabilityMeasure X)
    (hμ : MeasurePreserving T (μ : Measure X) μ) (q : X→ProbabilityMeasure X)
    (hq : Measurable[_,borel (ProbabilityMeasure X)] q)
    (hqi : ∀ x, q (T x)=q x)
    (hEmp : ∀ᵐ x ∂(μ : Measure X), Tendsto (orbitEmpirical T x) atTop (𝓝 (q x))) :
    letI : MeasurableSpace (ProbabilityMeasure X) := borel _
    ∀ᵐ x ∂(μ : Measure X),
      condDistrib id q (μ : Measure X) (q x)=(q x : Measure X) ∧ Ergodic T (q x : Measure X) := by
  let P := ProbabilityMeasure X
  letI : Nonempty P := ⟨μ⟩
  letI : MeasurableSpace P := borel _
  letI : BorelSpace P := ⟨rfl⟩
  letI : MetricSpace P := TopologicalSpace.metrizableSpaceMetric _
  let K : Kernel P X := condDistrib id q (μ:Measure X)
  letI : IsMarkovKernel K := inferInstanceAs (IsMarkovKernel (condDistrib id q (μ:Measure X)))
  let baseLaw := (μ : Measure X).map q
  have hq' : Measurable q := hq
  obtain ⟨test,hTest⟩ := exists_countable_probability_tests (X:=X)
  have hEach (f : X →ᵇ ℝ) : ∀ᵐ x ∂(μ : Measure X),
      (∫ y, f y ∂K (q x))=∫ y, f y ∂(q x : Measure X) := by
    let A : X→ℝ := fun x => ∫ y, f y ∂(q x : Measure X)
    have hAC : Continuous (fun u : P => ∫ y, f y ∂(u : Measure X)) :=
      ProbabilityMeasure.continuous_integral_boundedContinuousFunction f
    have hAG : Measurable[(borel P).comap q,_] A := hAC.measurable.comp (Measurable.of_comap_le le_rfl)
    have hAi : Integrable A (μ : Measure X) :=
      Integrable.of_bound ((hAC.measurable.comp hq').aestronglyMeasurable) ‖f‖
        (Eventually.of_forall fun x => by
          simpa only [A,probReal_univ,mul_one] using
            (norm_integral_le_of_norm_le_const (μ:=(q x : Measure X)) (ae_of_all _ f.norm_coe_le_norm)))
    have hCE : A =ᵐ[(μ : Measure X)] (μ : Measure X)[(f : X→ℝ) | (borel P).comap q] := by
      apply ae_eq_condExp_of_forall_setIntegral_eq hq'.comap_le (f.integrable (μ:=(μ : Measure X)))
        (fun _ _ _ => hAi.integrableOn) _ hAG.stronglyMeasurable.aestronglyMeasurable
      intro S hS _
      obtain ⟨B,hB,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS
      have hInv : T ⁻¹' (q ⁻¹' B)=q ⁻¹' B := by ext x; change q (T x)∈B ↔ q x∈B; rw [hqi]
      have hR := hμ.restrict_preimage (hq' hB)
      rw [hInv] at hR
      exact integral_limit_of_orbitEmpirical T hR f q (ae_restrict_of_ae hEmp)
    have hEq := condExp_ae_eq_integral_condDistrib (μ:=(μ : Measure X)) (X:=q) (Y:=id)
      hq' measurable_id.aemeasurable f.continuous.stronglyMeasurable (f.integrable (μ:=(μ : Measure X)))
    exact (hCE.trans hEq).symm
  have hEq : ∀ᵐ x ∂(μ : Measure X), K (q x)=(q x : Measure X) := by
    filter_upwards [ae_all_iff.mpr (fun j => hEach (test j))] with x hx
    let p : ProbabilityMeasure X := ⟨K (q x),inferInstance⟩
    exact congrArg ProbabilityMeasure.toMeasure (hTest (show (fun j => ∫ y, test j y ∂(p : Measure X))=
      (fun j => ∫ y, test j y ∂(q x : Measure X)) from funext hx))
  have hFibre : ∀ᵐ x ∂(μ : Measure X), ∀ᵐ y ∂K (q x), q y=q x := by
    have h1 := condDistrib_comp (mβ:=borel P) (μ:=(μ : Measure X)) (Y:=id) q measurable_id.aemeasurable hq'
    have h2 : condDistrib q q (μ : Measure X) =ᵐ[baseLaw] (Kernel.id : Kernel P P) :=
      condDistrib_self (μ:=(μ : Measure X)) q
    have h3 : K.map q =ᵐ[baseLaw] Kernel.id := by
      simpa only [K,baseLaw,Function.comp_id] using h1.symm.trans h2
    have h4 : ∀ᵐ x ∂(μ : Measure X), (K.map q) (q x)=Kernel.id (q x) :=
      (Measure.tendsto_ae_map hq'.aemeasurable).eventually h3
    filter_upwards [h4] with x hx
    rw [Kernel.map_apply _ hq',Kernel.id_apply] at hx
    apply (ae_map_iff hq'.aemeasurable (measurableSet_singleton (q x))).1
    rw [hx]
    rw [ae_dirac_eq]
    exact mem_singleton _
  have hLift : ∀ᵐ x ∂(μ : Measure X), ∀ᵐ y ∂K (q x),
      Tendsto (orbitEmpirical T y) atTop (𝓝 (q y)) := by
    have hh : K ∘ₘ baseLaw = (μ : Measure X) := by
      simpa only [K,baseLaw,Measure.map_id] using
        (condDistrib_comp_map (mβ:=borel P) (μ:=(μ : Measure X)) (X:=q) (Y:=id) hq'.aemeasurable measurable_id.aemeasurable)
    have hz : ∀ᵐ y ∂K ∘ₘ baseLaw, Tendsto (orbitEmpirical T y) atTop (𝓝 (q y)) := hh.symm ▸ hEmp
    exact (Measure.tendsto_ae_map hq'.aemeasurable).eventually (Measure.ae_ae_of_ae_comp hz)
  filter_upwards [hEq,hFibre,hLift,hEmp] with x he hF hL hx
  rw [he] at hF hL
  exact ⟨he,ergodic_of_ae_orbitEmpirical T (q x) (orbitEmpirical_limit_invariant T hT x hx)
    ((hF.and hL).mono fun {y} hy => hy.1 ▸ hy.2)⟩

#print axioms empirical_selector_conditional_ergodic

end

end
end BasinCrisis
