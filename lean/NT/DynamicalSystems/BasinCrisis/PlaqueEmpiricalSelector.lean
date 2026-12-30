import NT.DynamicalSystems.BasinCrisis.BackwardPlaqueAverages

namespace BasinCrisis

open Filter Function Set MeasureTheory TopologicalSpace Topology
open scoped Topology BoundedContinuousFunction BasinCrisis

noncomputable section

section

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A countable family suffices to distinguish probability
measures on a compact metric space. This is a subcover
argument on pairs of distinct weak probabilities. -/
theorem exists_countable_probability_tests :
    ∃ f : ℕ → (X →ᵇ ℝ), Injective
      (fun (p : ProbabilityMeasure X) (j : ℕ) => ∫ x, f j x ∂(p : Measure X)) := by
  let O (f : X →ᵇ ℝ) : Set (ProbabilityMeasure X × ProbabilityMeasure X) :=
    {p | (∫ x, f x ∂(p.1 : Measure X)) ≠ ∫ x, f x ∂(p.2 : Measure X)}
  have hO (f : X →ᵇ ℝ) : IsOpen (O f) :=
    (isClosed_eq
      ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp continuous_fst)
      ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp continuous_snd)).isOpen_compl
  obtain ⟨T,hT,hCover⟩ := isOpen_iUnion_countable O hO
  obtain ⟨f,hf⟩ := (hT.insert (0:X →ᵇ ℝ)).exists_eq_range (insert_nonempty _ _)
  refine ⟨f,fun p q he => ?_⟩
  by_contra hne
  have hEx : ∃ g : X →ᵇ ℝ, (p,q)∈O g := by
    by_contra! h
    have hEq : p.toFiniteMeasure=q.toFiniteMeasure :=
      FiniteMeasure.ext_of_forall_integral_eq (fun g => not_not.mp (h g))
    exact hne (Subtype.ext (congrArg FiniteMeasure.toMeasure hEq))
  have hh : (p,q)∈⋃ g, O g := mem_iUnion.mpr hEx
  rw [←hCover] at hh
  obtain ⟨g,hg⟩ := mem_iUnion.mp hh
  obtain ⟨hgT,hgp⟩ := mem_iUnion.mp hg
  have hR : g∈range f := hf ▸ mem_insert_of_mem _ hgT
  obtain ⟨j,rfl⟩ := hR
  exact hgp (congrFun he j)

end

def orbitEmpirical {X : Type*} [MeasurableSpace X] (T : X→X) (x : X) (n : ℕ) :
    ProbabilityMeasure X :=
  plaqueAverage (fun k => ⟨Measure.dirac ((T^[k]) x),Measure.dirac.isProbabilityMeasure⟩) n

theorem orbitEmpirical_test {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (T : X→X) (x : X) (f : X →ᵇ ℝ) (n : ℕ) :
    (∫ y, f y ∂(orbitEmpirical T x n : Measure X))=birkhoffAverage ℝ T f (n+1) x := by
  unfold orbitEmpirical
  rw [plaqueAverage_integral,real_birkhoffAverage_eq_div]
  simp only [ProbabilityMeasure.toMeasure,integral_dirac,birkhoffSum,Nat.cast_add,Nat.cast_one,div_eq_mul_inv,mul_comm,one_mul]

theorem orbitEmpirical_limit_invariant {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (T : X→X) (hT : Continuous T) (x : X) {p : ProbabilityMeasure X}
    (hP : Tendsto (orbitEmpirical T x) atTop (𝓝 p)) :
    MeasurePreserving T (p:Measure X) (p:Measure X) := by
  let u (k : ℕ) : ProbabilityMeasure X := ⟨Measure.dirac ((T^[k]) x),Measure.dirac.isProbabilityMeasure⟩
  have hShift (k : ℕ) : (u k).map hT.measurable.aemeasurable=u (k+1) := by
    apply Subtype.ext
    change (Measure.dirac ((T^[k]) x)).map T=Measure.dirac ((T^[k+1]) x)
    rw [Measure.map_dirac' hT.measurable,iterate_succ_apply']
  refine ⟨hT.measurable,?_⟩
  exact plaqueAverage_limit_invariant T hT u u hShift
    (fun f => by simpa only [sub_self] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0)))
    tendsto_id hP

set_option maxHeartbeats 800000 in
/-- A weak-Borel empirical-law selector for a compact invariant
system. The selector is constant wherever all bounded continuous
upper averages agree, a condition verified on entire plaques.
Ergodicity of the selected laws is a separate step. -/
theorem exists_invariant_empirical_selector {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (T : X→X) (hT : Continuous T)
    (μ : ProbabilityMeasure X) (hμ : MeasurePreserving T (μ:Measure X) (μ:Measure X)) :
    ∃ q : X→ProbabilityMeasure X,
      Measurable[_,borel (ProbabilityMeasure X)] q ∧
      (∀ x, q (T x)=q x) ∧
      (∀ᵐ x ∂(μ : Measure X), Tendsto (orbitEmpirical T x) atTop (𝓝 (q x))) ∧
      (∀ᵐ x ∂(μ : Measure X), MeasurePreserving T (q x : Measure X) (q x : Measure X)) ∧
      ∀ x y, (∀ f : X →ᵇ ℝ, plaqueUpperAverage T f x=plaqueUpperAverage T f y) → q x=q y := by
  let P := ProbabilityMeasure X
  letI : Nonempty P := ⟨μ⟩
  letI : MeasurableSpace P := borel _
  letI : BorelSpace P := ⟨rfl⟩
  obtain ⟨f,hTest⟩ := exists_countable_probability_tests (X:=X)
  let moments (p : P) (j : ℕ) := ∫ x, f j x ∂(p : Measure X)
  have hmC : Continuous moments := continuous_pi fun j =>
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction (f j)
  have hmE : IsClosedEmbedding moments := hmC.isClosedEmbedding hTest
  let mE := hmE.measurableEmbedding
  let signature (x : X) (j : ℕ) := plaqueUpperAverage T (f j) x
  let q : X→P := mE.invFun ∘ signature
  have hxBound (j : ℕ) (x : X) : |f j x|≤‖f j‖ := by simpa only [Real.norm_eq_abs] using (f j).norm_coe_le_norm x
  have hs : Measurable signature := measurable_pi_lambda _ fun j =>
    Measurable.limsup (measurable_real_birkhoffAverage hμ.measurable (f j).continuous.measurable)
  have hInv (x : X) : q (T x)=q x := by
    have h := funext fun j => birkhoffAverage_limsup_shift T (hxBound j) x
    exact congrArg mE.invFun h
  have hP (x : X) (hx : ∀ j, Tendsto (fun n : ℕ => birkhoffAverage ℝ T (f j) n x)
      atTop (𝓝 (signature x j))) : Tendsto (orbitEmpirical T x) atTop (𝓝 (q x)) := by
    have hMom : Tendsto (moments ∘ orbitEmpirical T x) atTop (𝓝 (signature x)) := by
      apply tendsto_pi_nhds.2
      intro j
      simpa only [moments,Function.comp_def,orbitEmpirical_test] using (hx j).comp (tendsto_add_atTop_nat 1)
    obtain ⟨τ,φ,hφ,hτ⟩ := CompactSpace.tendsto_subseq (orbitEmpirical T x)
    have hEq : moments τ=signature x := tendsto_nhds_unique
      (hmC.continuousAt.tendsto.comp hτ) (by simpa only [Function.comp_def] using hMom.comp hφ.tendsto_atTop)
    have hQ : q x=τ := by
      unfold q
      rw [Function.comp_apply,←hEq]
      exact mE.leftInverse_invFun τ
    rw [hQ]
    exact hmE.tendsto_nhds_iff.mpr (hEq.symm ▸ hMom)
  have hAe : ∀ᵐ x ∂(μ : Measure X), Tendsto (orbitEmpirical T x) atTop (𝓝 (q x)) := by
    have hEach (j : ℕ) :=
      plaque_birkhoff_ae_tendsto hμ (f j).continuous.measurable (hxBound j)
    exact (ae_all_iff.mpr hEach).mono fun {x} hx => hP x hx
  refine ⟨q,mE.measurable_invFun.comp hs,hInv,hAe,hAe.mono (fun {x} hx =>
    orbitEmpirical_limit_invariant T hT x hx),?_⟩
  intro x y h
  exact congrArg mE.invFun (funext fun j => h (f j))

#print axioms exists_countable_probability_tests
#print axioms orbitEmpirical_limit_invariant
#print axioms exists_invariant_empirical_selector

end
end BasinCrisis
