import NT.QuantumInformation.BellInjection.GaussianLipschitzVariance
import NT.QuantumInformation.BellInjection.ComplexHaarGaussian
import NT.QuantumInformation.BellInjection.SphereCutoff
import NT.QuantumInformation.BellInjection.EntropyCutLipschitz

open MeasureTheory ProbabilityTheory Set Metric Matrix
open scoped Classical ENNReal NNReal Matrix
namespace FastScramblers
noncomputable section

lemma variance_le_sq_about {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) (b : ℝ) :
    variance f μ ≤ ∫ x,(f x-b)^2 ∂μ := by
  let g := fun x => f x-b
  have hG : MemLp g 2 μ := hf.sub (memLp_const b)
  have hvar := variance_eq_sub hG
  change variance g μ=(∫ x,g x^2 ∂μ)-(∫ x,g x ∂μ)^2 at hvar
  change variance f μ≤∫ x,g x^2 ∂μ
  rw [← variance_sub_const hf.aestronglyMeasurable b]
  change variance g μ ≤ _
  linarith only [hvar,sq_nonneg (∫ x,g x ∂μ)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

lemma gaussianNonzero_val_pushforward :
    (gaussianNonzeroMeasure E).map (Subtype.val : GaussianNonzero E → E) = stdGaussian E := by
  unfold gaussianNonzeroMeasure
  rw [map_comap_subtype_coe (measurableSet_singleton _).compl]
  ext s hs
  rw [Measure.restrict_apply hs]
  exact measure_diff_null stdGaussian_singleton_zero

/-- Dimension-decaying variance for the exact volume-induced sphere
probability. A bounded Lipschitz ambient extension is clamped at
radius sqrt(real dimension)/2. Gaussian rotation bounds its variance,
and the small-radius tail bounds the error of this replacement. -/
theorem uniformSphere_variance_le_of_lipschitz {f : UnitSphere E → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) :
    variance f (uniformSphere E) ≤ 320*(L:ℝ)^2/(Module.finrank ℝ E:ℝ) := by
  let n := Module.finrank ℝ E
  let r : ℝ := Real.sqrt (n:ℝ)/2
  have hn : 0<n := Module.finrank_pos
  have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hr : 0<r := div_pos (Real.sqrt_pos.mpr hn') (by norm_num)
  have hr2 : r^2=(n:ℝ)/4 := by
    unfold r
    rw [div_pow,Real.sq_sqrt hn'.le]
    norm_num
  obtain ⟨x₀,hx₀⟩ := (NormedSpace.sphere_nonempty (x := (0:E)) (r := 1)).mpr zero_le_one
  let u₀ : UnitSphere E := ⟨x₀,hx₀⟩
  obtain ⟨g,hg,hagree,hClip⟩ := sphere_has_bounded_extension hf u₀
  let H := g ∘ radialClamp r
  let μ := stdGaussian E
  let ν := gaussianNonzeroMeasure E
  let X := f ∘ gaussianDirection E
  let Y := H ∘ (Subtype.val : GaussianNonzero E → E)
  let B : Set (GaussianNonzero E) := {x | ‖(x:E)‖^2≤(n:ℝ)/4}
  have hLipH : LipschitzWith (L*Real.toNNReal (2/r)) H := hg.comp (radialClamp_lipschitz hr)
  have hHX : Measurable H := hLipH.continuous.measurable
  have hXm : Measurable X := hf.continuous.measurable.comp gaussianDirection_measurable
  have hYm : Measurable Y := hHX.comp measurable_subtype_coe
  have hXY (x : GaussianNonzero E) : |X x-Y x|≤4*(L:ℝ) := by
    have hx : |X x-f u₀|≤2*(L:ℝ) := by
      rw [show X x=g (gaussianDirection E x : E) from (hagree _).symm]
      exact hClip _
    have hy : |Y x-f u₀|≤2*(L:ℝ) := hClip _
    have ha := abs_sub_le (X x) (f u₀) (Y x)
    rw [abs_sub_comm (f u₀) (Y x)] at ha
    linarith only [ha,hx,hy]
  have hXY_exact (x : GaussianNonzero E) (hx : x ∉ B) : X x=Y x := by
    have hm : r≤‖(x:E)‖ := by
      apply (sq_le_sq₀ hr.le (norm_nonneg _)).mp
      rw [hr2]
      exact le_of_lt (lt_of_not_ge hx)
    change f (gaussianDirection E x)=g (radialClamp r (x:E))
    rw [radialClamp_eq_direction x hm,hagree]
  have hBoundH (x : E) : ‖H x‖ ≤ 2*(L:ℝ)+|f u₀| := by
    rw [Real.norm_eq_abs,show H x=(H x-f u₀)+f u₀ by ring]
    exact (abs_add_le _ _).trans (add_le_add_left (hClip _) _)
  have hLpH : MemLp H 2 μ := MemLp.of_bound hHX.aestronglyMeasurable _
    (Filter.Eventually.of_forall hBoundH)
  have hv := gaussianNonzero_val_pushforward (E := E)
  have hLpY : MemLp Y 2 ν := hLpH.comp_measurePreserving ⟨measurable_subtype_coe,hv⟩
  have hLpX : MemLp X 2 ν := by
    apply MemLp.of_bound hXm.aestronglyMeasurable (2*(L:ℝ)+|f u₀|)
    exact Filter.Eventually.of_forall fun x => by
      change ‖f (gaussianDirection E x)‖≤_
      rw [← hagree]
      rw [Real.norm_eq_abs,show g (gaussianDirection E x : E)=
        (g (gaussianDirection E x : E)-f u₀)+f u₀ by ring]
      exact (abs_add_le _ _).trans (add_le_add_left (hClip _) _)
  have hBmeas : MeasurableSet B := measurableSet_le (measurable_subtype_coe.norm.pow_const _) measurable_const
  have hBad : ν.real B≤8/(n:ℝ) := by
    let C : Set E := {x | ‖x‖^2≤(n:ℝ)/4}
    have hCm : MeasurableSet C := measurableSet_le (continuous_norm.measurable.pow_const _) measurable_const
    have hmap := Measure.map_apply (μ := ν) (f := (Subtype.val : GaussianNonzero E → E))
      measurable_subtype_coe hCm
    rw [hv] at hmap
    change μ C=ν B at hmap
    have ht := stdGaussian_smallRadius_le (E := E) hn (rfl : Module.finrank ℝ E=n)
    change (ν B).toReal ≤ _
    rw [← hmap]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ht).trans_eq (ENNReal.toReal_ofReal (by positivity))
  have hResidual : (∫ x,(X x-Y x)^2 ∂ν) ≤ 128*(L:ℝ)^2/(n:ℝ) := by
    have hInt := (hLpX.sub hLpY).integrable_sq
    let C : ℝ := (4*(L:ℝ))^2
    have hC : 0≤C := sq_nonneg _
    have hInt' : Integrable (B.indicator (fun _ => C)) ν := (integrable_const _).indicator hBmeas
    have hp (x : GaussianNonzero E) : (X x-Y x)^2≤B.indicator (fun _ => C) x := by
      by_cases hx : x∈B
      · rw [Set.indicator_of_mem hx]
        simpa only [sq_abs] using
          (sq_le_sq₀ (abs_nonneg _) (by positivity : 0≤4*(L:ℝ))).mpr (hXY x)
      · rw [Set.indicator_of_notMem hx,hXY_exact x hx,sub_self,zero_pow (by decide : 2≠0)]
    have he := integral_mono hInt hInt' hp
    rw [integral_indicator hBmeas,setIntegral_const,smul_eq_mul] at he
    exact he.trans ((mul_le_mul_of_nonneg_right hBad hC).trans_eq (by unfold C; ring))
  have hVarY : variance Y ν ≤ 32*(L:ℝ)^2/(n:ℝ) := by
    have hmap := variance_map (X := H) (μ := ν) (Y := (Subtype.val : GaussianNonzero E → E))
      hHX.aemeasurable measurable_subtype_coe.aemeasurable
    rw [hv] at hmap
    change variance H μ=variance Y ν at hmap
    rw [← hmap]
    have hb := stdGaussian_variance_le_of_lipschitz hLipH hLpH
    refine hb.trans ?_
    rw [NNReal.coe_mul,Real.coe_toNNReal _ (by positivity)]
    have hPi : (Real.pi/2)^2/2≤2 := by
      nlinarith only [Real.pi_pos,Real.pi_lt_four,
        mul_nonneg Real.pi_pos.le (show 0≤4-Real.pi by linarith [Real.pi_lt_four])]
    calc
      _ ≤ 2*((L:ℝ)*(2/r))^2 := mul_le_mul_of_nonneg_right hPi (sq_nonneg _)
      _ = 8*(L:ℝ)^2/r^2 := by ring
      _ = _ := by rw [hr2]; ring
  have hmap := variance_map (X := f) (μ := ν) (Y := gaussianDirection E)
    hf.continuous.measurable.aemeasurable gaussianDirection_measurable.aemeasurable
  rw [gaussianDirection_pushforward] at hmap
  change variance f (uniformSphere E)=variance X ν at hmap
  rw [hmap]
  let b := ∫ x,Y x ∂ν
  have h₂ : MemLp (fun x => Y x-b) 2 ν := hLpY.sub (memLp_const b)
  have h₃ : MemLp (fun x => X x-b) 2 ν := hLpX.sub (memLp_const b)
  have he : (∫ x,(X x-b)^2 ∂ν) ≤ 2*variance Y ν+2*(∫ x,(X x-Y x)^2 ∂ν) := by
    have hInt₁ : Integrable (fun x => (Y x-b)^2) ν := h₂.integrable_sq
    have hInt₂ : Integrable (fun x => (X x-Y x)^2) ν := (hLpX.sub hLpY).integrable_sq
    have hs := integral_mono h₃.integrable_sq
      ((hInt₁.const_mul 2).add (hInt₂.const_mul 2))
      (fun x => by
        change (X x-b)^2 ≤ 2*(Y x-b)^2+2*(X x-Y x)^2
        nlinarith only [sq_nonneg ((Y x-b)-(X x-Y x))])
    have heq : (∫ x,2*(Y x-b)^2+2*(X x-Y x)^2 ∂ν) =
        2*(∫ x,(Y x-b)^2 ∂ν)+2*(∫ x,(X x-Y x)^2 ∂ν) := by
      calc
        _ = (∫ x,2*(Y x-b)^2 ∂ν)+(∫ x,2*(X x-Y x)^2 ∂ν) :=
          integral_add (hInt₁.const_mul 2) (hInt₂.const_mul 2)
        _ = _ := by simp only [integral_const_mul]
    change (∫ x,(X x-b)^2 ∂ν) ≤ (∫ x,2*(Y x-b)^2+2*(X x-Y x)^2 ∂ν) at hs
    rw [heq,← variance_eq_integral hYm.aemeasurable] at hs
    exact hs
  have hrB := (variance_le_sq_about hLpX b).trans he
  change _ ≤ 320*(L:ℝ)^2/(n:ℝ)
  calc
    _ ≤ _ := hrB
    _ ≤ 2*(32*(L:ℝ)^2/(n:ℝ))+2*(128*(L:ℝ)^2/(n:ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left hVarY (by norm_num))
        (mul_le_mul_of_nonneg_left hResidual (by norm_num))
    _ = _ := by ring

section complex

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

local instance realHaarVarianceHilbert : InnerProductSpace ℝ (EuclideanSpace ℂ I) :=
  InnerProductSpace.complexToReal

local instance realHaarVarianceFiniteDimensional : FiniteDimensional ℝ (EuclideanSpace ℂ I) :=
  FiniteDimensional.trans ℝ ℂ (EuclideanSpace ℂ I)

/-- The variance bound on the exact complex Haar reservoir law, in
the extended-real format accepted by the finite-net selection lemma. -/
theorem complexHaar_evariance_le_of_lipschitz {f : ComplexUnitSphere I → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) :
    evariance f (complexHaarInput I) ≤ ENNReal.ofReal (160*(L:ℝ)^2/(Fintype.card I:ℝ)) := by
  letI : CompactSpace (ComplexUnitSphere I) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hLp : MemLp f 2 (complexHaarInput I) :=
    hf.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← hLp.ofReal_variance_eq]
  apply ENNReal.ofReal_le_ofReal
  have h := uniformSphere_variance_le_of_lipschitz (E := EuclideanSpace ℂ I) hf
  rw [complexReservoir_real_dimension I,Nat.cast_mul,Nat.cast_ofNat] at h
  change variance f (complexHaarInput I) ≤ _ at h
  exact h.trans_eq (by ring)

variable {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]

/-- Variance budgets for the actual two cut observables. The same
ambient reservoir dimension controls the trace and entropy tails. -/
theorem complexHaar_cut_observables_evariance (W : Matrix (A×B) I ℂ) (hW : Wᴴ*W=1) :
    evariance (fun ξ => dualTraceNorm (haarCutDelta W ξ)) (complexHaarInput I) ≤
      ENNReal.ofReal (640/(Fintype.card I:ℝ)) ∧
    evariance (fun ξ => vonNeumannEntropy (haarOutputCut W ξ)) (complexHaarInput I) ≤
      ENNReal.ofReal (64000*(1+Real.log (Fintype.card A:ℝ))^2/(Fintype.card I:ℝ)) := by
  constructor
  · have h := complexHaar_evariance_le_of_lipschitz (haarCutDelta_traceNorm_lipschitz W hW)
    have he : 160*(2:ℝ)^2=640 := by norm_num
    exact h.trans_eq (congrArg ENNReal.ofReal (congrArg (fun x : ℝ => x/(Fintype.card I:ℝ)) he))
  · have h := complexHaar_evariance_le_of_lipschitz (haarCutEntropy_lipschitz W hW)
    apply h.trans_eq
    apply congrArg ENNReal.ofReal
    change 160*(20*(1+Real.log (Fintype.card A:ℝ)))^2/(Fintype.card I:ℝ) = _
    ring

end complex

#print axioms uniformSphere_variance_le_of_lipschitz
#print axioms complexHaar_evariance_le_of_lipschitz
#print axioms complexHaar_cut_observables_evariance

end
end FastScramblers
