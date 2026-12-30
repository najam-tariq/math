import NT.QuantumInformation.BellInjection.GaussianRadial
import Mathlib.Analysis.InnerProductSpace.ProdL2

open MeasureTheory ProbabilityTheory WithLp
open scoped Classical BigOperators ENNReal InnerProductSpace
namespace FastScramblers
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev DoubleEuclidean (E : Type*) := WithLp 2 (E×E)

def gaussianRotatePair (t : ℝ) (p : E×E) : E×E :=
  (Real.cos t • p.1+Real.sin t • p.2,(-Real.sin t) • p.1+Real.cos t • p.2)

lemma gaussianRotatePair_norm_sq (t : ℝ) (x y : E) :
    ‖(gaussianRotatePair t (x,y)).1‖^2+‖(gaussianRotatePair t (x,y)).2‖^2 =
      ‖x‖^2+‖y‖^2 := by
  simp only [gaussianRotatePair,norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_smul_left,real_inner_smul_right,neg_sq]
  have h := Real.sin_sq_add_cos_sq t
  calc
    _ = (Real.sin t^2+Real.cos t^2)*(‖x‖^2+‖y‖^2) := by ring
    _ = _ := by rw [h,one_mul]

def gaussianPairIsometry (t : ℝ) :
    DoubleEuclidean E →ₗᵢ[ℝ] DoubleEuclidean E where
  toFun p := toLp 2 (gaussianRotatePair t (ofLp p))
  map_add' := by
    intro p q
    rw [← WithLp.toLp_add]
    apply congrArg (toLp 2)
    apply Prod.ext
    · change Real.cos t • (p.fst+q.fst)+Real.sin t • (p.snd+q.snd) =
        (Real.cos t • p.fst+Real.sin t • p.snd)+(Real.cos t • q.fst+Real.sin t • q.snd)
      simp only [smul_add]
      abel
    · change (-Real.sin t) • (p.fst+q.fst)+Real.cos t • (p.snd+q.snd) =
        ((-Real.sin t) • p.fst+Real.cos t • p.snd)+((-Real.sin t) • q.fst+Real.cos t • q.snd)
      simp only [smul_add]
      abel
  map_smul' := by
    intro r p
    change toLp 2 (gaussianRotatePair t (r • (ofLp p))) =
      r • toLp 2 (gaussianRotatePair t (ofLp p))
    rw [← WithLp.toLp_smul]
    apply congrArg (toLp 2)
    apply Prod.ext
    · change Real.cos t • (r • p.fst)+Real.sin t • (r • p.snd) =
        r • (Real.cos t • p.fst+Real.sin t • p.snd)
      simp only [smul_add,smul_smul,mul_comm r]
    · change (-Real.sin t) • (r • p.fst)+Real.cos t • (r • p.snd) =
        r • ((-Real.sin t) • p.fst+Real.cos t • p.snd)
      simp only [smul_add,smul_smul,mul_comm r]
  norm_map' := by
    intro p
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [prod_norm_sq_eq_of_L2,prod_norm_sq_eq_of_L2]
    exact gaussianRotatePair_norm_sq t p.fst p.snd

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def gaussianPairIsometryEquiv (t : ℝ) :
    DoubleEuclidean E ≃ₗᵢ[ℝ] DoubleEuclidean E := by
  letI : FiniteDimensional ℝ (DoubleEuclidean E) :=
    (WithLp.linearEquiv 2 ℝ (E×E)).symm.finiteDimensional
  let T := gaussianPairIsometry (E := E) t
  exact LinearIsometryEquiv.ofSurjective T
    (LinearMap.surjective_of_injective (f := T.toLinearMap) (show Function.Injective T.toLinearMap from T.injective))

@[simp] lemma gaussianPairIsometryEquiv_apply (t : ℝ) (p : E×E) :
    gaussianPairIsometryEquiv t (toLp 2 p : DoubleEuclidean E) = toLp 2 (gaussianRotatePair t p) :=
  rfl

lemma finrank_double :
    Module.finrank ℝ (DoubleEuclidean E) = Module.finrank ℝ E+Module.finrank ℝ E := by
  rw [(WithLp.linearEquiv 2 ℝ (E×E)).finrank_eq,Module.finrank_prod]

lemma radial_double_profile (x y : E) :
    standardRadialProfile (Module.finrank ℝ E) ‖x‖*standardRadialProfile (Module.finrank ℝ E) ‖y‖ =
      standardRadialProfile (Module.finrank ℝ (DoubleEuclidean E)) ‖(toLp 2 (x,y) : DoubleEuclidean E)‖ := by
  rw [finrank_double]
  simp only [standardRadialProfile,prod_norm_sq_eq_of_L2]
  change ENNReal.ofReal _*ENNReal.ofReal _ =
    ENNReal.ofReal ((1/Real.sqrt (2*Real.pi))^(Module.finrank ℝ E+Module.finrank ℝ E)*
      Real.exp (- (‖x‖^2+‖y‖^2)/2))
  rw [← ENNReal.ofReal_mul (by positivity),pow_add,
    show -(‖x‖^2+‖y‖^2)/2=(-‖x‖^2/2)+(-‖y‖^2/2) by ring,Real.exp_add]
  congr 1
  ring

/-- Two independent standard Gaussians give the standard Gaussian on
the doubled Euclidean space. This identifies the rotated components
with the original independent law. -/
theorem stdGaussian_prod_map_toLp :
    ((stdGaussian E).prod (stdGaussian E)).map (toLp 2) =
      stdGaussian (DoubleEuclidean E) := by
  let F := DoubleEuclidean E
  letI : FiniteDimensional ℝ F := (WithLp.linearEquiv 2 ℝ (E×E)).symm.finiteDimensional
  let w : F → ℝ≥0∞ := fun x => standardRadialProfile (Module.finrank ℝ F) ‖x‖
  have hw : Measurable w := (standardRadialProfile_measurable _).comp continuous_norm.measurable
  have hm := (measurePreserving_withDensity_comp (WithLp.volume_preserving_toLp E E) hw).map_eq
  have hμ : (stdGaussian E).prod (stdGaussian E) =
      (volume : Measure (E×E)).withDensity (w ∘ toLp 2) := by
    have hmE : Measurable (fun x : E => standardRadialProfile (Module.finrank ℝ E) ‖x‖) :=
      (standardRadialProfile_measurable _).comp continuous_norm.measurable
    rw [stdGaussian_radial (E := E),prod_withDensity hmE hmE,← Measure.volume_eq_prod]
    congr 1
    funext x
    exact radial_double_profile x.1 x.2
  rw [hμ,hm]
  exact (stdGaussian_radial (E := F)).symm

/-- Rotating two independent standard Gaussians preserves their
joint product law, for every rotation angle. -/
theorem gaussianRotatePair_preserving (t : ℝ) :
    MeasurePreserving (gaussianRotatePair t : E×E → E×E)
      ((stdGaussian E).prod (stdGaussian E)) ((stdGaussian E).prod (stdGaussian E)) := by
  let μ := (stdGaussian E).prod (stdGaussian E)
  let e := MeasurableEquiv.toLp 2 (E×E)
  let u := gaussianPairIsometryEquiv (E := E) t
  have hu : Measurable u := u.continuous.measurable
  have hr : Measurable (gaussianRotatePair t : E×E → E×E) := by
    unfold gaussianRotatePair
    fun_prop
  have hcomp : e ∘ gaussianRotatePair t = u ∘ e := by
    funext x
    exact (gaussianPairIsometryEquiv_apply t x).symm
  have hmap : μ.map e = stdGaussian (DoubleEuclidean E) := stdGaussian_prod_map_toLp
  have hrot : (μ.map (gaussianRotatePair t)).map e = μ.map e := by
    rw [Measure.map_map e.measurable hr,hcomp,← Measure.map_map hu e.measurable,hmap,stdGaussian_map u]
  refine ⟨hr,?_⟩
  exact e.map_measurableEquiv_injective hrot

/-- Gaussian energy in direction L equals its squared operator norm.
It is the fiber integral used in rotation interpolation. -/
theorem stdGaussian_integral_sq_dual (L : StrongDual ℝ E) :
    (∫ x,(L x)^2 ∂stdGaussian E) = ‖L‖^2 := by
  have h := variance_dual_stdGaussian L
  rw [variance_eq_integral L.continuous.aemeasurable,integral_strongDual_stdGaussian] at h
  simpa only [sub_zero] using h

#print axioms stdGaussian_prod_map_toLp
#print axioms gaussianRotatePair_preserving
#print axioms stdGaussian_integral_sq_dual

end
end FastScramblers
