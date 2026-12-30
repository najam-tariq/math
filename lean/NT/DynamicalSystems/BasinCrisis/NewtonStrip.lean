import NT.DynamicalSystems.BasinCrisis.FourierReconstruction
import NT.DynamicalSystems.BasinCrisis.SlowProjectiveLinearization

namespace BasinCrisis

open Set Function MeasureTheory

noncomputable section

def stripRealPoint {s : ℝ} (hs : 0 < s) : C(ℝ, fourierStrip s) :=
  ⟨fun x => ⟨(x : ℂ), by simpa [fourierStrip] using hs⟩,
    Complex.continuous_ofReal.subtype_mk _⟩

theorem stripTranslation_realPoint {s : ℝ} (hs : 0 < s) (α x : ℝ) :
    stripTranslation s α (stripRealPoint hs x) = stripRealPoint hs (x + α) :=
  Subtype.ext (Complex.ofReal_add x α).symm

/-- The actual integral mean, a linear functional on bounded continuous
strip functions. -/
def stripMean {s : ℝ} (hs : 0 < s) : StripFunction s →ₗ[ℂ] ℂ where
  toFun f := ∫ x : ℝ in 0..1, f (stripRealPoint hs x)
  map_add' f g := by
    change (∫ x : ℝ in 0..1, f (stripRealPoint hs x) + g (stripRealPoint hs x)) = _
    exact intervalIntegral.integral_add
      (f.continuous.comp (stripRealPoint hs).continuous |>.intervalIntegrable 0 1)
      (g.continuous.comp (stripRealPoint hs).continuous |>.intervalIntegrable 0 1)
  map_smul' c f := by
    change (∫ x : ℝ in 0..1, c • f (stripRealPoint hs x)) = c • _
    exact intervalIntegral.integral_smul c _

theorem stripMean_unfold {s : ℝ} (hs : 0 < s) (f : StripFunction s) :
    stripMean hs f = ∫ x : ℝ in 0..1, stripExtend f (x : ℂ) := by
  unfold stripMean
  apply congrArg (fun g : ℝ → ℂ => ∫ x : ℝ in 0..1, g x)
  funext x
  exact (stripExtend_apply f (stripRealPoint hs x).property).symm

theorem stripMean_one {s : ℝ} (hs : 0 < s) : stripMean hs 1 = 1 := by
  change (∫ _x : ℝ in 0..1, (1 : ℂ)) = 1
  simp

theorem norm_stripMean_le {s : ℝ} (hs : 0 < s) (f : StripFunction s) : ‖stripMean hs f‖ ≤ ‖f‖ := by
  change ‖∫ x : ℝ in 0..1, f (stripRealPoint hs x)‖ ≤ ‖f‖
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (C := ‖f‖) (fun x _ => f.norm_coe_le_norm (stripRealPoint hs x))
  simpa using hh

def stripInclusion {s R : ℝ} (h : s ≤ R) : C(fourierStrip s, fourierStrip R) :=
  ⟨fun x => ⟨x.val, lt_of_lt_of_le x.property h⟩, continuous_subtype_val.subtype_mk _⟩

/-- Restriction to a narrower width commutes with the analytic data
operations, with no increase in the supremum norm. -/
def stripRestrict {s R : ℝ} (h : s ≤ R) : StripFunction R →ₐ[ℂ] StripFunction s where
  toFun f := f.compContinuous (stripInclusion h)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp] theorem stripRestrict_apply {s R : ℝ} (h : s ≤ R) (f : StripFunction R) (z : fourierStrip s) :
    stripRestrict h f z = f (stripInclusion h z) := rfl

theorem stripRestrict_norm_le {s R : ℝ} (h : s ≤ R) (f : StripFunction R) :
    ‖stripRestrict h f‖ ≤ ‖f‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun z => f.norm_coe_le_norm (stripInclusion h z)

theorem stripRestrict_holomorphic {s R : ℝ} (h : s ≤ R) {f : StripFunction R}
    (hf : StripHolomorphic f) : StripHolomorphic (stripRestrict h f) := by
  apply (hf.mono (fun _ hz => lt_of_lt_of_le hz h)).congr
  intro z hz
  rw [stripExtend_apply _ hz, stripExtend_apply _ (lt_of_lt_of_le hz h)]
  rfl

theorem stripRestrict_periodic {s R : ℝ} (h : s ≤ R) {f : StripFunction R}
    (hf : StripPeriodic f) : StripPeriodic (stripRestrict h f) :=
  fun z => hf (stripInclusion h z)

theorem stripRestrict_shift {s R : ℝ} (h : s ≤ R) (α : ℝ) (f : StripFunction R) :
    stripRestrict h (stripShift α f) = stripShift α (stripRestrict h f) := rfl

theorem stripRestrict_mean {s R : ℝ} (h : s ≤ R) (hs : 0 < s) (hR : 0 < R) (f : StripFunction R) :
    stripMean hs (stripRestrict h f) = stripMean hR f := rfl

/-- On the whole complex plane the zero extension of the strip retains
its real period, since the real shift also preserves the complement. -/
theorem stripExtend_periodic {s : ℝ} {f : StripFunction s}
    (h : StripPeriodic f) : Periodic (stripExtend f) 1 := by
  intro z
  by_cases hz : z ∈ fourierStrip s
  · have hz' : z + 1 ∈ fourierStrip s := by simpa using strip_real_add_mem hz 1
    rw [stripExtend_apply _ hz', stripExtend_apply _ hz]
    exact h ⟨z, hz⟩
  · have hz' : z + 1 ∉ fourierStrip s := by simpa [fourierStrip] using hz
    classical
    simp [stripExtend, dif_neg hz, dif_neg hz']

def stripShiftLinear (s α : ℝ) : StripFunction s →ₗ[ℂ] StripFunction s where
  toFun := stripShift α
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The exact cohomology operator in the sign of the archived Newton rows. -/
def stripCohomology (s α : ℝ) : StripFunction s →ₗ[ℂ] StripFunction s :=
  LinearMap.id - stripShiftLinear s α

/-- The exact fast row in the archived Newton equations. -/
def stripFastLinear {s : ℝ} (α : ℝ) (Λ : StripFunction s) : StripFunction s →ₗ[ℂ] StripFunction s :=
  LinearMap.mulLeft ℂ Λ - stripShiftLinear s α

theorem stripCohomology_one (s α : ℝ) : stripCohomology s α 1 = 0 := by
  ext z
  change (1 : ℂ) - 1 = 0
  exact sub_self _

theorem stripMean_shift {s α : ℝ} (hs : 0 < s) {f : StripFunction s} (hp : StripPeriodic f) :
    stripMean hs (stripShift α f) = stripMean hs f := by
  let k : ℝ → ℂ := fun x => f (stripRealPoint hs x)
  have hk : Periodic k 1 := fun x => by
    change f (stripRealPoint hs (x + 1)) = f (stripRealPoint hs x)
    rw [← stripTranslation_realPoint]
    exact hp (stripRealPoint hs x)
  have h := hk.intervalIntegral_add_eq α 0
  change (∫ x : ℝ in 0..1, f (stripTranslation s α (stripRealPoint hs x))) = _
  simp only [stripTranslation_realPoint]
  change (∫ x : ℝ in 0..1, k (x + α)) = ∫ x : ℝ in 0..1, k x
  rw [intervalIntegral.integral_comp_add_right]
  simpa only [zero_add, add_zero, add_comm] using h

theorem stripMean_cohomology {s α : ℝ} (hs : 0 < s) {f : StripFunction s} (hp : StripPeriodic f) :
    stripMean hs (stripCohomology s α f) = 0 := by
  change stripMean hs (f - stripShift α f) = 0
  rw [map_sub, stripMean_shift hs hp, sub_self]

theorem stripHolomorphic_const {s : ℝ} (c : ℂ) :
    StripHolomorphic (BoundedContinuousFunction.const (fourierStrip s) c) := by
  apply (differentiableOn_const (c := c)).congr
  intro z hz
  rw [stripExtend_apply _ hz]
  rfl

/-- Zero-mean analytic inverse on the concrete bounded strip space.
Subtracting the solution mean fixes the constant ambiguity and costs
at most a factor two in the supremum estimate. -/
theorem strip_cohomology_solve {R t r s γ τ α : ℝ}
    (hs : 0 < s) (hsr : s < r) (hrt : r < t) (htR : t < R)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) {p : ℕ} (hp : τ ≤ p)
    (f : StripFunction R) (fh : StripHolomorphic f) (fp : StripPeriodic f)
    (hm : stripMean (hs.trans (hsr.trans (hrt.trans htR))) f = 0) :
    ∃ u : StripFunction s, StripHolomorphic u ∧ StripPeriodic u ∧ stripMean hs u = 0 ∧
      stripCohomology s α u = stripRestrict (hsr.trans (hrt.trans htR)).le f ∧
      let q := Real.exp (-(2 * Real.pi * (t - r)))
      ‖u‖ ≤ 2 * (((p.factorial : ℝ) / (2 * Real.pi * (r - s)) ^ p) /
          (4 * γ) * (‖f‖ * ((1 + q) / (1 - q)))) := by
  let E := (hsr.trans (hrt.trans htR)).le
  have hneg : DifferentiableOn ℂ (fun z => -stripExtend f z) (fourierStrip R) := fh.neg
  have hper : Periodic (fun z => -stripExtend f z) 1 := fun z => congrArg Neg.neg (stripExtend_periodic fp z)
  have hb (z : ℂ) (hz : |z.im| ≤ t) : ‖-stripExtend f z‖ ≤ ‖f‖ := by
    rw [norm_neg, stripExtend_apply _ (hz.trans_lt htR)]
    exact f.norm_coe_le_norm _
  have hmean := hm
  rw [stripMean_unfold] at hmean
  have hnm : (∫ x : ℝ in 0..1, -stripExtend f (x : ℂ)) = 0 := by
    rw [intervalIntegral.integral_neg, hmean, neg_zero]
  obtain ⟨u, ha, hpe, he, hu⟩ := analytic_rotation_solve hs hsr hrt htR hγ hα hp hneg hper hb hnm
  let q := Real.exp (-(2 * Real.pi * (t - r)))
  let C := ((p.factorial : ℝ) / (2 * Real.pi * (r - s)) ^ p) / (4 * γ) *
    (‖f‖ * ((1 + q) / (1 - q)))
  have huC (z : fourierStrip s) : ‖u z‖ ≤ C := hu z z.property.le
  let U := BoundedContinuousFunction.ofNormedAddCommGroup (fun z : fourierStrip s => u z)
    ha.continuousOn.restrict C huC
  have hC : 0 ≤ C := (norm_nonneg _).trans (hu 0 (by simpa using hs.le))
  have hU : ‖U‖ ≤ C := (BoundedContinuousFunction.norm_le hC).2 huC
  have hUh : StripHolomorphic U := by
    apply ha.differentiableOn.congr
    intro z hz
    rw [stripExtend_apply _ hz]
    rfl
  have hUp : StripPeriodic U := fun z => hpe z
  let a := stripMean hs U
  let K := BoundedContinuousFunction.const (fourierStrip s) a
  have hK : K = a • (1 : StripFunction s) := by ext z; change a = a * 1; simp
  have heK : stripCohomology s α K = 0 := by rw [hK, map_smul, stripCohomology_one, smul_zero]
  refine ⟨U - K, stripHolomorphic_sub hUh (stripHolomorphic_const a), ?_, ?_, ?_, ?_⟩
  · intro z
    simp only [BoundedContinuousFunction.sub_apply, K, hUp z]
    rfl
  · rw [map_sub, hK, map_smul, stripMean_one, smul_eq_mul, mul_one, sub_self]
  · rw [map_sub, heK, sub_zero]
    ext z
    change u z - u ((z : ℂ) + (α : ℂ)) = f (stripInclusion E z)
    have hh := he z z.property.le
    rw [stripExtend_apply _ (lt_of_lt_of_le z.property E)] at hh
    change u ((z : ℂ) + (α : ℂ)) - u z = -f (stripInclusion E z) at hh
    linear_combination -hh
  · change ‖U-K‖ ≤ 2*C
    have hKn : ‖K‖ ≤ ‖U‖ :=
      (BoundedContinuousFunction.norm_const_le a).trans (norm_stripMean_le hs U)
    exact (norm_sub_le _ _).trans ((add_le_add hU (hKn.trans hU)).trans_eq (by ring))

#print axioms stripMean_shift
#print axioms stripMean_cohomology
#print axioms stripRestrict_mean
#print axioms strip_cohomology_solve

end
end BasinCrisis
