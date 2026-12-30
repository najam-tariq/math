import NT.MetricGeometry.SparseBranches.SheetDifferentiability
import NT.MetricGeometry.SparseBranches.AveragedFiberGradient
import Mathlib.Analysis.Calculus.Deriv.Slope

open Set Filter MeasureTheory
open scoped Topology NNReal
namespace SparseBranching
noncomputable section

/-- The positions at which some sheet label is erased. There are
only countably many such real coordinates. -/
def gluingCoordinates : Set ℝ := ⋃ j : ℕ, Subtype.val '' bitWormholes j

theorem gluingCoordinates_countable : gluingCoordinates.Countable :=
  Set.countable_iUnion fun j => ((wormholeSet_finite (birthLevel j) (birthBit j)).image Subtype.val).countable

theorem gluingCoordinates_null : (volume : Measure ℝ) gluingCoordinates=0 :=
  gluingCoordinates_countable.measure_zero _

def bitTrueRegion (n : ℕ) (j : BranchBit n) : Set (Point n) :=
  (⋃ s : {s : Sheet n // s j=true}, range (fun x : RealPosition => pointAt x s.val)) \
    baseCoordinate ⁻¹' wormholeSet n j

lemma bitTrueRegion_measurable (n : ℕ) (j : BranchBit n) :
    MeasurableSet (bitTrueRegion n j) := by
  have h : MeasurableSet (⋃ s : {s : Sheet n // s j=true},
      range (fun x : RealPosition => pointAt x s.val)) :=
    MeasurableSet.iUnion fun s => (isCompact_range (pointAt_isometry s.val).continuous).isClosed.measurableSet
  exact h.diff ((wormholeSet_finite n j).measurableSet.preimage
    (baseCoordinate_lipschitz n).continuous.measurable)

lemma bitTrueRegion_iff (n : ℕ) (j : BranchBit n) (x : RealPosition) (b : Sheet n)
    (hx : x∉wormholeSet n j) :
    pointAt x b∈bitTrueRegion n j ↔ b j=true := by
  constructor
  · rintro ⟨h₁,_⟩
    obtain ⟨s,y,hy⟩ := mem_iUnion.mp h₁
    have he : y=x := congrArg baseCoordinate hy
    subst y
    have h := congrArg (fun p : Point n => (pointRaw p).2 j) hy
    change realNormalize x s.val j=realNormalize x b j at h
    have he' : s.val j=b j := by simpa [realNormalize,hx] using h
    exact he'.symm.trans s.property
  · intro h
    exact ⟨mem_iUnion.mpr ⟨⟨b,h⟩,x,rfl⟩,hx⟩

/-- A Borel sheet label reader. At erased coordinates its output is
irrelevant for the statements using this reader. -/
def recoveredTape (p : TowerLimit) : BitStream := by
  classical
  exact fun j => if project (birthLevel j) p∈bitTrueRegion (birthLevel j) (birthBit j)
    then true else false

lemma recoveredTape_measurable : Measurable recoveredTape := by
  apply measurable_pi_lambda
  intro j
  unfold recoveredTape
  exact measurable_const.ite ((bitTrueRegion_measurable _ _).preimage (project_measurable _))
    measurable_const

lemma recoveredTape_horizontal (b : BitStream) (x : RealPosition) (hx : x.val∉gluingCoordinates) :
    recoveredTape (horizontalSheet b x)=b := by
  funext j
  have h : x∉bitWormholes j := fun he => hx (mem_iUnion.mpr ⟨j,x,he,rfl⟩)
  have he : project (birthLevel j) (horizontalSheet b x)∈bitTrueRegion (birthLevel j) (birthBit j)
      ↔ b j=true := by
    change pointAt x (finiteBits (birthLevel j) b)∈bitTrueRegion (birthLevel j) (birthBit j)
      ↔ b j=true
    exact bitTrueRegion_iff _ _ _ _ h
  unfold recoveredTape
  rw [he]
  cases b j <;> simp

def quotientStep (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹

lemma quotientStep_tendsto : Tendsto quotientStep atTop (𝓝[≠] (0:ℝ)) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right (show (0:ℝ)≤1 by norm_num))
      tendsto_natCast_atTop_atTop
  apply tendsto_nhdsWithin_iff.mpr
  have ht := hn.inv_tendsto_atTop
  change Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) at ht
  refine ⟨ht,
    Eventually.of_forall fun n => ?_⟩
  exact (inv_pos.mpr (by positivity)).ne'

def sheetQuotient (f : TowerLimit→ℝ) (n : ℕ) (z : ℝ×BitStream) : ℝ :=
  (quotientStep n)⁻¹*(f (horizontalCurve z.2 (z.1+quotientStep n))-f (horizontalCurve z.2 z.1))

lemma sheetQuotient_measurable {f : TowerLimit→ℝ} (hf : Continuous f) (n : ℕ) :
    Measurable (sheetQuotient f n) := by
  have h : Continuous (fun z : ℝ×BitStream => (z.1+quotientStep n,z.2)) :=
    (continuous_fst.add continuous_const).prodMk continuous_snd
  exact (continuous_const.mul ((hf.comp (horizontalCurve_joint_continuous.comp h)).sub
    (hf.comp horizontalCurve_joint_continuous))).measurable

def rawSheetSlope (f : TowerLimit→ℝ) (z : ℝ×BitStream) : ℝ :=
  limsup (fun n => sheetQuotient f n z) atTop

lemma rawSheetSlope_measurable {f : TowerLimit→ℝ} (hf : Continuous f) :
    Measurable (rawSheetSlope f) := Measurable.limsup (sheetQuotient_measurable hf)

lemma rawSheetSlope_of_hasDerivAt {f : TowerLimit→ℝ} {x a : ℝ} {b : BitStream}
    (h : HasDerivAt (f ∘ horizontalCurve b) a x) :
    rawSheetSlope f (x,b)=a := by
  have ht := (hasDerivAt_iff_tendsto_slope_zero.mp h).comp quotientStep_tendsto
  change Tendsto (fun n => sheetQuotient f n (x,b)) atTop (𝓝 a) at ht
  exact ht.limsup_eq

/-- A bounded, globally measurable version of the horizontal
derivative field, recovered through the original sheet quotient. -/
def baseSlopeField (f : TowerLimit→ℝ) (K : ℝ≥0) (p : TowerLimit) : ℝ :=
  max (-(K:ℝ)) (min (K:ℝ) (rawSheetSlope f (limitBase p,recoveredTape p)))

theorem baseSlopeField_measurable {f : TowerLimit→ℝ} (hf : Continuous f) (K : ℝ≥0) :
    Measurable (baseSlopeField f K) :=
  measurable_const.max (measurable_const.min
    ((rawSheetSlope_measurable hf).comp
      (limitBase_lipschitz.continuous.measurable.prodMk recoveredTape_measurable)))

theorem baseSlopeField_abs_le (f : TowerLimit→ℝ) (K : ℝ≥0) (p : TowerLimit) :
    |baseSlopeField f K p|≤(K:ℝ) := by
  apply abs_le.mpr
  constructor
  · exact le_max_left _ _
  · apply max_le
    · have hK : (0:ℝ)≤K := K.property
      linarith only [hK]
    · exact min_le_left _ _

theorem baseSlopeField_horizontal_of_deriv {f : TowerLimit→ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    {b : BitStream} {x : RealPosition} (hx : x.val∉gluingCoordinates) {a : ℝ}
    (ha : HasDerivAt (f ∘ horizontalCurve b) a x.val) :
    baseSlopeField f K (horizontalSheet b x)=a := by
  have habs := ha.le_of_lipschitz (hf.comp (horizontalCurve_lipschitz b))
  rw [Real.norm_eq_abs,mul_one] at habs
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp habs
  rw [baseSlopeField,horizontalSheet_base,recoveredTape_horizontal b x hx,
    rawSheetSlope_of_hasDerivAt ha,min_eq_right ha₂,max_eq_right ha₁]

#print axioms recoveredTape_measurable
#print axioms baseSlopeField_horizontal_of_deriv

end
end SparseBranching
