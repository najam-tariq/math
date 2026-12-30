import NT.MetricGeometry.SparseBranches.LimitHausdorff
import Mathlib.Probability.ProductMeasure

open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators
namespace SparseBranching
noncomputable section

instance pointMeasurable (n : ℕ) : MeasurableSpace (Point n) := borel (Point n)
instance pointBorel (n : ℕ) : BorelSpace (Point n) := ⟨rfl⟩
instance towerLimitMeasurable : MeasurableSpace TowerLimit := borel TowerLimit
instance towerLimitBorel : BorelSpace TowerLimit := ⟨rfl⟩

def intervalLaw : Measure RealPosition := (volume : Measure ℝ).comap Subtype.val

lemma intervalVal_embedding : MeasurableEmbedding (Subtype.val : RealPosition → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Icc

theorem intervalLaw_map_val :
    intervalLaw.map Subtype.val = (volume : Measure ℝ).restrict (Icc 0 1) := by
  rw [intervalLaw,intervalVal_embedding.map_comap,Subtype.range_coe]

theorem intervalLaw_apply (S : Set RealPosition) :
    intervalLaw S = volume ((Subtype.val : RealPosition → ℝ) '' S) :=
  intervalVal_embedding.comap_apply _ _

instance intervalLaw_probability : IsProbabilityMeasure intervalLaw where
  measure_univ := by rw [intervalLaw_apply,image_univ,Subtype.range_coe,Real.volume_Icc]; norm_num

def fairBit : Measure Bool := (1/2:ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

instance fairBit_probability : IsProbabilityMeasure fairBit where
  measure_univ := by
    rw [fairBit,Measure.smul_apply,Measure.add_apply]
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, smul_eq_mul]
    rw [show (1+1:ℝ≥0∞)=2 by norm_num, one_div]
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

theorem fairBit_singleton (b : Bool) : fairBit {b}=(1/2:ℝ≥0∞) := by
  cases b <;> simp [fairBit,Measure.smul_apply,Measure.add_apply,smul_eq_mul,
    Measure.dirac_apply' _ (MeasurableSet.singleton _)]

abbrev BitStream := ℕ → Bool

def streamLaw : Measure BitStream := Measure.infinitePi (fun _ : ℕ => fairBit)

instance streamLaw_probability : IsProbabilityMeasure streamLaw := by
  unfold streamLaw
  infer_instance

def finiteBits (n : ℕ) (b : BitStream) : Sheet n := fun j => b j.val

lemma finiteBits_continuous (n : ℕ) : Continuous (finiteBits n) :=
  continuous_pi fun j => continuous_apply j.val

lemma finiteBits_measurable (n : ℕ) : Measurable (finiteBits n) :=
  measurable_pi_lambda _ fun j => measurable_pi_apply j.val

lemma restrictSheet_finiteBits (n : ℕ) (b : BitStream) :
    restrictSheet n (finiteBits (n+1) b)=finiteBits n b := rfl

def sheetLaw (n : ℕ) : Measure (Sheet n) := Measure.pi fun _ => fairBit

def rangeBitEquiv (n : ℕ) : (↑(Finset.range n.sqrt) : Type) ≃ BranchBit n where
  toFun j := ⟨j.val,Finset.mem_range.mp j.property⟩
  invFun j := ⟨j.val,Finset.mem_range.mpr j.isLt⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Fin.ext rfl

theorem streamLaw_map_bits (n : ℕ) : streamLaw.map (finiteBits n)=sheetLaw n := by
  let I := Finset.range n.sqrt
  let e := rangeBitEquiv n
  let g := MeasurableEquiv.piCongrLeft (fun _ : BranchBit n => Bool) e
  have hf : finiteBits n = g ∘ (I.restrict : BitStream → (↑I → Bool)) := by
    funext b j
    rfl
  rw [hf, ← Measure.map_map g.measurable (Finset.measurable_restrict I),
    streamLaw,Measure.infinitePi_map_restrict]
  exact Measure.pi_map_piCongrLeft e (fun _ => fairBit)

theorem sheetLaw_singleton (n : ℕ) (s : Sheet n) :
    sheetLaw n {s} = (1/2:ℝ≥0∞)^n.sqrt := by
  rw [sheetLaw,Measure.pi_singleton]
  simp [fairBit_singleton]

def assemblePoint (n : ℕ) (p : RawPoint n) : Point n := pointAt p.1 p.2

lemma assemblePoint_continuous (n : ℕ) : Continuous (assemblePoint n) :=
  continuous_prod_of_discrete_right.mpr fun s => (pointAt_isometry s).continuous

lemma assemblePoint_measurable (n : ℕ) : Measurable (assemblePoint n) :=
  measurable_from_prod_countable_left fun s => (pointAt_isometry s).continuous.measurable

/-- Construct the compatible thread represented by a base point and all the sheet bits. -/
def streamThread (p : RealPosition × BitStream) : ThreadData :=
  ⟨fun n => pointAt p.1 (finiteBits n p.2), fun n => by
    rw [arclengthFold_pointAt,restrictSheet_finiteBits]⟩

def streamPoint (p : RealPosition × BitStream) : TowerLimit := ofThread (streamThread p)

lemma streamThread_continuous : Continuous streamThread := by
  apply Continuous.subtype_mk
  exact continuous_pi fun n => (assemblePoint_continuous n).comp
    (continuous_fst.prodMk ((finiteBits_continuous n).comp continuous_snd))

lemma streamPoint_continuous : Continuous streamPoint :=
  continuous_ofThread.comp streamThread_continuous

lemma project_streamPoint (n : ℕ) (p : RealPosition × BitStream) :
    project n (streamPoint p)=pointAt p.1 (finiteBits n p.2) := rfl

lemma project_measurable (n : ℕ) : Measurable (project n) := by
  have h : LipschitzWith 1 (project n) :=
    LipschitzWith.of_dist_le_mul fun p q => by simpa using project_dist_le n p q
  exact h.continuous.measurable

def levelLaw (n : ℕ) : Measure (Point n) :=
  (intervalLaw.prod (sheetLaw n)).map (assemblePoint n)

/-- The limit measure is the law of uniform arclength and independent fair sheet bits. -/
def limitLaw : Measure TowerLimit :=
  (intervalLaw.prod streamLaw).map streamPoint

instance limitLaw_probability : IsProbabilityMeasure limitLaw :=
  Measure.isProbabilityMeasure_map streamPoint_continuous.measurable.aemeasurable

theorem limitLaw_map_project (n : ℕ) : limitLaw.map (project n)=levelLaw n := by
  rw [limitLaw,Measure.map_map (project_measurable n) streamPoint_continuous.measurable]
  have he : project n ∘ streamPoint = assemblePoint n ∘ Prod.map id (finiteBits n) := rfl
  rw [he,← Measure.map_map (assemblePoint_measurable n) (measurable_id.prodMap (finiteBits_measurable n)),
    ← Measure.map_prod_map _ _ measurable_id (finiteBits_measurable n),Measure.map_id,
    streamLaw_map_bits]
  rfl

theorem levelLaw_map_fold (n : ℕ) : (levelLaw (n+1)).map (arclengthFold n)=levelLaw n := by
  rw [← limitLaw_map_project (n+1),Measure.map_map (arclengthFold_lipschitz n).continuous.measurable
    (project_measurable (n+1))]
  have he : arclengthFold n ∘ project (n+1)=project n := funext (project_fold n)
  rw [he,limitLaw_map_project]

theorem levelLaw_probability (n : ℕ) : IsProbabilityMeasure (levelLaw n) := by
  rw [← limitLaw_map_project]
  exact Measure.isProbabilityMeasure_map (project_measurable n).aemeasurable

theorem levelLaw_map_baseCoordinate (n : ℕ) :
    (levelLaw n).map baseCoordinate=intervalLaw := by
  letI : IsProbabilityMeasure (sheetLaw n) := by unfold sheetLaw; infer_instance
  rw [levelLaw,Measure.map_map (baseCoordinate_lipschitz n).continuous.measurable
    (assemblePoint_measurable n)]
  change Measure.map Prod.fst (intervalLaw.prod (sheetLaw n))=_
  simp

def limitBase (p : TowerLimit) : ℝ := (baseCoordinate (project 0 p)).val

theorem limitBase_lipschitz : LipschitzWith 1 limitBase := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have h := (baseCoordinate_dist_le (project 0 p) (project 0 q)).trans (project_dist_le 0 p q)
  simpa using h

theorem limitLaw_map_base : limitLaw.map limitBase = (volume : Measure ℝ).restrict (Icc 0 1) := by
  rw [← intervalLaw_map_val,← levelLaw_map_baseCoordinate 0,← limitLaw_map_project 0,
    Measure.map_map (baseCoordinate_lipschitz 0).continuous.measurable (project_measurable 0),
    Measure.map_map intervalVal_embedding.measurable
      ((baseCoordinate_lipschitz 0).continuous.measurable.comp (project_measurable 0))]
  rfl

theorem dimH_eq_one_of_positive_limitLaw {E : Set TowerLimit} (hE : 0<limitLaw E) :
    dimH E = 1 := by
  refine le_antisymm ((dimH_mono (subset_univ E)).trans_eq towerLimit_dimH) ?_
  have hle : limitLaw E≤(volume : Measure ℝ) (limitBase '' E) := by
    have h := Measure.le_map_apply_image (μ:=limitLaw) limitBase_lipschitz.continuous.measurable.aemeasurable E
    rw [limitLaw_map_base] at h
    exact h.trans (Measure.restrict_le_self _)
  have hvol := hE.trans_le hle
  have hh : 1≤dimH (limitBase '' E) := by
    apply le_dimH_of_hausdorffMeasure_ne_zero (d:=1)
    simpa only [NNReal.coe_one,hausdorffMeasure_real] using hvol.ne'
  exact hh.trans (limitBase_lipschitz.dimH_image_le E)

#print axioms streamLaw_map_bits
#print axioms levelLaw_map_fold
#print axioms limitLaw_map_project
#print axioms dimH_eq_one_of_positive_limitLaw

end
end SparseBranching
