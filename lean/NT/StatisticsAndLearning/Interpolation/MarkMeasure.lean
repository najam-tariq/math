import NT.StatisticsAndLearning.Interpolation.Geometry
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace EMC
open MeasureTheory Set

noncomputable section

def markLaw : Measure Mark := (volume : Measure ℝ).comap Subtype.val

theorem markLaw_map : markLaw.map (Subtype.val : Mark→ℝ) = volume.restrict (Ioo 0 1) :=
  map_comap_subtype_coe measurableSet_Ioo _

instance markLaw_probability : IsProbabilityMeasure markLaw := by
  refine ⟨?_⟩
  have hm := MeasurableEmbedding.subtype_coe (s:=Ioo (0:ℝ) 1) measurableSet_Ioo
  have h := congrArg (fun mu : Measure ℝ=>mu Set.univ) markLaw_map
  change (markLaw.map (Subtype.val : Mark→ℝ)) Set.univ = (volume.restrict (Ioo 0 1)) Set.univ at h
  rw [hm.map_apply,preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioo] at h
  norm_num at h ⊢
  exact h

def markSamples (m : ℕ) : Measure (Fin m→Mark) := Measure.pi (fun _=>markLaw)

instance markSamples_probability (m : ℕ) : IsProbabilityMeasure (markSamples m) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin m=>markLaw)))

theorem measurable_bump (p : Bool) (b : ℕ) : Measurable (fun t : Mark=>bump p b (t:ℝ)) := by
  have hm : Measurable (fun t : ℝ=>bump p b t) := by
    unfold bump
    split
    · unfold trap relu
      fun_prop
    · unfold tent relu
      fun_prop
  exact hm.comp measurable_subtype_coe

def markHeights (p : Bool) (k : ℕ) {m : ℕ} (t : Fin m→Mark) (i : Fin m) : ℝ :=
  bump p (width k) (t i:ℝ)

theorem markHeights_pos (p : Bool) (k : ℕ) [NeZero k] {m : ℕ} (t : Fin m→Mark) (i : Fin m) :
    0<markHeights p k t i := bump_pos p (width_pos k) (t i)

end
end EMC
