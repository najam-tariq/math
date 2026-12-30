import NT.DynamicalSystems.InformationDimension.StableCode
import NT.DynamicalSystems.InformationDimension.FirstHit
import NT.DynamicalSystems.InformationDimension.CylinderGrid

open Set MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal

namespace FOY
noncomputable section

theorem prefixWord_take {n m : ℕ} (h : n ≤ m) (x : Address) :
    (prefixWord m x).take n = prefixWord n x := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [prefixWord_append]
  exact List.take_left' (prefixWord_length n x)

theorem Strips.cost_prefixWord (B : Strips) (n : ℕ) (x : Address) :
    B.cost (prefixWord n x) = B.param.partialCost n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixWord_append,B.cost_append,ih]
    change B.param.partialCost n x + B.cost [x (n+0)] =
      B.param.partialCost n x + B.param.cost (x n)
    simp only [add_zero,Strips.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    cases x n <;> rfl

theorem Strips.stops_prefixWord (B : Strips) (t : ℝ) (x : Address) :
    B.Stops t (prefixWord (B.param.stopTime t x) x) := by
  refine ⟨by rw [B.cost_prefixWord]; exact B.param.hit_at t x,?_⟩
  intro u v hv he
  have hlen := congrArg List.length he
  simp only [prefixWord_length,List.length_append] at hlen
  have hv' := List.length_pos_iff.mpr hv
  have hu : u.length < B.param.stopTime t x := by omega
  have htake := prefixWord_take hu.le x
  rw [he,List.take_left] at htake
  rw [htake,B.cost_prefixWord]
  exact (B.param.before_hit_iff t x u.length).mp hu

/-- The phase-coordinate law is Lebesgue measure on one half-open period. -/
def phaseLaw : Measure ℝ := volume.restrict (Ico (0:ℝ) 1)

instance : IsProbabilityMeasure phaseLaw where
  measure_univ := by simp [phaseLaw,Real.volume_Ico]

theorem phaseLaw_supported : phaseLaw (Ico (0:ℝ) 1) = 1 := by
  simp [phaseLaw,Real.volume_Ico]

theorem ae_phaseLaw : ∀ᵐ θ ∂phaseLaw, θ ∈ Ico (0:ℝ) 1 :=
  ae_restrict_mem measurableSet_Ico

theorem annularPoint_measurable : Measurable (fun z : ℝ × ℝ => annularPoint z.1 z.2) := by
  unfold annularPoint ray
  fun_prop

theorem gridIndex_measurable (ε : ℝ) : Measurable (gridIndex ε) := by
  apply Measurable.prodMk
  · exact Int.measurable_floor.comp (by fun_prop)
  · exact Int.measurable_floor.comp (by fun_prop)

namespace Strips

variable (B : Strips)

/-- Polar pushforward of the coded stable law times the uniform phase law. -/
def annularLaw : Measure ℂ := (B.stableLaw.prod phaseLaw).map
  (fun z : ℝ × ℝ => annularPoint z.1 z.2)

instance : IsProbabilityMeasure B.annularLaw :=
  isProbabilityMeasure_map annularPoint_measurable.aemeasurable

def codedPoint (z : Address × ℝ) : ℂ := annularPoint (B.stableCode z.1) z.2

theorem codedPoint_measurable : Measurable B.codedPoint :=
  annularPoint_measurable.comp ((B.stableCode_measurable.comp measurable_fst).prodMk measurable_snd)

theorem annularLaw_from_addressLaw :
    B.annularLaw = (B.param.addressLaw.prod phaseLaw).map B.codedPoint := by
  rw [annularLaw,stableLaw,
    ← Measure.map_id (μ := phaseLaw),
    Measure.map_prod_map _ _ B.stableCode_measurable measurable_id,
    Measure.map_map annularPoint_measurable (B.stableCode_measurable.prodMap measurable_id),
    Measure.map_id]
  rfl

def label (ε : ℝ) (z : Address × ℝ) : ℤ × ℤ := gridIndex ε (B.codedPoint z)

theorem label_measurable (ε : ℝ) : Measurable (B.label ε) :=
  (gridIndex_measurable ε).comp B.codedPoint_measurable

theorem codedPoint_mem_cylinder (n : ℕ) (x : Address) {y : ℝ}
    (hy : y ∈ Ico (0:ℝ) 1) :
    B.codedPoint (x,y) ∈ annularStrip (radialCylinder B (prefixWord n x)) := by
  refine ⟨B.stableCode x,?_,y,hy,rfl⟩
  exact ⟨B.stableCode (tailAddress n x),B.stableCode_mem _,(B.stableCode_decomp n x).symm⟩

theorem label_eq_imp_same_stopped_prefix {C ε : ℝ}
    (hC : 0<C) (hε : 0<ε) (hGap : Real.sqrt 2≤B.gap*C)
    {u v : Address × ℝ} (hu : u.2 ∈ Ico (0:ℝ) 1) (hv : v.2 ∈ Ico (0:ℝ) 1)
    (hl : B.label ε u = B.label ε v) :
    prefixWord (B.param.stopTime (stoppedScale C ε) u.1) u.1 =
      prefixWord (B.param.stopTime (stoppedScale C ε) v.1) v.1 := by
  by_contra hne
  have hd := cylinders_have_separate_cells B hC hε hGap
    (B.stops_prefixWord (stoppedScale C ε) u.1)
    (B.stops_prefixWord (stoppedScale C ε) v.1) hne
  exact Set.disjoint_left.mp hd
    ⟨_, B.codedPoint_mem_cylinder _ _ hu,rfl⟩
    ⟨_, B.codedPoint_mem_cylinder _ _ hv,hl.symm⟩

/-- Every actual cell under any address law times the uniform phase has a
uniform bound proportional to its width, including after cylinder restriction. -/
theorem label_mass_le (μ : Measure Address) {ε : ℝ} (hε : 0<ε) (j : ℤ × ℤ) :
    (μ.prod phaseLaw) (B.label ε ⁻¹' {j}) ≤ ENNReal.ofReal (3*Real.sqrt 2*ε) * μ univ := by
  rw [Measure.prod_apply (B.label_measurable ε (MeasurableSet.singleton j))]
  apply (lintegral_mono (g := fun _ => ENNReal.ofReal (3*Real.sqrt 2*ε)) ?_).trans_eq
    (lintegral_const _)
  intro x
  change phaseLaw ((fun v => B.label ε (x,v)) ⁻¹' {j}) ≤ _
  have hm : Measurable (fun v => B.label ε (x,v)) := (B.label_measurable ε).comp
    (measurable_const.prodMk measurable_id)
  rw [phaseLaw,Measure.restrict_apply (hm (MeasurableSet.singleton j))]
  apply (measure_mono ?_).trans (angular_footprint_bound hε j)
  rintro v ⟨hv,hp⟩
  exact ⟨hp, B.stableCode x, B.stableCode_mem x, hv⟩

#print axioms Strips.annularLaw_from_addressLaw
#print axioms Strips.label_eq_imp_same_stopped_prefix
#print axioms Strips.label_mass_le

end Strips
end
end FOY
