import NT.DynamicalSystems.AutonomousAttractor.ResponseRotationPointwise

namespace AutonomousStrange.BaseProjective

open Filter Function Set MeasureTheory
open scoped Topology
noncomputable section

open ResponseTriangular

/-- The half-open fundamental representative with the exact restricted
Lebesgue measure, rather than an arbitrary representative of a phase. -/
def haarRealRepresentative (x : UnitAddCircle) : ℝ :=
  (AddCircle.equivIoc (1:ℝ) 0 x : ℝ)

theorem haarRealRepresentative_projects (x : UnitAddCircle) :
    (haarRealRepresentative x:UnitAddCircle)=x :=
  (AddCircle.equivIoc (1:ℝ) 0).symm_apply_apply x

theorem haarRealRepresentative_measurePreserving :
    MeasurePreserving haarRealRepresentative (volume : Measure UnitAddCircle)
      ((volume : Measure ℝ).restrict (Ioc 0 1)) := by
  have h := (measurePreserving_subtype_coe
    (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) (0+1)))).comp
      (AddCircle.measurePreserving_equivIoc (1:ℝ) (a := (0:ℝ)))
  simpa only [zero_add] using h

def haarSectionRepresentative (q : SectionState) : V :=
  ((haarRealRepresentative q.1.1,haarRealRepresentative q.1.2),(haarRealRepresentative q.2.1,q.2.2))

def canonicalFlatLift (z : ProductPhaseSpace) : ℝ×V :=
  (haarRealRepresentative z.2,haarSectionRepresentative z.1)

theorem canonicalFlatLift_projects (z : ProductPhaseSpace) : passageProject (canonicalFlatLift z)=z := by
  rcases z with ⟨⟨⟨θ,φ⟩,⟨x,u⟩⟩,s⟩
  simp only [passageProject,canonicalFlatLift,haarSectionRepresentative,reduceSection,
    haarRealRepresentative_projects]

theorem canonicalFlatLift_quasiMeasurePreserving :
    Measure.QuasiMeasurePreserving canonicalFlatLift
      (volume : Measure ProductPhaseSpace) (volume : Measure (ℝ×V)) := by
  let μ : Measure ℝ := volume
  let η := μ.restrict (Ioc 0 1)
  have hEta : η ≪ μ := Measure.restrict_le_self.absolutelyContinuous
  have hR : MeasurePreserving haarRealRepresentative (volume : Measure UnitAddCircle) η :=
    haarRealRepresentative_measurePreserving
  have hSect : MeasurePreserving haarSectionRepresentative (volume : Measure SectionState)
      ((η.prod η).prod (η.prod μ)) := (hR.prod hR).prod (hR.prod (MeasurePreserving.id _))
  have hCover : MeasurePreserving canonicalFlatLift (volume : Measure ProductPhaseSpace)
      (η.prod ((η.prod η).prod (η.prod μ))) :=
    (hR.prod hSect).comp Measure.measurePreserving_swap
  exact hCover.quasiMeasurePreserving.mono_right
    (hEta.prod ((hEta.prod hEta).prod (hEta.prod Measure.AbsolutelyContinuous.rfl)))

/-- Lebesgue almost-everywhere statements on the real cover give
almost-everywhere statements at Haar fundamental representatives.
No measurability of the predicate, such as a simultaneous statement
over every continuous test, is required. -/
theorem ae_product_of_ae_flatLift {good : (ℝ×V)→Prop}
    (h : ∀ᵐ x ∂(volume : Measure (ℝ×V)), good x) :
    ∀ᵐ z ∂(volume : Measure ProductPhaseSpace), good (canonicalFlatLift z) :=
  canonicalFlatLift_quasiMeasurePreserving.ae h

#print axioms canonicalFlatLift_projects
#print axioms canonicalFlatLift_quasiMeasurePreserving

end
end AutonomousStrange.BaseProjective
