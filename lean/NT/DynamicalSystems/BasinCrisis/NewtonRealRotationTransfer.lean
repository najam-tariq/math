import NT.DynamicalSystems.BasinCrisis.NewtonScaleSolveRotation
import NT.DynamicalSystems.BasinCrisis.NewtonRealCorrection

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 500000 in
theorem newtonRealDirection_sub {s : ℝ} (p q : NewtonDirections (NewtonAnalytic s)) :
    newtonRealDirection (p-q) = newtonRealDirection p-newtonRealDirection q := by
  have h : newtonReflectDirection (p-q) = newtonReflectDirection p-newtonReflectDirection q := by
    rcases p with ⟨a,b,c,m,v⟩
    rcases q with ⟨d,e,f,n,w⟩
    simp only [newtonReflectDirection,Prod.mk_sub_mk,newtonReflect_sub,map_sub]
  simp only [newtonRealDirection,h,smul_add,smul_sub]
  abel

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 500000 in
theorem newtonRealAverage_sub {s : ℝ} (f g : NewtonAnalytic s) :
    newtonRealAverage (f-g) = newtonRealAverage f-newtonRealAverage g := by
  simp only [newtonRealAverage,newtonReflect_sub,smul_add,smul_sub]
  abel

theorem newtonRealAverage_restrict {R s : ℝ} (h : s ≤ R) (f : NewtonAnalytic R) :
    newtonRealAverage (newtonRestrict h f) = newtonRestrict h (newtonRealAverage f) := by
  simp only [newtonRealAverage,newtonReflect_restrict,map_smul,map_add]

/-- The real averaging used by the physical corrector preserves the
two-angle comparison even when the scale bound is on a smaller strip. -/
theorem newton_real_rotation_transfer {T R s D E : ℝ}
    (h : s ≤ R) (p q : NewtonDirections (NewtonAnalytic T)) (u v : NewtonAnalytic R)
    (hp : newtonDirectionSize (p-q) ≤ D)
    (hu : ‖(newtonRestrict h (u-v)).val‖ ≤ E) :
    newtonDirectionSize (newtonRealDirection p-newtonRealDirection q) ≤ D ∧
    ‖(newtonRestrict h (newtonRealAverage u-newtonRealAverage v)).val‖ ≤ E := by
  rw [← newtonRealDirection_sub,← newtonRealAverage_sub,← newtonRealAverage_restrict]
  exact ⟨(newtonRealDirection_size _).trans hp,(newtonRealAverage_norm _).trans hu⟩

#print axioms newton_real_rotation_transfer

end
end CoupledNewtonData
end BasinCrisis
