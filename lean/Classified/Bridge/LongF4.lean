module
public import Bridge.RootMagnitude
import all Bridge.RootFrames

public section
namespace HS.Classified.Layers
open CFSG.Blueprint.Chevalley
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

@[expose] def leftLongF4 : Fin 4 → ℕ := ![0,5,13,21]
@[expose] def rightLongF4 : Fin 4 → ℕ := ![39,35,30,22]

theorem checkedLongF4 : check (τ:=.F4) ⟨0,by decide⟩ 43 leftLongF4 rightLongF4 := by
  decide +kernel

@[expose] def frameLongF4 : Frame .F4 4 :=
  frame _ _ _ _ checkedLongF4

#print axioms checkedLongF4
#print axioms frameLongF4
theorem longF4 :
    ∀ i, CFSG.LieType.Chevalley.RootOps.isRootB .F4 (frameLongF4.v i - frameLongF4.u i) = false := by
  decide +kernel

#print axioms longF4
end HS.Classified.Layers
