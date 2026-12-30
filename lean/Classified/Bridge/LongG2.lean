module
public import Bridge.RootMagnitude
import all Bridge.RootFrames

public section
namespace HS.Classified.Layers
open CFSG.Blueprint.Chevalley
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

@[expose] def leftLongG2 : Fin 1 → ℕ := ![0]
@[expose] def rightLongG2 : Fin 1 → ℕ := ![3]

theorem checkedLongG2 : check (τ:=.G2) ⟨0,by decide⟩ 7 leftLongG2 rightLongG2 := by
  decide +kernel

@[expose] def frameLongG2 : Frame .G2 1 :=
  frame _ _ _ _ checkedLongG2

#print axioms checkedLongG2
#print axioms frameLongG2
theorem longG2 :
    ∀ i, CFSG.LieType.Chevalley.RootOps.isRootB .G2 (frameLongG2.v i - frameLongG2.u i) = false := by
  decide +kernel

#print axioms longG2
end HS.Classified.Layers
