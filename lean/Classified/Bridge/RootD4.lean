module
public import Bridge.RootFrames

public section
namespace HS.Classified.Layers
open CFSG.Blueprint.Chevalley
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

@[expose] def leftD4 : Fin 4 → ℕ := ![2,5,7,9]
@[expose] def rightD4 : Fin 4 → ℕ := ![19,15,13,12]

theorem checkedD4 : check (τ:=.D4) ⟨2,by decide⟩ 22 leftD4 rightD4 := by
  decide +kernel

@[expose] def frameD4 : Frame .D4 4 :=
  frame _ _ _ _ checkedD4

#print axioms checkedD4
#print axioms frameD4
end HS.Classified.Layers
