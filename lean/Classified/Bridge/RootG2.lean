module
public import Bridge.RootFrames

public section
namespace HS.Classified.Layers
open CFSG.Blueprint.Chevalley
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

@[expose] def leftG2 : Fin 2 → ℕ := ![0,4]
@[expose] def rightG2 : Fin 2 → ℕ := ![3,8]

theorem checkedG2 : check (τ:=.G2) ⟨0,by decide⟩ 7 leftG2 rightG2 := by
  decide +kernel

@[expose] def frameG2 : Frame .G2 2 :=
  frame _ _ _ _ checkedG2

#print axioms checkedG2
#print axioms frameG2
end HS.Classified.Layers
