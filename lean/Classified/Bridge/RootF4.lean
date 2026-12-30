module
public import Bridge.RootFrames

public section
namespace HS.Classified.Layers
open CFSG.Blueprint.Chevalley
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

@[expose] def leftF4 : Fin 7 → ℕ := ![0,5,13,16,21,24,31]
@[expose] def rightF4 : Fin 7 → ℕ := ![39,35,30,44,22,40,36]

theorem checkedF4 : check (τ:=.F4) ⟨0,by decide⟩ 43 leftF4 rightF4 := by
  decide +kernel

@[expose] def frameF4 : Frame .F4 7 :=
  frame _ _ _ _ checkedF4

#print axioms checkedF4
#print axioms frameF4
end HS.Classified.Layers
