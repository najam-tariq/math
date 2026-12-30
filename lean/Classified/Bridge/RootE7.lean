module
public import Bridge.RootFrames

public section
namespace HS.Classified.Layers
open CFSG.Blueprint.Chevalley
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

@[expose] def leftE7 : Fin 16 → ℕ := ![0,8,21,33,34,46,47,58,59,60,70,71,72,80,81,82]
@[expose] def rightE7 : Fin 16 → ℕ := ![122,120,118,115,114,111,110,106,105,104,99,98,97,91,90,89]

theorem checkedE7 : check (τ:=.E7) ⟨0,by decide⟩ 124 leftE7 rightE7 := by
  decide +kernel

@[expose] def frameE7 : Frame .E7 16 :=
  frame _ _ _ _ checkedE7

#print axioms checkedE7
#print axioms frameE7
end HS.Classified.Layers
