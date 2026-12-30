module
public import Bridge.RootFrames

public section
namespace HS.Classified.Layers
open CFSG.Blueprint.Chevalley
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

@[expose] def leftE8 : Fin 28 → ℕ := ![7,21,35,49,63,75,77,85,91,100,105,113,117,124,126,129,138,139,141,149,150,151,159,161,162,169,170,171]
@[expose] def rightE8 : Fin 28 → ℕ := ![236,234,232,230,228,225,224,221,220,217,216,213,212,208,207,206,202,201,200,195,194,193,187,186,185,179,178,177]

theorem checkedE8 : check (τ:=.E8) ⟨7,by decide⟩ 238 leftE8 rightE8 := by
  decide +kernel

@[expose] def frameE8 : Frame .E8 28 :=
  frame _ _ _ _ checkedE8

#print axioms checkedE8
#print axioms frameE8
end HS.Classified.Layers
