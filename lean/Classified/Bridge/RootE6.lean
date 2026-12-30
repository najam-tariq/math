module
public import Bridge.RootFrames

public section
namespace HS.Classified.Layers
open CFSG.Blueprint.Chevalley
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

@[expose] def leftE6 : Fin 10 → ℕ := ![1,9,20,21,28,32,33,39,43,44]
@[expose] def rightE6 : Fin 10 → ℕ := ![68,66,62,61,58,56,55,52,49,48]

theorem checkedE6 : check (τ:=.E6) ⟨1,by decide⟩ 70 leftE6 rightE6 := by
  decide +kernel

@[expose] def frameE6 : Frame .E6 10 :=
  frame _ _ _ _ checkedE6

#print axioms checkedE6
#print axioms frameE6
end HS.Classified.Layers
