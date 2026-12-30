import NT.RepresentationTheory.SymplecticSaturation.Arithmetic

namespace KTSymplectic
set_option maxRecDepth 100000 in
set_option maxHeartbeats 18000000 in
theorem box_one : evalBox mu nu ⟨4,6,4,1⟩=0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 18000000 in
theorem box_two : evalBox (mu.times 2) (nu.times 2) ⟨8,12,8,2⟩=1 := by decide +kernel

#print axioms box_one
#print axioms box_two
end KTSymplectic
