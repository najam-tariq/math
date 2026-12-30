import NT.MathematicalPhysics.ExternalPotentials.GraphIdentityCore

namespace KontsevichExternal
open NatPolynomialCheck
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem three_poly_checked :
    fastSum (threeGraphs.map (fastClearedGraphPoly threeD)) =
      fastMul (fastProd (threeD.map denPoly)) rhsThree := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem five_poly_checked :
    fastSum (fiveGraphs.map (fastClearedGraphPoly fiveD)) =
      fastMul (fastProd (fiveD.map denPoly)) rhsFive := by decide +kernel

#print axioms three_poly_checked
#print axioms five_poly_checked
end KontsevichExternal
