import NT.MathematicalPhysics.ExternalPotentials.GraphPolynomials
import NT.MathematicalPhysics.ExternalPotentials.GraphCompactData
import NT.MathematicalPhysics.ExternalPotentials.GraphPermutations

namespace KontsevichExternal

open NatPolynomialCheck

def compactWeighted {s : ℕ} (hs : 0<s) (data : Poly) : List (WeightedGraph s) :=
  data.map fun r => (r.2,r.1.map (decodeEdge hs))

def threeGraphs : List (WeightedGraph 3) := compactWeighted (by decide : 0<3) compactGraphsThree
def fiveGraphs : List (WeightedGraph 5) := compactWeighted (by decide : 0<5) compactGraphsFive

class GraphRationalCertificate : Prop where
  three_rational_graphs (x : Fin 3 → ℂ) (hx : ∀ i, x i ≠ 0)
    (hs : ∀ i j, x i+x j ≠ 0) :
    (threeGraphs.map (weightedGraphValue x)).sum =
      1200*(x 0^3*x 1*x 2+x 0*x 1^3*x 2+x 0*x 1*x 2^3)
  five_rational_graphs (x : Fin 5 → ℂ) (hx : ∀ i, x i ≠ 0)
    (hs : ∀ i j, x i+x j ≠ 0) :
    (fiveGraphs.map (weightedGraphValue x)).sum=21600*(x 0*x 1*x 2*x 3*x 4)

end KontsevichExternal
