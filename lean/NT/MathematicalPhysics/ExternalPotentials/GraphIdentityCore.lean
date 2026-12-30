import NT.MathematicalPhysics.ExternalPotentials.FastPolynomialSum
import NT.MathematicalPhysics.ExternalPotentials.GraphRationalInterface
import Mathlib.Data.List.Perm.Subperm

namespace KontsevichExternal

open NatPolynomialCheck

noncomputable section

/-- Add harmless loop denominators with value one; the other denominator
multiplicities are the maxima across the corresponding symmetric graphs. -/
def denominatorEdges (s m : ℕ) : List (CovarianceEdge s) :=
  (List.finRange s).flatMap fun i => (List.finRange s).flatMap fun j =>
    if i=j then List.replicate 5 (i,j)
    else if i<j then List.replicate m (i,j) else []

def hasDenominator {s : ℕ} (d : List (CovarianceEdge s)) (g : WeightedGraph s) : Bool :=
  g.2.all (fun e => decide (@List.count _ instBEqOfDecidableEq e g.2 ≤
    @List.count _ instBEqOfDecidableEq e d))

theorem hasDenominator_sound {s : ℕ} (d : List (CovarianceEdge s))
    (g : WeightedGraph s) (h : hasDenominator d g=true) : List.Subperm g.2 d := by
  apply List.subperm_iff_count.mpr
  intro e
  by_cases hm : e ∈ g.2
  · exact of_decide_eq_true (List.all_eq_true.mp h e hm)
  · rw [@List.count_eq_zero_of_not_mem _ instBEqOfDecidableEq _ _ _ hm]
    exact Nat.zero_le _

def threeD : List (CovarianceEdge 3) := denominatorEdges 3 3
def fiveD : List (CovarianceEdge 5) := denominatorEdges 5 1
theorem threeDenChecked : threeGraphs.all (hasDenominator threeD)=true := by decide +kernel
theorem fiveDenChecked : fiveGraphs.all (hasDenominator fiveD)=true := by decide +kernel

def fastClearedGraphPoly {s : ℕ} (d : List (CovarianceEdge s)) (g : WeightedGraph s) : Poly :=
  fastMul (constant g.1) (fastMul (fastProd ((graphDiff d g.2).map denPoly))
    (fastProd (g.2.map numPoly)))

theorem eval_fastClearedGraphPoly {s : ℕ} (x : Fin s → ℂ) (d : List (CovarianceEdge s))
    (g : WeightedGraph s) :
    eval (liftLabel x) (fastClearedGraphPoly d g)=eval (liftLabel x) (clearedGraphPoly d g) := by
  simp [fastClearedGraphPoly,clearedGraphPoly,eval_fastMul,eval_mul,eval_fastProd]

theorem eval_fastClearedGraphPoly_sum {s : ℕ} (x : Fin s → ℂ) (hx : ∀ i, x i ≠ 0)
    (hs : ∀ i j, x i+x j ≠ 0) (d : List (CovarianceEdge s)) (G : List (WeightedGraph s))
    (hG : ∀ g ∈ G, List.Subperm g.2 d) :
    eval (liftLabel x) (fastSum (G.map (fastClearedGraphPoly d))) =
      denominatorValue d x*((G.map (weightedGraphValue x)).sum) := by
  have h := eval_clearedGraphPoly_sum x hx hs d G hG
  simpa only [eval_fastSum,eval_sum,List.map_map,Function.comp_def,eval_fastClearedGraphPoly] using h

def rhsThree : Poly := [([0,0,0,1,2],1200),([0,1,1,1,2],1200),([0,1,2,2,2],1200)]
def rhsFive : Poly := [([0,1,2,3,4],21600)]

end
end KontsevichExternal
