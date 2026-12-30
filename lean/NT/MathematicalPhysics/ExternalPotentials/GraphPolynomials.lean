import NT.MathematicalPhysics.ExternalPotentials.NatPolynomialCheck
import NT.MathematicalPhysics.ExternalPotentials.GraphCovarianceClear

namespace KontsevichExternal

namespace NatPolynomialCheck

variable {R : Type*} [CommSemiring R]

def constant (c : ℕ) : Poly := [([],c)]
def var (i : ℕ) : Poly := [([i],1)]
def prod (p : List Poly) : Poly := p.foldr mul (constant 1)
def sum (p : List Poly) : Poly := p.foldr add []

@[simp] theorem eval_constant (x : ℕ → R) (c : ℕ) :
    eval x (constant c)=c := by simp [eval,evalTerm,constant]

@[simp] theorem eval_var (x : ℕ → R) (i : ℕ) :
    eval x (var i)=x i := by simp [eval,evalTerm,var]

@[simp] theorem eval_prod (x : ℕ → R) (p : List Poly) :
    eval x (prod p)=(p.map (eval x)).prod := by
  induction p with
  | nil => simp [prod]
  | cons t p ih =>
    change eval x (mul t (prod p))=eval x t*(p.map (eval x)).prod
    rw [eval_mul,ih]

@[simp] theorem eval_sum (x : ℕ → R) (p : List Poly) :
    eval x (sum p)=(p.map (eval x)).sum := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    change eval x (add t (sum p))=eval x t+(p.map (eval x)).sum
    rw [eval_add,ih]

end NatPolynomialCheck

open NatPolynomialCheck

noncomputable section

variable {s : ℕ}

def denPoly (e : CovarianceEdge s) : Poly :=
  if e.1=e.2 then constant 1 else add (var e.1.val) (var e.2.val)

def numPoly (e : CovarianceEdge s) : Poly :=
  if e.1=e.2 then var e.1.val else [([e.1.val,e.2.val],2)]

def liftLabel (x : Fin s → ℂ) (i : ℕ) : ℂ := if h : i<s then x ⟨i,h⟩ else 0

@[simp] theorem liftLabel_fin (x : Fin s → ℂ) (i : Fin s) : liftLabel x i.val=x i := by
  simp [liftLabel,i.isLt]

@[simp] theorem eval_denPoly (x : Fin s → ℂ) (e : CovarianceEdge s) :
    eval (liftLabel x) (denPoly e)=edgeDenominator x e := by
  by_cases h : e.1=e.2 <;> simp [denPoly,edgeDenominator,h,eval_add]

@[simp] theorem eval_numPoly (x : Fin s → ℂ) (e : CovarianceEdge s) :
    eval (liftLabel x) (numPoly e)=edgeNumerator x e := by
  by_cases h : e.1=e.2 <;> simp [numPoly,edgeNumerator,h,eval,evalTerm,var]; ring

abbrev WeightedGraph (s : ℕ) := ℕ × List (CovarianceEdge s)

def graphDiff (d m : List (CovarianceEdge s)) : List (CovarianceEdge s) :=
  @List.diff _ instBEqOfDecidableEq d m

/-- Evaluate the common-denominator numerator by small integer polynomial
arithmetic. Subtraction of edge lists removes one occurrence at a time. -/
def clearedGraphPoly (d : List (CovarianceEdge s)) (g : WeightedGraph s) : Poly :=
  mul (constant g.1) (mul (prod ((graphDiff d g.2).map denPoly)) (prod (g.2.map numPoly)))

def denominatorValue (d : List (CovarianceEdge s)) (x : Fin s → ℂ) : ℂ :=
  (d.map (edgeDenominator x)).prod

def weightedGraphValue (x : Fin s → ℂ) (g : WeightedGraph s) : ℂ :=
  g.1 * (g.2.map (edgeRationalFactor x)).prod

theorem eval_clearedGraphPoly (x : Fin s → ℂ) (hx : ∀ i, x i ≠ 0)
    (hs : ∀ i j, x i+x j ≠ 0) (d : List (CovarianceEdge s))
    (g : WeightedGraph s) (hg : List.Subperm g.2 d) :
    eval (liftLabel x) (clearedGraphPoly d g)=denominatorValue d x*weightedGraphValue x g := by
  simp only [clearedGraphPoly,eval_mul,eval_constant,eval_prod,List.map_map,Function.comp_def,
    eval_denPoly,eval_numPoly]
  have h := graph_common_denominator x hx hs (g.2 : Multiset (CovarianceEdge s)) d
    (Multiset.coe_le.mpr hg)
  rw [Multiset.coe_sub] at h
  simp only [Multiset.map_coe,Multiset.prod_coe] at h
  change (g.1:ℂ)*(((graphDiff d g.2).map (edgeDenominator x)).prod *
    (g.2.map (edgeNumerator x)).prod)=_
  unfold graphDiff
  rw [← h]
  unfold denominatorValue weightedGraphValue
  ring

theorem eval_clearedGraphPoly_sum (x : Fin s → ℂ) (hx : ∀ i, x i ≠ 0)
    (hs : ∀ i j, x i+x j ≠ 0) (d : List (CovarianceEdge s)) (G : List (WeightedGraph s))
    (hG : ∀ g ∈ G, List.Subperm g.2 d) :
    eval (liftLabel x) (sum (G.map (clearedGraphPoly d))) =
      denominatorValue d x*((G.map (weightedGraphValue x)).sum) := by
  rw [eval_sum,← List.sum_map_mul_left,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro g hg
  exact eval_clearedGraphPoly x hx hs d g (hG g hg)

theorem denominatorValue_ne_zero (d : List (CovarianceEdge s)) (x : Fin s → ℂ)
    (hs : ∀ i j, x i+x j ≠ 0) :
    denominatorValue d x ≠ 0 := by
  unfold denominatorValue
  apply List.prod_ne_zero
  intro hg
  obtain ⟨e,_,he⟩ := List.mem_map.mp hg
  by_cases hd : e.1=e.2 <;> simp [edgeDenominator,hd,hs] at he

#print axioms eval_clearedGraphPoly_sum

end
end KontsevichExternal
