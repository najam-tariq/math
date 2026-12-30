import NT.MathematicalPhysics.ExternalPotentials.SymmetricGraphSums
import Mathlib.Algebra.Order.Sub.Unbundled.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

namespace KontsevichExternal

noncomputable section

variable {s : ℕ}

abbrev CovarianceEdge (s : ℕ) := Fin s × Fin s

/-- The loop denominator has already cancelled. -/
def edgeDenominator (x : Fin s → ℂ) (e : CovarianceEdge s) : ℂ :=
  if e.1=e.2 then 1 else x e.1+x e.2

def edgeNumerator (x : Fin s → ℂ) (e : CovarianceEdge s) : ℂ :=
  if e.1=e.2 then x e.1 else 2*x e.1*x e.2

def edgeRationalFactor (x : Fin s → ℂ) (e : CovarianceEdge s) : ℂ :=
  inversePairFactor (x e.1) (x e.2)

theorem edgeDenominator_mul_factor (x : Fin s → ℂ) (hx : ∀ i, x i ≠ 0)
    (hadd : ∀ i j, x i + x j ≠ 0) (e : CovarianceEdge s) :
    edgeDenominator x e * edgeRationalFactor x e=edgeNumerator x e := by
  by_cases hd : e.1=e.2
  · simp [edgeDenominator,edgeRationalFactor,edgeNumerator,hd,inversePairFactor_self,hx]
  · simp only [edgeDenominator,edgeRationalFactor,edgeNumerator,inversePairFactor,hd,if_false]
    field_simp
    exact mul_div_cancel_right₀ _ (hadd _ _)

/-- Clear a common denominator certified to contain each graph edge with
its full multiplicity. The remaining product uses the exact multiset
difference. -/
theorem graph_common_denominator (x : Fin s → ℂ) (hx : ∀ i, x i ≠ 0)
    (hadd : ∀ i j, x i+x j ≠ 0)
    (m d : Multiset (CovarianceEdge s)) (h : m≤d) :
    (d.map (edgeDenominator x)).prod * (m.map (edgeRationalFactor x)).prod =
      ((d-m).map (edgeDenominator x)).prod * (m.map (edgeNumerator x)).prod := by
  have hh : (m.map (edgeDenominator x)).prod * (m.map (edgeRationalFactor x)).prod =
      (m.map (edgeNumerator x)).prod := by
    clear h d
    induction m using Multiset.induction_on with
    | empty => simp
    | cons e l ih =>
      simp only [Multiset.map_cons,Multiset.prod_cons]
      rw [show (edgeDenominator x e * (Multiset.map (edgeDenominator x) l).prod) *
          (edgeRationalFactor x e * (Multiset.map (edgeRationalFactor x) l).prod) =
            (edgeDenominator x e*edgeRationalFactor x e)*
            ((Multiset.map (edgeDenominator x) l).prod*
              (Multiset.map (edgeRationalFactor x) l).prod) by ring,
        edgeDenominator_mul_factor x hx hadd,ih]
  have he := congrArg (fun t => (Multiset.map (edgeDenominator x) t).prod) (tsub_add_cancel_of_le h)
  simp only [Multiset.map_add,Multiset.prod_add] at he
  rw [← he,mul_assoc,hh]

#print axioms graph_common_denominator

end
end KontsevichExternal
