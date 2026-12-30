import NT.PolynomialTheory.PolynomialComposition.Input

open Polynomial Filter Topology

namespace FiskComposition

/-- Uniform convergence on each compact subset, used for Fisk's analytic closure. -/
def OnCompacts {T : Type*} [TopologicalSpace T] (u : ℕ → T → ℂ) (f : T → ℂ) : Prop :=
  ∀ K : Set T, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∀ x ∈ K, dist (u n x) (f x) < ε

noncomputable def mvFunction {d : ℕ} (p : MPoly d) (x : Fin d → ℂ) : ℂ :=
  MvPolynomial.eval₂ Complex.ofRealHom x p

noncomputable def polyFunction (p : ℝ[X]) (z : ℂ) : ℂ :=
  p.eval₂ Complex.ofRealHom z

/-- Analytic closure of the multivariable input class in Chapter 13. -/
def AnalyticClosureP {d : ℕ} (f : (Fin d → ℂ) → ℂ) : Prop :=
  ∃ u : ℕ → MPoly d, (∀ n, InP (u n)) ∧ OnCompacts (fun n => mvFunction (u n)) f

def InPPos (p : ℝ[X]) : Prop :=
  p.Splits ∧ ∀ k ≤ p.natDegree, 0 < p.coeff k

/-- Analytic closure of the positive real-rooted univariate class. -/
def AnalyticClosurePos (f : ℂ → ℂ) : Prop :=
  ∃ u : ℕ → ℝ[X], (∀ n, InPPos (u n)) ∧ OnCompacts (fun n => polyFunction (u n)) f

/-- The polynomial closure in Definition 11.1, for one remaining variable.
All polynomials in a witnessing sequence have a common positive degree. -/
def PolynomialClosureOne (f : ℂ → ℂ) : Prop :=
  ∃ p : ℝ[X], polyFunction p = f ∧
  ∃ D : ℕ, 0 < D ∧ ∃ u : ℕ → ℝ[X],
    (∀ n, (u n).natDegree = D ∧ (u n).Splits ∧ 0 < (u n).leadingCoeff) ∧
    (∀ k, Tendsto (fun n => (u n).coeff k) atTop (𝓝 (p.coeff k)))

/-- The d=1 instance of the first assertion of Fisk Conjecture 10.100.
The functions c k are the y-power coefficients of the stated composition,
expressed by the convergent power series. A counterexample to this instance
refutes the unrestricted first assertion. -/
def Conjecture10100OnePartOne : Prop :=
  ∀ (e : ℕ) (F : (Fin (e+1) → ℂ) → ℂ) (G : Fin e → ℂ → ℂ) (c : ℕ → ℂ → ℂ),
    AnalyticClosureP F → (∀ i, AnalyticClosurePos (G i)) →
    (∀ x y : ℂ, HasSum (fun k : ℕ => c k x * y^k)
      (F (Fin.cons x (fun j => G j y)))) →
    ∀ k, PolynomialClosureOne (c k)

theorem poly_mem_analytic_input {d : ℕ} {p : MPoly d} (hp : InP p) :
    AnalyticClosureP (mvFunction p) := by
  refine ⟨fun _ => p, fun _ => hp, ?_⟩
  intro K hK ε he
  exact Eventually.of_forall (fun _ x hx => by simpa using he)

theorem poly_mem_analytic_pos {p : ℝ[X]} (hp : InPPos p) :
    AnalyticClosurePos (polyFunction p) := by
  refine ⟨fun _ => p, fun _ => hp, ?_⟩
  intro K hK ε he
  exact Eventually.of_forall (fun _ x hx => by simpa using he)

end FiskComposition
