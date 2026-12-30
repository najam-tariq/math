import NT.MathematicalPhysics.Aklt.PhysicalSpinMean

open Finset MeasureTheory
open scoped BigOperators ENNReal Matrix

namespace AKLT.CoarseRegion

open FiniteTensor

/-- Raw two-point bound, with the separate face term still visible.
The split into a covariance and the product of the means stays valid
for each arbitrary pure finite kernel tensor. -/
theorem actual_cube_quantum_pair_bound (d N n m : ℕ) (hnm : n ≤ m)
    (ψ : State (Region (cube d N) (8*(d+1))) (2*(d+1))) (hψ : ψ≠0)
    (hs : LocalSymmetry ψ) (hu : (∑ w, Complex.normSq (ψ w))=1)
    (hk : finiteHamiltonian (internalBonds (cube d N) (8*(d+1))) (2*(d+1)) *ᵥ ψ=0)
    (p q : PhysicalProbe (cube d N) (8*(d+1))) (a b : Fin 3)
    (hbox : ∀ s : PhysicalProbe (cube d N) (8*(d+1)), (s=p ∨ s=q) → ∀ j : Axis d,
      (m:ℤ)+1 ≤ Site.anchor (regionIndex (cube d N) (8*(d+1)) s).val j ∧
      Site.anchor (regionIndex (cube d N) (8*(d+1)) s).val j+(m:ℤ)+1 < (N:ℤ))
    (hdist : Site.hubStepLength (8*(d+1)) * (2+(d+1)*n) <
      (Site.lattice d (8*(d+1))).dist (regionIndex (cube d N) (8*(d+1)) p).val
        (regionIndex (cube d N) (8*(d+1)) q).val) :
    let v := regionIndex (cube d N) (8*(d+1)) p
    let w := regionIndex (cube d N) (8*(d+1)) q
    |cartesianExpectation (occupationCoeff ψ) (cartesianPair v w a b)| ≤
      (spinScale (2*(d+1)))^2 * (8 * (1/2 : ℝ)^n + (2 * (1/2 : ℝ)^m)^2) := by
  dsimp only
  let r := 8*(d+1)
  let K := spinScale (2*(d+1))
  let v := regionIndex (cube d N) r p
  let w := regionIndex (cube d N) r q
  let X := cartesianExpectation (occupationCoeff ψ) (cartesianPair v w a b)
  let Y := cartesianExpectation (occupationCoeff ψ) (cartesianAt v a)
  let Z := cartesianExpectation (occupationCoeff ψ) (cartesianAt w b)
  let ε := 2*(1/2:ℝ)^m
  have hc : |X-Y*Z| ≤ K^2*(8*(1/2:ℝ)^n) :=
    actual_cube_quantum_covariance_of_graph_distance d N n ψ hψ hs hu hk p q a b
      (fun j => by have h := hbox p (Or.inl rfl) j; omega) hdist
  have hY : |Y| ≤ K*ε := actual_cube_quantum_mean_bound d N m ψ hψ hs hu hk p a (hbox p (Or.inl rfl))
  have hZ : |Z| ≤ K*ε := actual_cube_quantum_mean_bound d N m ψ hψ hs hu hk q b (hbox q (Or.inr rfl))
  have hu' : 0 ≤ K*ε := hY.trans' (abs_nonneg _)
  calc
    |X| = |(X-Y*Z)+Y*Z| := by rw [sub_add_cancel]
    _ ≤ |X-Y*Z|+|Y*Z| := abs_add_le _ _
    _ ≤ K^2*(8*(1/2:ℝ)^n)+(K*ε)*(K*ε) := by
      rw [abs_mul]
      exact add_le_add hc (mul_le_mul hY hZ (abs_nonneg _) hu')
    _ = _ := by ring

#print axioms actual_cube_quantum_pair_bound

end AKLT.CoarseRegion
