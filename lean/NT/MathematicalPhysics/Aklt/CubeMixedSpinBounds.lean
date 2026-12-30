import NT.MathematicalPhysics.Aklt.FiniteMixedSpin

open Finset Matrix
open scoped BigOperators ENNReal Matrix ComplexOrder

namespace AKLT.CoarseRegion

open FiniteTensor

abbrev CubeRawWords (d N : ℕ) := RawWord (Region (cube d N) (8*(d+1))) (2*(d+1))

/-- A finite locally symmetric AKLT density matrix with zero expected
internal energy. There is no hypothesis of purity or symmetry of its
boundary spins. -/
structure CubeZeroEnergyDensity (d N : ℕ) where
  matrix : Matrix (CubeRawWords d N) (CubeRawWords d N) ℂ
  positive : matrix.PosSemidef
  trace_one : matrix.trace=1
  localSymmetry : ∀ j, LocalSymmetry (fun i => matrix i j)
  zero_energy : ((finiteHamiltonian (internalBonds (cube d N) (8*(d+1))) (2*(d+1)))*matrix).trace.re=0

theorem actual_cube_mixed_quantum_mean_bound (d N n : ℕ)
    (D : CubeZeroEnergyDensity d N)
    (p : PhysicalProbe (cube d N) (8*(d+1))) (a : Fin 3)
    (hbox : ∀ j : Axis d, (n:ℤ)+1 ≤ Site.anchor (regionIndex (cube d N) (8*(d+1)) p).val j ∧
      Site.anchor (regionIndex (cube d N) (8*(d+1)) p).val j+(n:ℤ)+1 < (N:ℤ)) :
    let v := regionIndex (cube d N) (8*(d+1)) p
    |mixedCartesianExpectation D.matrix (cartesianAt v a)| ≤
      spinScale (2*(d+1)) * (2 * (1/2 : ℝ)^n) := by
  dsimp only
  rw [mixedCartesianExpectation_spectral D.matrix D.positive]
  apply abs_weighted_sum_le_of_nonneg _ _ _ (densityWeight_nonneg D.positive)
    (densityWeight_sum D.positive D.trace_one)
  intro k hk
  exact actual_cube_quantum_mean_bound d N n (densityMode D.positive k)
    (densityMode_ne_zero D.positive k)
    (densityMode_localSymmetry D.matrix D.positive D.localSymmetry k hk)
    (densityMode_norm D.positive k)
    (finiteDensity_zero_energy_mode _ D.matrix D.positive D.zero_energy k hk) p a hbox

/-- A bound on the raw two-point expectation is linear in the
density, so the same graph-distance and face bounds hold for every
mixed finite AKLT state with zero expected internal energy. -/
theorem actual_cube_mixed_quantum_pair_bound (d N n m : ℕ) (hnm : n ≤ m)
    (D : CubeZeroEnergyDensity d N)
    (p q : PhysicalProbe (cube d N) (8*(d+1))) (a b : Fin 3)
    (hbox : ∀ s : PhysicalProbe (cube d N) (8*(d+1)), (s=p ∨ s=q) → ∀ j : Axis d,
      (m:ℤ)+1 ≤ Site.anchor (regionIndex (cube d N) (8*(d+1)) s).val j ∧
      Site.anchor (regionIndex (cube d N) (8*(d+1)) s).val j+(m:ℤ)+1 < (N:ℤ))
    (hdist : Site.hubStepLength (8*(d+1)) * (2+(d+1)*n) <
      (Site.lattice d (8*(d+1))).dist (regionIndex (cube d N) (8*(d+1)) p).val
        (regionIndex (cube d N) (8*(d+1)) q).val) :
    let v := regionIndex (cube d N) (8*(d+1)) p
    let w := regionIndex (cube d N) (8*(d+1)) q
    |mixedCartesianExpectation D.matrix (cartesianPair v w a b)| ≤
      (spinScale (2*(d+1)))^2 * (8 * (1/2 : ℝ)^n + (2 * (1/2 : ℝ)^m)^2) := by
  dsimp only
  rw [mixedCartesianExpectation_spectral D.matrix D.positive]
  apply abs_weighted_sum_le_of_nonneg _ _ _ (densityWeight_nonneg D.positive)
    (densityWeight_sum D.positive D.trace_one)
  intro k hk
  exact actual_cube_quantum_pair_bound d N n m hnm (densityMode D.positive k)
    (densityMode_ne_zero D.positive k)
    (densityMode_localSymmetry D.matrix D.positive D.localSymmetry k hk)
    (densityMode_norm D.positive k)
    (finiteDensity_zero_energy_mode _ D.matrix D.positive D.zero_energy k hk) p q a b hbox hdist

#print axioms actual_cube_mixed_quantum_mean_bound
#print axioms actual_cube_mixed_quantum_pair_bound

end AKLT.CoarseRegion
