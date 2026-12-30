import NT.MathematicalPhysics.Aklt.LocalBondEnergy
import NT.MathematicalPhysics.Aklt.CartesianLocality

open Complex Finset Matrix
open scoped BigOperators Matrix ComplexOrder ComplexConjugate

namespace AKLT.CoarseRegion

open FiniteTensor LocalAlgebra

attribute [local instance] siteDecEq

/-- Every actual local maximal-spin projection has zero expectation. -/
def IsFrustrationFree (d : ℕ) (ω : AKLTAlgebraicState d) : Prop :=
  ∀ x y : Site d (8*(d+1)), (Site.lattice d (8*(d+1))).Adj x y →
    ω.evalLocal (pairSupport x y) (physicalPairOn x y (2*(d+1)))=0

theorem cubeEnergy_zero_of_frustrationFree (d N : ℕ) (ω : AKLTAlgebraicState d)
    (hF : IsFrustrationFree d ω) : cubeEnergy d N ω=0 := by
  unfold cubeEnergy physicalCubeHamiltonian
  rw [state_physicalHamiltonian_eq_sum_local]
  have he : (∑ e ∈ internalBonds (cube d N) (8*(d+1)),
      ω.evalLocal (pairSupport e.lo.val e.hi.val) (physicalPairOn e.lo.val e.hi.val (2*(d+1))))=0 :=
    sum_eq_zero (fun e he => hF _ _ ((internalBonds_spec (cube d N) e).mp he))
  rw [he,zero_re]

private theorem cartesianAt_decEq {V : Type*} (A B : DecidableEq V) (v : V) (a : Fin 3) :
    @cartesianAt V A v a = @cartesianAt V B v a :=
  congrArg (fun C => @cartesianAt V C v a) (Subsingleton.elim A B)

private theorem cartesianPair_decEq {V : Type*} (A B : DecidableEq V) (v w : V) (a b : Fin 3) :
    @cartesianPair V A v w a b = @cartesianPair V B v w a b :=
  congrArg (fun C => @cartesianPair V C v w a b) (Subsingleton.elim A B)

theorem frustrationFree_cube_mean_bound (d N n : ℕ) (ω : AKLTAlgebraicState d)
    (hF : IsFrustrationFree d ω)
    (p : PhysicalProbe (cube d N) (8*(d+1))) (a : Fin 3)
    (hbox : ∀ j : Axis d, (n:ℤ)+1 ≤ Site.anchor (regionIndex (cube d N) (8*(d+1)) p).val j ∧
      Site.anchor (regionIndex (cube d N) (8*(d+1)) p).val j+(n:ℤ)+1 < (N:ℤ)) :
    let v := regionIndex (cube d N) (8*(d+1)) p
    |(ω.evalLocal (CubeSites d N) (occupationCartesianOperator (cartesianAt v a))).re| ≤
      spinScale (2*(d+1)) * (2 * (1/2 : ℝ)^n) := by
  dsimp only
  let hE := cubeEnergy_zero_of_frustrationFree d N ω hF
  have h := actual_cube_mixed_quantum_mean_bound d N n (restrictionZeroEnergyDensity d N ω hE) p a hbox
  dsimp only at h
  rw [show (restrictionZeroEnergyDensity d N ω hE).matrix = cubeRawDensity d N ω from rfl,
    cubeRawDensity_cartesian] at h
  let V := Region (cube d N) (8*(d+1))
  let v : V := regionIndex (cube d N) (8*(d+1)) p
  rw [cartesianAt_decEq (V:=V) (inferInstance : LinearOrder V).toDecidableEq
    (inferInstance : DecidableEq V) v a] at h
  exact h

theorem frustrationFree_cube_pair_bound (d N n m : ℕ) (hnm : n ≤ m)
    (ω : AKLTAlgebraicState d) (hF : IsFrustrationFree d ω)
    (p q : PhysicalProbe (cube d N) (8*(d+1))) (a b : Fin 3)
    (hbox : ∀ s : PhysicalProbe (cube d N) (8*(d+1)), (s=p ∨ s=q) → ∀ j : Axis d,
      (m:ℤ)+1 ≤ Site.anchor (regionIndex (cube d N) (8*(d+1)) s).val j ∧
      Site.anchor (regionIndex (cube d N) (8*(d+1)) s).val j+(m:ℤ)+1 < (N:ℤ))
    (hdist : Site.hubStepLength (8*(d+1)) * (2+(d+1)*n) <
      (Site.lattice d (8*(d+1))).dist (regionIndex (cube d N) (8*(d+1)) p).val
        (regionIndex (cube d N) (8*(d+1)) q).val) :
    let v := regionIndex (cube d N) (8*(d+1)) p
    let w := regionIndex (cube d N) (8*(d+1)) q
    |(ω.evalLocal (CubeSites d N) (occupationCartesianOperator (cartesianPair v w a b))).re| ≤
      (spinScale (2*(d+1)))^2 * (8 * (1/2 : ℝ)^n + (2 * (1/2 : ℝ)^m)^2) := by
  dsimp only
  let hE := cubeEnergy_zero_of_frustrationFree d N ω hF
  have h := actual_cube_mixed_quantum_pair_bound d N n m hnm (restrictionZeroEnergyDensity d N ω hE)
    p q a b hbox hdist
  dsimp only at h
  rw [show (restrictionZeroEnergyDensity d N ω hE).matrix = cubeRawDensity d N ω from rfl,
    cubeRawDensity_cartesian] at h
  let V := Region (cube d N) (8*(d+1))
  let v : V := regionIndex (cube d N) (8*(d+1)) p
  let w : V := regionIndex (cube d N) (8*(d+1)) q
  rw [cartesianPair_decEq (V:=V) (inferInstance : LinearOrder V).toDecidableEq
    (inferInstance : DecidableEq V) v w a b] at h
  exact h

/-- The cube mean bound for the same singleton observable in the
algebraic quotient, independent of the enclosing cube. -/
theorem frustrationFree_cube_observable_mean_bound (d N n : ℕ) (ω : AKLTAlgebraicState d)
    (hF : IsFrustrationFree d ω)
    (p : PhysicalProbe (cube d N) (8*(d+1))) (a : Fin 3)
    (hbox : ∀ j : Axis d, (n:ℤ)+1 ≤ Site.anchor (regionIndex (cube d N) (8*(d+1)) p).val j ∧
      Site.anchor (regionIndex (cube d N) (8*(d+1)) p).val j+(n:ℤ)+1 < (N:ℤ)) :
    let v := regionIndex (cube d N) (8*(d+1)) p
    |(ω.expect (cartesianObservable (2*(d+1)) v.val a)).re| ≤
      spinScale (2*(d+1)) * (2 * (1/2 : ℝ)^n) := by
  dsimp only
  rw [cartesianObservable_eq_ofLocal (CubeSites d N),AlgebraicState.expect_ofLocal]
  exact frustrationFree_cube_mean_bound d N n ω hF p a hbox

/-- The same two-site observable is tested in every enclosing cube;
only the explicit distance and face allowances in this estimate
depend on the chosen cube. -/
theorem frustrationFree_cube_observable_pair_bound (d N n m : ℕ) (hnm : n ≤ m)
    (ω : AKLTAlgebraicState d) (hF : IsFrustrationFree d ω)
    (p q : PhysicalProbe (cube d N) (8*(d+1))) (a b : Fin 3)
    (hbox : ∀ s : PhysicalProbe (cube d N) (8*(d+1)), (s=p ∨ s=q) → ∀ j : Axis d,
      (m:ℤ)+1 ≤ Site.anchor (regionIndex (cube d N) (8*(d+1)) s).val j ∧
      Site.anchor (regionIndex (cube d N) (8*(d+1)) s).val j+(m:ℤ)+1 < (N:ℤ))
    (hdist : Site.hubStepLength (8*(d+1)) * (2+(d+1)*n) <
      (Site.lattice d (8*(d+1))).dist (regionIndex (cube d N) (8*(d+1)) p).val
        (regionIndex (cube d N) (8*(d+1)) q).val) :
    let v := regionIndex (cube d N) (8*(d+1)) p
    let w := regionIndex (cube d N) (8*(d+1)) q
    |(ω.expect (cartesianPairObservable (2*(d+1)) v.val w.val a b)).re| ≤
      (spinScale (2*(d+1)))^2 * (8 * (1/2 : ℝ)^n + (2 * (1/2 : ℝ)^m)^2) := by
  dsimp only
  rw [cartesianPairObservable_eq_ofLocal (CubeSites d N),AlgebraicState.expect_ofLocal]
  exact frustrationFree_cube_pair_bound d N n m hnm ω hF p q a b hbox hdist

#print axioms frustrationFree_cube_observable_mean_bound
#print axioms frustrationFree_cube_observable_pair_bound

#print axioms cubeEnergy_zero_of_frustrationFree
#print axioms frustrationFree_cube_mean_bound
#print axioms frustrationFree_cube_pair_bound

end AKLT.CoarseRegion
