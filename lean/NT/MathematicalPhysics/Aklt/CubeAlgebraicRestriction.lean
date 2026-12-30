import NT.MathematicalPhysics.Aklt.OccupationDensityBridge

open Complex Finset Matrix
open scoped BigOperators Matrix ComplexOrder ComplexConjugate

namespace AKLT.LocalAlgebra

variable {X K : Type*} [DecidableEq X] [DecidableEq K] [Fintype K]

/-- Evaluate a matrix on its explicitly named support. -/
noncomputable def AlgebraicState.evalLocal (ω : AlgebraicState X K) (S : Finset X)
    (A : LocalMatrix K S) : ℂ := (ω.localState S).eval A

@[implicit_reducible] private def localFintype (S : Finset X) : Fintype (Config K S) := inferInstance

private noncomputable def traceMulWith {I : Type*} (F : Fintype I)
    (A D : Matrix I I ℂ) : ℂ := by
  letI := F
  exact (A*D).trace

private theorem evalLocal_trace_native (ω : AlgebraicState X K) (S : Finset X)
    (A : LocalMatrix K S) :
    ω.evalLocal S A = traceMulWith (localFintype (K:=K) S) A (ω.localDensity S) :=
  (ω.localState S).trace_density A

theorem AlgebraicState.evalLocal_trace (ω : AlgebraicState X K) (S : Finset X)
    (F : Fintype (Config K S)) (A : LocalMatrix K S) :
    ω.evalLocal S A = traceMulWith F A (ω.localDensity S) :=
  (evalLocal_trace_native ω S A).trans
    (congrArg (fun G => traceMulWith G A (ω.localDensity S)) (Subsingleton.elim _ _))

theorem AlgebraicState.localDensity_trace_any (ω : AlgebraicState X K) (S : Finset X)
    (F : Fintype (Config K S)) : @Matrix.trace _ _ F _ (ω.localDensity S)=1 := by
  calc
    _ = @Matrix.trace _ _ (localFintype (K:=K) S) _ (ω.localDensity S) :=
      congrArg (fun G => @Matrix.trace _ _ G _ (ω.localDensity S)) (Subsingleton.elim _ _)
    _ = _ := ω.localDensity_trace_one S

end AKLT.LocalAlgebra

namespace AKLT.FiniteTensor

/-- The exact enumeration used in the occupation-basis matrix products. -/
@[implicit_reducible] def occupationFintype (V : Type*) [Fintype V] [LinearOrder V] (z : ℕ) :
    Fintype (Occupancy V z) := inferInstance

@[implicit_reducible] def rawWordFintype (V : Type*) [Fintype V] [LinearOrder V] (z : ℕ) :
    Fintype (RawWord V z) := inferInstance

end AKLT.FiniteTensor

namespace AKLT.CoarseRegion

open FiniteTensor LocalAlgebra

noncomputable local instance siteDecEq (d r : ℕ) : DecidableEq (Site d r) := Classical.decEq _

abbrev AKLTAlgebraicState (d : ℕ) :=
  AlgebraicState (Site d (8*(d+1))) (Fin (2*(d+1)+1))

noncomputable abbrev CubeSites (d N : ℕ) := region (r:=8*(d+1)) (cube d N)

noncomputable def physicalCubeHamiltonian (d N : ℕ) :
    LocalMatrix (Fin (2*(d+1)+1)) (CubeSites d N) :=
  compressOccupation (finiteHamiltonian (internalBonds (cube d N) (8*(d+1))) (2*(d+1)))

noncomputable def cubeEnergy (d N : ℕ) (ω : AKLTAlgebraicState d) : ℝ :=
  (ω.evalLocal (CubeSites d N) (physicalCubeHamiltonian d N)).re

/-- Expand the physical density of an actual cube restriction into the
raw computational space using the isometric occupation embedding. -/
noncomputable def cubeRawDensity (d N : ℕ) (ω : AKLTAlgebraicState d) :
    Matrix (CubeRawWords d N) (CubeRawWords d N) ℂ :=
  expandOccupationDensity (V:=Region (cube d N) (8*(d+1))) (z:=2*(d+1))
    (ω.localDensity (CubeSites d N))

theorem cubeRawDensity_trace (d N : ℕ) (ω : AKLTAlgebraicState d) :
    @Matrix.trace _ _ (rawWordFintype (Region (cube d N) (8*(d+1))) (2*(d+1))) _ (cubeRawDensity d N ω)=1 := by
  unfold cubeRawDensity
  rw [expandOccupationDensity_trace]
  exact ω.localDensity_trace_any (CubeSites d N)
    (occupationFintype (Region (cube d N) (8*(d+1))) (2*(d+1)))

theorem cubeRawDensity_energy (d N : ℕ) (ω : AKLTAlgebraicState d) :
    letI := rawWordFintype (Region (cube d N) (8*(d+1))) (2*(d+1))
    ((finiteHamiltonian (internalBonds (cube d N) (8*(d+1))) (2*(d+1)))*cubeRawDensity d N ω).trace.re =
      cubeEnergy d N ω := by
  unfold cubeRawDensity
  rw [raw_trace_expandOccupationDensity]
  exact (congrArg Complex.re (ω.evalLocal_trace (CubeSites d N)
    (occupationFintype (Region (cube d N) (8*(d+1))) (2*(d+1))) (physicalCubeHamiltonian d N))).symm

theorem cubeRawDensity_cartesian (d N : ℕ) (ω : AKLTAlgebraicState d)
    (op : Region (cube d N) (8*(d+1)) → Option (Fin 3)) :
    mixedCartesianExpectation (cubeRawDensity d N ω) op =
      (ω.evalLocal (CubeSites d N) (occupationCartesianOperator op)).re := by
  unfold cubeRawDensity
  rw [mixedCartesianExpectation_expand]
  exact (congrArg Complex.re (ω.evalLocal_trace (CubeSites d N)
    (occupationFintype (Region (cube d N) (8*(d+1))) (2*(d+1))) (occupationCartesianOperator op))).symm

noncomputable def restrictionZeroEnergyDensity (d N : ℕ) (ω : AKLTAlgebraicState d)
    (hE : cubeEnergy d N ω=0) : CubeZeroEnergyDensity d N where
  matrix := cubeRawDensity d N ω
  positive := expandOccupationDensity_positive _ (ω.localDensity_positive (CubeSites d N))
  trace_one := cubeRawDensity_trace d N ω
  localSymmetry := expandOccupationDensity_localSymmetry _
  zero_energy := (cubeRawDensity_energy d N ω).trans hE

#print axioms cubeRawDensity_trace
#print axioms cubeRawDensity_energy
#print axioms cubeRawDensity_cartesian
#print axioms restrictionZeroEnergyDensity

end AKLT.CoarseRegion
