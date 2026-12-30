import NT.MathematicalPhysics.Aklt.FiniteDensityCompactness

open Complex Finset Matrix
open scoped BigOperators ComplexOrder Matrix

namespace AKLT.LocalAlgebra

variable {I : Type*} [fI : Fintype I] [dI : DecidableEq I]

/-- Trace computed using an explicitly selected finite enumeration. -/
private noncomputable def traceProductUsing (F : Fintype I) (A D : Matrix I I ℂ) : ℂ := by
  letI := F
  exact (A*D).trace

theorem MatrixState.trace_density_using (φ : @MatrixState I fI dI) (F : Fintype I)
    (A : Matrix I I ℂ) :
    @MatrixState.eval I fI dI φ A = traceProductUsing F A (@MatrixState.density I fI dI φ) :=
  (@MatrixState.trace_density I fI dI φ A).trans
    (congrArg (fun G => traceProductUsing G A (@MatrixState.density I fI dI φ)) (Subsingleton.elim fI F))

theorem MatrixState.density_trace_one_using (φ : @MatrixState I fI dI) (F : Fintype I) :
    @Matrix.trace _ _ F _ (@MatrixState.density I fI dI φ)=1 := by
  calc
    _ = @Matrix.trace _ _ fI _ (@MatrixState.density I fI dI φ) :=
      congrArg (fun G => @Matrix.trace _ _ G _ (@MatrixState.density I fI dI φ)) (Subsingleton.elim F fI)
    _ = _ := @MatrixState.density_trace_one I fI dI φ

theorem MatrixState.norm_eval_le_sum_entries [Nonempty I] (φ : MatrixState I) (A : Matrix I I ℂ) :
    ‖φ.eval A‖≤∑ i : I, ∑ j : I, ‖A i j‖ := by
  rw [φ.trace_density]
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (sum_le_sum (fun i _ => (norm_sum_le _ _).trans ?_))
  exact sum_le_sum (fun j _ => by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (FiniteTensor.density_entry_norm_le_one _ φ.density_positive φ.density_trace_one j i))

variable {X K : Type*} [DecidableEq X] [DecidableEq K] [Fintype K]

/-- Restrict a finite state to a smaller tensor support. -/
noncomputable def MatrixState.restrictLocal {S T : Finset X}
    (φ : MatrixState (Config K T)) (h : S⊆T) : MatrixState (Config K S) where
  eval := φ.eval.comp (liftAlgHom h).toLinearMap
  eval_one := by
    change φ.eval (lift h 1)=1
    rw [lift_one,φ.eval_one]
  positive A := by
    change 0≤φ.eval (lift h (Aᴴ*A))
    rw [lift_mul,lift_conjTranspose]
    exact φ.positive _

end AKLT.LocalAlgebra

namespace AKLT.CoarseRegion

open FiniteTensor LocalAlgebra

attribute [local instance] siteDecEq

abbrev CubeMatrixState (d M : ℕ) :=
  MatrixState (Config (Fin (2*(d+1)+1)) (CubeSites d M))

noncomputable def finiteCubeRawDensity (d M : ℕ) (σ : CubeMatrixState d M) :
    Matrix (CubeRawWords d M) (CubeRawWords d M) ℂ :=
  expandOccupationDensity (V:=Region (cube d M) (8*(d+1))) (z:=2*(d+1)) σ.density

theorem finiteCubeRawDensity_trace (d M : ℕ) (σ : CubeMatrixState d M) :
    @Matrix.trace _ _ (rawWordFintype (Region (cube d M) (8*(d+1))) (2*(d+1))) _ (finiteCubeRawDensity d M σ)=1 := by
  unfold finiteCubeRawDensity
  rw [expandOccupationDensity_trace]
  exact σ.density_trace_one_using (occupationFintype (Region (cube d M) (8*(d+1))) (2*(d+1)))

theorem finiteCubeRawDensity_energy (d M : ℕ) (σ : CubeMatrixState d M) :
    letI := rawWordFintype (Region (cube d M) (8*(d+1))) (2*(d+1))
    ((finiteHamiltonian (internalBonds (cube d M) (8*(d+1))) (2*(d+1)))*finiteCubeRawDensity d M σ).trace.re =
      (σ.eval (physicalCubeHamiltonian d M)).re := by
  unfold finiteCubeRawDensity
  rw [raw_trace_expandOccupationDensity]
  exact (congrArg Complex.re (σ.trace_density_using
    (occupationFintype (Region (cube d M) (8*(d+1))) (2*(d+1))) (physicalCubeHamiltonian d M))).symm

theorem finiteCubeRawDensity_cartesian (d M : ℕ) (σ : CubeMatrixState d M)
    (op : Region (cube d M) (8*(d+1)) → Option (Fin 3)) :
    mixedCartesianExpectation (finiteCubeRawDensity d M σ) op =
      (σ.eval (occupationCartesianOperator op)).re := by
  unfold finiteCubeRawDensity
  rw [mixedCartesianExpectation_expand]
  exact (congrArg Complex.re (σ.trace_density_using
    (occupationFintype (Region (cube d M) (8*(d+1))) (2*(d+1))) (occupationCartesianOperator op))).symm

/-- The actual finite cube input needed for the spin bounds works
for every positive trace-one zero-energy occupation state, including
limits of restrictions, independently of any global extension. -/
noncomputable def finiteCubeZeroEnergy (d M : ℕ) (σ : CubeMatrixState d M)
    (hz : (σ.eval (physicalCubeHamiltonian d M)).re=0) : CubeZeroEnergyDensity d M where
  matrix := finiteCubeRawDensity d M σ
  positive :=
    haveI : Nonempty (Config (Fin (2*(d+1)+1)) (CubeSites d M)) := ⟨fun _ => 0⟩
    expandOccupationDensity_positive _ σ.density_positive
  trace_one := finiteCubeRawDensity_trace d M σ
  localSymmetry := expandOccupationDensity_localSymmetry _
  zero_energy := (finiteCubeRawDensity_energy d M σ).trans hz

private theorem cartesianPair_decEq {I : Type*} (A B : DecidableEq I) (v w : I) (a b : Fin 3) :
    @cartesianPair I A v w a b = @cartesianPair I B v w a b :=
  congrArg (fun C => @cartesianPair I C v w a b) (Subsingleton.elim A B)

theorem finiteCubeState_pair_bound (d M n m : ℕ) (hnm : n ≤ m)
    (σ : CubeMatrixState d M) (h0 : (σ.eval (physicalCubeHamiltonian d M)).re=0)
    (p q : PhysicalProbe (cube d M) (8*(d+1))) (a b : Fin 3)
    (hbox : ∀ s : PhysicalProbe (cube d M) (8*(d+1)), (s=p ∨ s=q) → ∀ j : Axis d,
      (m:ℤ)+1 ≤ Site.anchor (regionIndex (cube d M) (8*(d+1)) s).val j ∧
      Site.anchor (regionIndex (cube d M) (8*(d+1)) s).val j+(m:ℤ)+1 < (M:ℤ))
    (hdist : Site.hubStepLength (8*(d+1)) * (2+(d+1)*n) <
      (Site.lattice d (8*(d+1))).dist (regionIndex (cube d M) (8*(d+1)) p).val
        (regionIndex (cube d M) (8*(d+1)) q).val) :
    let v := regionIndex (cube d M) (8*(d+1)) p
    let w := regionIndex (cube d M) (8*(d+1)) q
    |(σ.eval (occupationCartesianOperator (cartesianPair v w a b))).re| ≤
      (spinScale (2*(d+1)))^2 * (8 * (1/2 : ℝ)^n + (2 * (1/2 : ℝ)^m)^2) := by
  dsimp only
  have h := actual_cube_mixed_quantum_pair_bound d M n m hnm (finiteCubeZeroEnergy d M σ h0)
    p q a b hbox hdist
  dsimp only at h
  rw [show (finiteCubeZeroEnergy d M σ h0).matrix = finiteCubeRawDensity d M σ from rfl,
    finiteCubeRawDensity_cartesian] at h
  let V := Region (cube d M) (8*(d+1))
  let v : V := regionIndex (cube d M) (8*(d+1)) p
  let w : V := regionIndex (cube d M) (8*(d+1)) q
  rw [cartesianPair_decEq (I:=V) (inferInstance : LinearOrder V).toDecidableEq
    (inferInstance : DecidableEq V) v w a b] at h
  exact h

#print axioms finiteCubeZeroEnergy
#print axioms finiteCubeState_pair_bound

end AKLT.CoarseRegion
