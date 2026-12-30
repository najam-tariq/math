import NT.MathematicalPhysics.Aklt.AlgebraicGroundState

open Complex Finset Matrix Filter
open scoped BigOperators Matrix ComplexOrder Topology

namespace AKLT.CoarseRegion

open FiniteTensor LocalAlgebra Site

attribute [local instance] siteDecEq

variable {d : ℕ}

private theorem cube_insideHamiltonian (d N : ℕ) :
    insideHamiltonian (CubeSites d N)=physicalCubeHamiltonian d N := rfl

/-- The normalized raw VBS vector induces an actual normalized
occupation-basis kernel vector of the physical cube Hamiltonian. -/
theorem cube_physical_kernel_unit (d N : ℕ) :
    ∃ ψ : Config (Fin (2*(d+1)+1)) (CubeSites d N) → ℂ,
      insideHamiltonian (CubeSites d N) *ᵥ ψ=0 ∧ ∑ j, Complex.normSq (ψ j)=1 := by
  let r := 8*(d+1)
  let z := 2*(d+1)
  let V := Region (cube d N) r
  let Hraw := finiteHamiltonian (internalBonds (cube d N) r) z
  obtain ⟨v,hs,hv,hn⟩ := region_unit_vbs (cube d N) r
  let ψ := occupationCoeff v
  refine ⟨ψ,?_,?_⟩
  · let f (F : Fintype (Occupancy V z)) : Occupancy V z → ℂ :=
      letI := F
      compressOccupation Hraw *ᵥ ψ
    have h : f (occupationFintype V z)=0 := compressOccupation_annihilates Hraw v hs hv
    have hF : f inferInstance=f (occupationFintype V z) := congrArg f (Subsingleton.elim _ _)
    exact hF.trans h
  · let f (F : Fintype (Occupancy V z)) : ℝ :=
      @Finset.sum _ _ _ (@Finset.univ _ F) (fun j => Complex.normSq (ψ j))
    have h : f (occupationFintype V z)=1 := (occupationCoeff_norm v hs).trans hn
    have hF : f inferInstance=f (occupationFintype V z) := congrArg f (Subsingleton.elim _ _)
    exact hF.trans h

/-- The paper's local replacement bound on the literal decorated
cube for any algebraic ground state. No frustration-free or
translation-invariance hypothesis is imposed. -/
theorem ground_cube_energy_le_crossings (d N : ℕ) (ω : AKLTAlgebraicState d)
    (hG : IsAlgebraicGroundState d ω) :
    0≤cubeEnergy d N ω ∧ cubeEnergy d N ω ≤ (Nat.card (Crossing (cube d N) (8*(d+1))):ℝ) := by
  obtain ⟨ψ,hψ,hu⟩ := cube_physical_kernel_unit d N
  have hlo := insideHamiltonian_energy_nonneg ω (CubeSites d N)
  have hhi := algebraicGroundState_inside_energy_bound ω hG (CubeSites d N) ψ hψ hu
  rw [cube_insideHamiltonian] at hlo hhi
  refine ⟨hlo,?_⟩
  change cubeEnergy d N ω ≤ _
  exact hhi.trans (by rw [Nat.card_eq_fintype_card])

/-- The internal energy per physical site tends to zero for every
algebraic ground state, even when the state itself is not invariant. -/
theorem ground_cube_energy_density_zero (d : ℕ) (ω : AKLTAlgebraicState d)
    (hG : IsAlgebraicGroundState d ω) :
    Tendsto (fun N : ℕ => cubeEnergy d N ω / ((CubeSites d N).card:ℝ))
      atTop (𝓝 0) := by
  apply squeeze_zero (fun N => div_nonneg (ground_cube_energy_le_crossings d N ω hG).1 (by positivity)) _ (cube_crossing_proportion d (8*(d+1)))
  intro N
  exact div_le_div_of_nonneg_right (ground_cube_energy_le_crossings d N ω hG).2 (by positivity)

#print axioms cube_physical_kernel_unit
#print axioms ground_cube_energy_le_crossings
#print axioms ground_cube_energy_density_zero

end AKLT.CoarseRegion
