/- Frozen reference for family 042. Keep separate from the candidate import graph. -/
import NT.DiscreteGeometry.MixedPackings.AperiodicSuspension
import NT.DiscreteGeometry.MixedPackings.DecayingSuspendedRigidity
import NT.DiscreteGeometry.MixedPackings.DecayingAffineVelocity
import NT.DiscreteGeometry.MixedPackings.EquilibriumStress
import NT.DiscreteGeometry.MixedPackings.DecayingVelocity
import NT.DiscreteGeometry.MixedPackings.ErgodicSuspendedResult
import NT.DiscreteGeometry.MixedPackings.PeriodicSphereIsolation
import NT.DiscreteGeometry.MixedPackings.PhysicalMotions
import NT.DiscreteGeometry.MixedPackings.SlabRigidity

open Set Filter Real Matrix MeasureTheory ProbabilityTheory
open scoped Topology Matrix Matrix.Norms.Elementwise ENNReal ProbabilityTheory

namespace TSStack
noncomputable section

/-- Normalizing the checked variance by volume scale makes it diverge;
the result concerns this saturated packing law, without imposing
global strict jamming on its aperiodic members. -/
theorem suspended_normalized_variance_tendsto_top :
    Tendsto (fun R : ℝ => Var[suspendedBallCount R;suspensionLaw]/R^4) atTop atTop := by
  obtain ⟨_,_,_,c,hc,hV⟩ := ergodic_stationary_saturated_ball_count_lower
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (16*Stacking.maxHeight),eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (b/c)] with R hR hOne hB
  have hR0 : 0 < R := zero_lt_one.trans_le hOne
  have hB' := (div_le_iff₀ hc).mp hB
  have hPow : R ≤ R^3 := by
    have hR2 : 1 ≤ R^2 := by
      simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hOne 2
    calc
      R = R*1 := (mul_one R).symm
      _ ≤ R*R^2 := mul_le_mul_of_nonneg_left hR2 hR0.le
      _ = _ := by ring
  calc
    b ≤ c*R := by simpa only [mul_comm] using hB'
    _ ≤ c*R^3 := mul_le_mul_of_nonneg_left hPow hc.le
    _ ≤ _ := (le_div_iff₀ (pow_pos hR0 4)).mpr (by
      rw [mul_assoc,← pow_add]
      exact hV R hR)

/-- The supported claims of the four-dimensional stack dossier, with
periodic, fixed finite support, spatial decay, and arbitrary bounded
relaxation kept as separate quantified models. -/
structure VerifiedStackResults : Prop where
  saturation : ∀ S : Stacking,
    S.euclideanCenters.Pairwise (fun p q => sqrt 2 ≤ dist p q) ∧
    ∀ p : EuclideanSpace ℝ (Fin 4), ∃ q∈S.euclideanCenters, dist p q < sqrt 2
  equilibrium_stress : ∀ (S : Stacking) (i : ℤ) (w : ℝ), 0<w →
    0<w ∧ 0<(S.mark i).upwardWeight ∧ 0<(S.mark (i-1)).upwardWeight ∧
    layerContactForce w + (S.mark i).upwardForce - (S.mark (i-1)).upwardForce = 0
  finite_motions : ∀ (S : Stacking) (U : Finset Index) (T : ℝ)
    (γ : ℝ → Displacements U),
    ContinuousOn γ (Icc 0 T) → γ 0 = 0 →
    (∀ t ∈ Icc 0 T, S.FeasibleDisplacement (γ t)) → ∀ t ∈ Icc 0 T, γ t=0
  finite_affine : ∀ (S : Stacking) (k : ℤ), S.mark k=Gap.ortho → ∀ U : Finset Index,
    ∃ η>0, ∀ (F : Mat4) (v : Displacements U),
      ‖(F-1,v)‖<η → |F.det|≤1 →
      S.affinePackingFeasible F (finiteBasisDisplacement U v) → Fᵀ*F=1 ∧ v=0
  affine_spatial_decay : ∃ η>0, ∀ᵐ x ∂suspensionLaw, ∀ (F : Mat4) (u : LayerIndex→Point),
    ‖F-1‖<η → |F.det|≤1 →
    (∀ ε>0, ∃ R : ℝ, ∀ q : LayerIndex,
      toEuclidean ((ambientStack x).basisCenter q) ∉ Metric.ball 0 R → ‖u q‖<ε) →
    (ambientStack x).affinePackingFeasible F u → Fᵀ*F=1
  decaying_affine_velocity : ∀ (S : Stacking) (k : ℤ), S.mark k=Gap.ortho →
    ∀ (A : Mat4) (u : LayerIndex → Point), trace4 A ≤ 0 →
    Tendsto u cofinite (𝓝 0) → S.affineContactVelocityFeasible A u → Aᵀ = -A ∧ u=0
  decaying_velocity : ∀ (S : Stacking) (v : Index→Point),
    Tendsto v cofinite (𝓝 0) → S.ContactFeasible v → v=0
  decaying_vertical : ∀ (S : Stacking) (k : ℤ), S.mark k=Gap.ortho →
    ∃ η>0, ∀ (F : Mat4) (f : LayerIndex→ℝ), ‖F-1‖<η → |F.det|≤1 →
      Tendsto f cofinite (𝓝 0) → (∀ p, |f p|≤1/2) →
      S.affinePackingFeasible F (fun p => linear4 F (0,f p)) → Fᵀ*F=1 ∧ f=0
  periodic_supercells : ∀ (S : Stacking) (m : ℕ),
    0 < m → Function.Periodic S.mark (m:ℤ) → ∀ (L : AddSubgroup LayerIndex),
    L ≤ wordPeriodLattice m → ∀ [L.IsFiniteRelIndex (wordPeriodLattice m)],
    ∃ η>0, ∀ A : Mat4, ∀ v : (LayerIndex ⧸ L) → Point,
      ‖A‖<η → (∀ q, ‖v q‖<η) → |(1+A).det|≤1 →
      S.physicalPackingFeasible L A v →
      (1+A)ᵀ*(1+A)=1 ∧ ∃ t : Point, ∀ q, v q=t
  affine_ended_slabs : ∀ (S : Stacking) (i : ℤ) (m : ℕ), 0 < m →
    ∀ (H : AddSubgroup Z3) [H.FiniteIndex],
    ∃ η > 0, ∀ (F : Mat4) (u : LayerIndex → Point),
      ‖F-1‖ < η → |F.det|≤1 →
      (∀ p : LayerIndex, p.2∈Icc i (i+(m:ℤ)) → ‖u p‖<η) →
      (∀ a ∈ H, ∀ p : LayerIndex, p.2∈Icc i (i+(m:ℤ)) → u (p+(a,0))=u p) →
      (∀ z : Z3, u (z,i)=0) → (∀ z : Z3, u (z,i+(m:ℤ))=0) →
      S.slabPackingFeasible i m F u →
      Fᵀ*F=1 ∧ ∀ p : LayerIndex, p.2∈Icc i (i+(m:ℤ)) → u p=0
  stationarity : ∀ (t : ℝ) (a : R3) (F : Packing4 → ℝ≥0∞),
    (∫⁻ x, F (translatePacking4 t a (suspendedPacking x)) ∂suspensionLaw) =
      ∫⁻ x, F (suspendedPacking x) ∂suspensionLaw
  ergodicity : ∀ D : Set Packing4, MeasurableSet (suspendedPacking ⁻¹' D) →
    (∀ (t : ℝ) (a : R3) (s : Packing4), translatePacking4 t a s∈D ↔ s∈D) →
    suspensionLaw (suspendedPacking ⁻¹' D)=0 ∨ suspensionLaw (suspendedPacking ⁻¹' D)=1
  vertical_aperiodicity : ∀ᵐ x ∂suspensionLaw,
    (∀ (a : R3) (v : ℝ), translatePacking4 v a (suspendedPacking x) = suspendedPacking x → v=0) ∧
    (∀ i : ℤ, ∃ j > i, (ambientStack x).mark j=Gap.ortho) ∧
    (∀ i : ℤ, ∃ j < i, (ambientStack x).mark j=Gap.ortho)
  variance_power : ∃ c>0, ∀ R : ℝ, 16*Stacking.maxHeight ≤ R →
    c*R^7 ≤ Var[suspendedBallCount R;suspensionLaw]
  normalized_variance : Tendsto (fun R : ℝ => Var[suspendedBallCount R;suspensionLaw]/R^4) atTop atTop
  bounded_gap_motion : ∀ (S : Stacking) (k : ℤ) (ε : ℝ), 0<ε → S.BoundedGapMotion k ε

/-- Complete certificate for the supported result and the obstruction
in the stated bounded-displacement model. It has no premise or
conclusion about full strict jamming of an infinite aperiodic packing. -/
theorem verified_stack_results : VerifiedStackResults := by
  obtain ⟨_,hStat,hErg,hVar⟩ := ergodic_stationary_saturated_ball_count_lower
  exact {
    saturation := Stacking.strictly_saturated_packing
    equilibrium_stress := Stacking.contact_stress_equilibrium
    finite_motions := fun S U _ γ => S.finite_support_motion_constant U γ
    finite_affine := fun S _ => S.finite_affine_isolation
    affine_spatial_decay := suspension_ae_affine_isometry_of_spatial_decay
    decaying_affine_velocity := fun S _ => S.affine_velocity_rigid_of_vanishing
    decaying_velocity := Stacking.cofinite_velocity_rigid
    decaying_vertical := fun S _ => S.affine_pure_vertical_rigid_of_cofinite
    periodic_supercells := Stacking.periodicWord_hardSphere_isolation
    affine_ended_slabs := Stacking.affineEnded_slab_isolation
    stationarity := hStat
    ergodicity := hErg
    vertical_aperiodicity := suspension_ae_vertical_aperiodicity
    variance_power := hVar
    normalized_variance := suspended_normalized_variance_tendsto_top
    bounded_gap_motion := fun S k _ => S.arbitrarily_small_bounded_gap_motion k }

#print axioms suspended_normalized_variance_tendsto_top
#print axioms verified_stack_results

end
end TSStack
