import NT.QuantumInformation.LocalRanks.SpecialUnitaryKilling

open Matrix
open scoped Matrix ComplexConjugate

namespace SeparableVolume
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J]
local notation "M" => Matrix J J ℂ
local notation "S" => specialUnitaryAlgebra J

/-- The real Hilbert–Schmidt pairing on the real special-unitary algebra. -/
def specialUnitaryPair (X Y : S) : ℝ := (((X : M)ᴴ * (Y : M)).trace).re

@[simp] theorem specialUnitaryPair_self (X : S) : specialUnitaryPair X X = hs (X : M)^2 :=
  trace_adjoint_mul_re _

theorem specialUnitaryAd_antisym (X Y : S) : specialUnitaryAd X Y = -specialUnitaryAd Y X := by
  apply Subtype.ext
  simp only [specialUnitaryAd_apply, Submodule.coe_neg]
  abel

private theorem ad_commutator (X Y : S) :
    specialUnitaryAd X ∘ₗ specialUnitaryAd Y - specialUnitaryAd Y ∘ₗ specialUnitaryAd X =
      specialUnitaryAd (specialUnitaryAd X Y) := by
  ext Z : 1
  apply Subtype.ext
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, Submodule.coe_sub, specialUnitaryAd_apply]
  noncomm_ring

/-- Commutators by skew-Hermitian directions are skew for the exact
metric pairing. This is the metric compatibility identity in a left-invariant frame. -/
theorem specialUnitary_ad_pair (X Y Z : S) :
    specialUnitaryPair (specialUnitaryAd X Y) Z + specialUnitaryPair Y (specialUnitaryAd X Z) = 0 := by
  have hX := ((mem_specialUnitaryAlgebra (X : M)).mp X.2).1
  unfold specialUnitaryPair
  simp only [specialUnitaryAd_apply, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    hX, Matrix.mul_neg, Matrix.neg_mul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.trace_sub, Matrix.trace_neg, Complex.sub_re, Complex.neg_re]
  rw [Matrix.mul_assoc (Y : M)ᴴ (X : M) (Z : M),
    Matrix.mul_assoc (X : M) (Y : M)ᴴ (Z : M),
    Matrix.trace_mul_comm (X : M) ((Y : M)ᴴ * (Z : M)),
    Matrix.mul_assoc (Y : M)ᴴ (Z : M) (X : M)]
  ring

/-- In a left-invariant frame with a bi-invariant metric, these are the
connection coefficients, written as real linear operators. -/
def specialUnitaryConnection (X : S) : S →ₗ[ℝ] S := (1 / 2 : ℝ) • specialUnitaryAd X

/-- The connection coefficients have zero torsion. -/
theorem specialUnitary_connection_torsion (X Y : S) :
    specialUnitaryConnection X Y - specialUnitaryConnection Y X = specialUnitaryAd X Y := by
  simp only [specialUnitaryConnection, LinearMap.smul_apply]
  rw [specialUnitaryAd_antisym Y X, smul_neg]
  module

/-- The curvature operator computed from the connection coefficients on
constant frame fields. This is an algebraic calculation on the tangent algebra. -/
def specialUnitaryFrameCurvature (X Y : S) : S →ₗ[ℝ] S :=
  specialUnitaryConnection X ∘ₗ specialUnitaryConnection Y -
    specialUnitaryConnection Y ∘ₗ specialUnitaryConnection X -
    specialUnitaryConnection (specialUnitaryAd X Y)

theorem specialUnitary_frame_curvature (X Y : S) :
    specialUnitaryFrameCurvature X Y = -(1 / 4 : ℝ) • specialUnitaryAd (specialUnitaryAd X Y) := by
  unfold specialUnitaryFrameCurvature specialUnitaryConnection
  have hcomp (F G : S →ₗ[ℝ] S) : ((1 / 2 : ℝ) • F) ∘ₗ ((1 / 2 : ℝ) • G) =
      (1 / 4 : ℝ) • (F ∘ₗ G) := by
    ext Z : 1
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul]
    norm_num
  rw [hcomp, hcomp]
  calc
    _ = (1 / 4 : ℝ) • (specialUnitaryAd X ∘ₗ specialUnitaryAd Y -
        specialUnitaryAd Y ∘ₗ specialUnitaryAd X) - (1 / 2 : ℝ) • specialUnitaryAd (specialUnitaryAd X Y) := by
      exact congrArg (fun L : S →ₗ[ℝ] S => L - (1 / 2 : ℝ) • specialUnitaryAd (specialUnitaryAd X Y))
        (smul_sub (1 / 4 : ℝ) (specialUnitaryAd X ∘ₗ specialUnitaryAd Y)
          (specialUnitaryAd Y ∘ₗ specialUnitaryAd X)).symm
    _ = _ := by rw [ad_commutator]; module

/-- The frame curvature contracted against its second and third slots.
The resulting operator in the first slot is a negative quarter ad-square. -/
theorem specialUnitary_frame_curvature_contraction (X Y : S) :
    specialUnitaryFrameCurvature Y X X =
      -(1 / 4 : ℝ) • (specialUnitaryAd X ∘ₗ specialUnitaryAd X) Y := by
  rw [specialUnitary_frame_curvature, LinearMap.smul_apply, specialUnitaryAd_antisym (specialUnitaryAd Y X) X,
    specialUnitaryAd_antisym Y X, map_neg, neg_neg, LinearMap.comp_apply]

/-- The Ricci contraction of the curvature in the bi-invariant frame,
with the same Hilbert–Schmidt normalization used for the Haar-law probes. -/
theorem specialUnitary_frame_ricci (X : S) :
    LinearMap.trace ℝ S (-(1 / 4 : ℝ) • (specialUnitaryAd X ∘ₗ specialUnitaryAd X)) =
      ((Fintype.card J : ℝ) / 2) * specialUnitaryPair X X := by
  rw [map_smul, smul_eq_mul, specialUnitaryPair_self, specialUnitary_neg_quarter_killing]

#print axioms specialUnitary_ad_pair
#print axioms specialUnitary_connection_torsion
#print axioms specialUnitary_frame_curvature_contraction
#print axioms specialUnitary_frame_ricci

end
end SeparableVolume
