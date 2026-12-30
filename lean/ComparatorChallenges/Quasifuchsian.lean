/- Frozen reference for family 018. Keep separate from the candidate import graph. -/
import NT.GeometryAndTopology.Quasifuchsian.Retraction
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvarianceTopCat
import Mathlib.Analysis.Convex.Contractible

namespace FGProduct
open Set Topology AlgebraicTopology CategoryTheory Limits ContinuousMap

noncomputable section

abbrev Hfun (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℚ :=
  (singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)

abbrev HSpace (n : ℕ) (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℚ :=
  (Hfun n).obj (TopCat.of X)

theorem homology_map_eq_of_homotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X,Y)} (h : ContinuousMap.Homotopic f g) (n : ℕ) :
    (Hfun n).map (TopCat.ofHom f) = (Hfun n).map (TopCat.ofHom g) := by
  obtain ⟨H⟩ := h
  let H' : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) := H
  exact H'.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℚ ℚ) n

theorem homology_homotopy_inverse {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (e : X ≃ₕ Y) :
    (Hfun n).map (TopCat.ofHom e.toFun) ≫ (Hfun n).map (TopCat.ofHom e.invFun) =
      𝟙 (HSpace n X) := by
  rw [← (Hfun n).map_comp]
  exact (homology_map_eq_of_homotopy e.left_inv n).trans ((Hfun n).map_id _)

def homologyIso {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (e : X ≃ₕ Y) : HSpace n X ≅ HSpace n Y where
  hom := (Hfun n).map (TopCat.ofHom e.toFun)
  inv := (Hfun n).map (TopCat.ofHom e.invFun)
  hom_inv_id := homology_homotopy_inverse n e
  inv_hom_id := homology_homotopy_inverse n e.symm

theorem homology_zero_of_contractible (X : Type) [TopologicalSpace X] [ContractibleSpace X]
    {n : ℕ} (hn : 0<n) : IsZero (HSpace n X) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  have h : IsZero (HSpace n Unit) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat ℚ) n
      (ModuleCat.of ℚ ℚ) (TopCat.of Unit) hn.ne'
  exact h.of_iso (homologyIso n e)

theorem Retract.homology_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (R : FGProduct.Retract X Y) (n : ℕ) (h : IsZero (HSpace n Y)) :
    IsZero (HSpace n X) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  let f : TopCat.of X ⟶ TopCat.of Y := TopCat.ofHom R.inclusion
  let g : TopCat.of Y ⟶ TopCat.of X := TopCat.ofHom R.projection
  have hfg : f ≫ g = 𝟙 _ := by
    ext x
    exact R.leftInverse x
  have hF : (Hfun n).map f ≫ (Hfun n).map g = 𝟙 _ := by rw [← (Hfun n).map_comp,hfg,(Hfun n).map_id]
  rw [← hF, h.eq_of_tgt ((Hfun n).map f) 0, Limits.zero_comp]

/-- In the ordinary conjugacy orbit quotient, the Kempf–Ness compact
orbit quotient supplies a section of the categorical quotient. The
analytic GIT variety is not identified with the entire orbit space. -/
structure KNComparison (X K Y : Type) [TopologicalSpace X] [TopologicalSpace K]
    [TopologicalSpace Y] where
  toOrbit : C(K,X)
  toCharacter : C(X,Y)
  homeo : K ≃ₜ Y
  agrees : ∀ x : K, toCharacter (toOrbit x) = homeo x

def KNComparison.retract {X K Y : Type} [TopologicalSpace X] [TopologicalSpace K]
    [TopologicalSpace Y] (D : KNComparison X K Y) : FGProduct.Retract Y X where
  inclusion := D.toOrbit.comp ⟨D.homeo.symm,D.homeo.symm.continuous⟩
  projection := D.toCharacter
  leftInverse y := by
    change D.toCharacter (D.toOrbit (D.homeo.symm y)) = y
    rw [D.agrees,D.homeo.apply_symm_apply]

/-- The nonzero top rational homology of the positive-dimensional
compact nilpotent core survives both retractions and the homotopy
equivalence supplied by nonabelian Hodge theory. -/
theorem RankOneInput.nonzero_homology (D : RankOneInput) {K Y Core : Type}
    [TopologicalSpace K] [TopologicalSpace Y] [TopologicalSpace Core]
    (comparison : KNComparison Liftable K Y) (hCore : Core ≃ₕ Y)
    {n : ℕ} (h : ¬ IsZero (HSpace n Core)) : ¬ IsZero (HSpace n D.quasi) := by
  intro he
  have hY := (comparison.retract.trans D.retract).homology_zero n he
  exact h (hY.of_iso (homologyIso n hCore))

/-- The usual rank-one positive spaces of a genus-two surface are
Teichmüller spaces with six real coordinates. Positivity in the
product is componentwise. -/
structure PositiveCoordinates (L R : Type) [TopologicalSpace L] [TopologicalSpace R] where
  positive : L ≃ₜ ((Fin 6 → ℝ) × (Fin 6 → ℝ))
  opposite : R ≃ₜ ((Fin 6 → ℝ) × (Fin 6 → ℝ))

theorem PositiveCoordinates.contractible {L R : Type} [TopologicalSpace L] [TopologicalSpace R]
    (P : PositiveCoordinates L R) : ContractibleSpace (L × R) := by
  haveI := P.positive.contractibleSpace
  haveI := P.opposite.contractibleSpace
  infer_instance

/-- The two spaces in Eq. (7.14) cannot be homeomorphic for the
closed genus-two surface and the split adjoint product group. -/
theorem not_Fock_Goncharov_7_14 (D : RankOneInput) {K Y Core L R : Type}
    [TopologicalSpace K] [TopologicalSpace Y] [TopologicalSpace Core]
    [TopologicalSpace L] [TopologicalSpace R]
    (comparison : KNComparison Liftable K Y) (hCore : Core ≃ₕ Y)
    {n : ℕ} (hn : 0<n) (h : ¬ IsZero (HSpace n Core))
    (P : PositiveCoordinates L R) : ¬ Nonempty (D.quasi ≃ₜ (L × R)) := by
  rintro ⟨e⟩
  haveI := P.contractible
  haveI := e.contractibleSpace
  exact D.nonzero_homology comparison hCore h (homology_zero_of_contractible _ hn)

#print axioms RankOneInput.nonzero_homology
#print axioms not_Fock_Goncharov_7_14

end
end FGProduct
