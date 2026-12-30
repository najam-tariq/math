import NT.Geometry.VisualDensity.Model
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvarianceTopCat

open Set Topology AlgebraicTopology CategoryTheory Limits ContinuousMap

namespace GromovVisual
noncomputable section

abbrev ProjectiveClosure (S : Set Vec) := ↥(compact S)

abbrev OneCircle := ↥(Metric.sphere (0 : ℂ) 1)

def IsParametrization {K : Set (Fin 3 → ℝ)} (f : C(OneCircle,↥K))
    (I : Set Vec) : Prop :=
  Function.Injective f ∧ (Subtype.val ∘ f) '' (univ : Set OneCircle) = foot3 '' I

/-- Continuous parametrizations of the three actual ideal circles
in the projective closure. The disk and two annuli supply the
homotopies. All classes below are pushed into this same closure. -/
structure SpanningCharts (b L : ℝ) where
  core : C(OneCircle,ProjectiveClosure (W b L))
  left : C(OneCircle,ProjectiveClosure (W b L))
  right : C(OneCircle,ProjectiveClosure (W b L))
  coreParam : IsParametrization core (idealCircle (N 0))
  leftParam : IsParametrization left (idealCircle (N (-(2*a b))))
  rightParam : IsParametrization right (idealCircle (J (E L) (N (-(2*a b)))))
  diskPoint : ProjectiveClosure (W b L)
  disk : core.Homotopic (ContinuousMap.const OneCircle diskPoint)
  annulus₁ : left.Homotopic core
  annulus₂ : right.Homotopic core

def hMap {K Z : Type} [TopologicalSpace K] [TopologicalSpace Z]
    (F : TopCat.{0} ⥤ ModuleCat.{0} ℤ) (f : C(K,Z)) := F.map (TopCat.ofHom f)

def HomotopyInvariant (F : TopCat.{0} ⥤ ModuleCat.{0} ℤ) : Prop :=
  ∀ {K Z : Type} [TopologicalSpace K] [TopologicalSpace Z] {f g : C(K,Z)},
    f.Homotopic g → hMap F f = hMap F g

theorem SpanningCharts.maps_zero {b L : ℝ} (D : SpanningCharts b L)
    (F : TopCat.{0} ⥤ ModuleCat.{0} ℤ) (hF : HomotopyInvariant F)
    (hz : IsZero (F.obj (TopCat.of Unit))) :
    hMap F D.core = 0 ∧ hMap F D.left = 0 ∧ hMap F D.right = 0 := by
  have h : hMap F D.core = 0 := by
    rw [hF D.disk]
    let x : C(OneCircle, Unit) := ContinuousMap.const _ ()
    let y : C(Unit, ProjectiveClosure (W b L)) := ContinuousMap.const _ D.diskPoint
    have hxy : TopCat.ofHom x ≫ TopCat.ofHom y =
        TopCat.ofHom (ContinuousMap.const OneCircle D.diskPoint) := by ext; rfl
    unfold hMap
    rw [← hxy,F.map_comp,hz.eq_of_tgt (F.map (TopCat.ofHom x)) 0,Limits.zero_comp]
  exact ⟨h,(hF D.annulus₁).trans h,(hF D.annulus₂).trans h⟩

/-- For any choices of the three oriented classes, their sum in
the projective closure vanishes, independently of their signs.
The proof applies to the source's homotopy invariant spectral
homology as well as ordinary integral singular homology. -/
theorem SpanningCharts.fundamental_sum_zero {b L : ℝ} (D : SpanningCharts b L)
    (F : TopCat.{0} ⥤ ModuleCat.{0} ℤ) (hF : HomotopyInvariant F)
    (hz : IsZero (F.obj (TopCat.of Unit))) (p q r : F.obj (TopCat.of OneCircle)) :
    hMap F D.core p + hMap F D.left q + hMap F D.right r = 0 := by
  obtain ⟨h0,h1,h2⟩ := D.maps_zero F hF hz
  simp [h0,h1,h2]

abbrev ordinaryH1 : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)

theorem ordinary_invariant : HomotopyInvariant ordinaryH1 := by
  intro K Z _ _ f g h
  obtain ⟨H⟩ := h
  let H' : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) := H
  exact H'.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℤ ℤ) 1

theorem SpanningCharts.singular_sum_zero {b L : ℝ} (D : SpanningCharts b L)
    (p q r : ordinaryH1.obj (TopCat.of OneCircle)) :
    hMap ordinaryH1 D.core p + hMap ordinaryH1 D.left q + hMap ordinaryH1 D.right r = 0 :=
  D.fundamental_sum_zero ordinaryH1 ordinary_invariant
    (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat ℤ) 1
      (ModuleCat.of ℤ ℤ) (TopCat.of Unit) one_ne_zero) p q r

#print axioms SpanningCharts.fundamental_sum_zero
#print axioms SpanningCharts.singular_sum_zero

end
end GromovVisual
