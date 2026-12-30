import NT.DynamicalSystems.AutonomousAttractor.RoughGraphRegularPieces

namespace AutonomousStrange

open Set Function MeasureTheory
open scoped Topology
noncomputable section

/-- One regular piece of a piecewise differentiable surface: a C¹
parameterization on an open Euclidean set with injective differential.
No assumption that its image is closed is made. -/
structure RegularGraphPiece (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  dimension : ℕ
  domain : Set (EuclideanPatch dimension)
  open_domain : IsOpen domain
  map : EuclideanPatch dimension→E×ℝ
  smooth : ContDiffOn ℝ 1 map domain
  immersion : ∀ x∈domain, Injective (fderiv ℝ map x)

namespace RegularGraphPiece

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def image (F : RegularGraphPiece E) : Set (E×ℝ) := F.map '' F.domain

end RegularGraphPiece

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- A measurable real graph is null in the ambient product measure:
every height slice is a singleton. -/
theorem heightGraph_product_measure_zero (h : E→ℝ) (hh : Measurable h) (ν : Measure E) :
    (ν.prod (volume : Measure ℝ)) (heightGraph h)=0 := by
  have hM : MeasurableSet (heightGraph h) :=
    measurableSet_eq_fun measurable_snd (hh.comp measurable_fst)
  apply (Measure.measure_prod_null hM).2
  exact ae_of_all _ (fun x => by
    change volume {y : ℝ | y=h x}=0
    exact measure_singleton _)

/-- Every regular piece lying in a nowhere locally Lipschitz graph has
a null projection to its graph base, in any possible dimension. -/
theorem regularGraphPiece_projection_null {h : E→ℝ} (hRough : ∀ x, ¬ LipschitzNear h x)
    (F : RegularGraphPiece E) (hGraph : MapsTo F.map F.domain (heightGraph h)) :
    μ (Prod.fst '' F.image)=0 := by
  let D := EuclideanPatch F.dimension
  let g := Prod.fst ∘ F.map
  have hg : ContDiffOn ℝ 1 g F.domain := F.smooth.fst
  have hAmb : Module.finrank ℝ (E×ℝ)=Module.finrank ℝ E+1 := by
    rw [Module.finrank_prod,Module.finrank_self]
  change μ (Prod.fst '' (F.map '' F.domain))=0
  rw [image_image]
  change μ (g '' F.domain)=0
  rcases lt_trichotomy (Module.finrank ℝ D) (Module.finrank ℝ E) with hd | hd | hd
  · exact image_null_of_smaller_finrank (hg.differentiableOn (by norm_num)) hd
  · apply image_null_of_equal_finrank_rank_drop F.open_domain (hg.differentiableOn (by norm_num)) hd
    intro x hx hi
    have hS : Surjective (fderiv ℝ g x) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 hi
    exact hRough (F.map x).1
      (lipschitzNear_of_graph_patch_projection_bijective F.open_domain F.smooth hGraph hx ⟨hi,hS⟩)
  · have hEmpty : F.domain=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hi := F.immersion x hx
      have hdim : Module.finrank ℝ D≤Module.finrank ℝ (E×ℝ) :=
        LinearMap.finrank_le_finrank_of_injective (f := (fderiv ℝ F.map x).toLinearMap) hi
      have hEq : Module.finrank ℝ D=Module.finrank ℝ (E×ℝ) := by omega
      have hS : Surjective (fderiv ℝ F.map x) :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hEq).1 hi
      exact not_bijective_of_graph_patch F.open_domain F.smooth hGraph hx ⟨hi,hS⟩
    rw [hEmpty,image_empty,measure_empty]

include μ in
/-- A nonempty open part of the graph base cannot be covered by countably
many regular pieces lying in a nowhere locally Lipschitz graph. -/
theorem not_countable_cover_of_rough_graph {h : E→ℝ} (hRough : ∀ x, ¬ LipschitzNear h x)
    {O : Set E} (hO : IsOpen O) (hOn : O.Nonempty)
    (piece : ℕ→RegularGraphPiece E)
    (hGraph : ∀ n, MapsTo (piece n).map (piece n).domain (heightGraph h)) :
    ¬ (fun x => (x,h x)) '' O ⊆ ⋃ n, (piece n).image := by
  intro hCover
  have hNull (n : ℕ) : μ (Prod.fst '' (piece n).image)=0 :=
    regularGraphPiece_projection_null hRough (piece n) (hGraph n)
  have hAll : μ (⋃ n, Prod.fst '' (piece n).image)=0 :=
    measure_iUnion_null_iff.2 hNull
  have hO' : O⊆⋃ n, Prod.fst '' (piece n).image := by
    intro x hx
    have hh := hCover ⟨x,hx,rfl⟩
    obtain ⟨n,hn⟩ := mem_iUnion.1 hh
    exact mem_iUnion.2 ⟨n,⟨(x,h x),hn,rfl⟩⟩
  exact (hO.measure_pos μ hOn).ne' (measure_mono_null hO' hAll)

#print axioms heightGraph_product_measure_zero
#print axioms regularGraphPiece_projection_null
#print axioms not_countable_cover_of_rough_graph

end
end AutonomousStrange
