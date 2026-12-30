/- Frozen reference for family 021. Keep separate from the candidate import graph. -/
import NT.GeometryAndTopology.ClosedBasis.Symmetry

open Finset Set Filter Topology
open scoped Classical

namespace FGBasis

noncomputable section

variable {C T V : Type} [DecidableEq C] [TopologicalSpace T] [CommRing V] [Algebra ℂ V]
variable {D : ClosedGeometry C T V}

def CutModel.row {l : Pinch D.compatible} (B : CutModel D l) (f : V) : Option B.Target :=
  if h : f ∈ D.O l then some (B.restrict ⟨f,h⟩) else none

theorem CutModel.row_shift {l : Pinch D.compatible} (B : CutModel D l) (c : ℂ) (f : V) :
    B.row (D.shift c f) = B.row f := by
  by_cases h : f ∈ D.O l
  · simp only [row,dif_pos h,dif_pos ((D.shift_mem_iff l B c f).2 h)]
    congr 1
    exact D.shift_restriction l B c ⟨f,h⟩
  · have hh : D.shift c f ∉ D.O l := fun hx => h ((D.shift_mem_iff l B c f).1 hx)
    simp [row,h,hh]

theorem ClosedGeometry.shift_map_limit (D : ClosedGeometry C T V)
    (l : Pinch D.compatible) (R : CutModel D l) (c : ℂ) :
    (D.O l).toSubmodule.map (D.shift c).toLinearMap = (D.O l).toSubmodule := by
  ext x
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact (D.shift_mem_iff l R c a).2 ha
  · intro hx
    let z := (D.shift c).symm x
    have he : D.shift c z = x := (D.shift c).apply_symm_apply _
    have hz : z ∈ D.O l := (D.shift_mem_iff l R c z).1 (he.symm ▸ hx)
    exact ⟨z,hz,he⟩

def CutRowsAreBasis {I W : Type*} [AddCommGroup W] [Module ℂ W]
    (r : I → Option W) : Prop :=
  let v : I → W := fun i => (r i).getD 0
  let kept := fun i : {i : I // v i ≠ 0} => v i.val
  LinearIndependent ℂ kept ∧ Submodule.span ℂ (Set.range kept) = ⊤

/-- The prescribed cut-space basis and labeled diagram are fixed data.
The optional row type accommodates killed labels without identifying
them with an arbitrary nonzero cut label. -/
structure BoundaryData (D : ClosedGeometry C T V) where
  cut : ∀ l : Pinch D.compatible, CutModel D l
  expected : ∀ l : Pinch D.compatible, Label D.compatible → Option (cut l).Target
  symmetries : Set (Symmetry D)

/-- Conditions (i) and (ii), surjectivity, and the labeled commuting
diagram, with any specified mapping-class symmetries. -/
def BoundaryData.Accepts (B : BoundaryData D) (b : Module.Basis (Label D.compatible) ℂ V) : Prop :=
  (∀ S ∈ B.symmetries, ∀ i, S.action (b i) = b (S.label i)) ∧
    ∀ l : Pinch D.compatible,
      Function.Surjective (B.cut l).restrict ∧
      Submodule.span ℂ (b '' {i | b i ∈ D.O l}) = (D.O l).toSubmodule ∧
      CutRowsAreBasis (fun i => (B.cut l).row (b i)) ∧
      ∀ i, Away l i → b i ∈ D.O l ∧ (B.cut l).row (b i) = B.expected l i

theorem BoundaryData.accepts_shift (B : BoundaryData D)
    (b : Module.Basis (Label D.compatible) ℂ V) (hb : B.Accepts b) (c : ℂ) :
    B.Accepts (b.map (D.shift c)) := by
  refine ⟨?_,?_⟩
  · intro S hS i
    change S.action (D.shift c (b i)) = D.shift c (b (S.label i))
    rw [← S.shift_commutes,hb.1 S hS i]
  · intro l
    obtain ⟨hs,hspan,hrows,hlabs⟩ := hb.2 l
    have hset : (b.map (D.shift c)) '' {i | (b.map (D.shift c)) i ∈ D.O l} =
        (D.shift c) '' (b '' {i | b i ∈ D.O l}) := by
      ext z
      constructor
      · rintro ⟨i,hi,rfl⟩
        exact ⟨b i,⟨i,(D.shift_mem_iff l (B.cut l) c _).1 hi,rfl⟩,rfl⟩
      · rintro ⟨y,⟨i,hi,rfl⟩,rfl⟩
        exact ⟨i,(D.shift_mem_iff l (B.cut l) c _).2 hi,rfl⟩
    have himg : Submodule.span ℂ ((b.map (D.shift c)) '' {i | (b.map (D.shift c)) i ∈ D.O l}) =
        (D.O l).toSubmodule := by
      rw [hset]
      change Submodule.span ℂ ((D.shift c).toLinearMap '' (b '' {i | b i ∈ D.O l})) = _
      rw [← Submodule.map_span,hspan,D.shift_map_limit l (B.cut l)]
    have hrow : (fun i => (B.cut l).row ((b.map (D.shift c)) i)) =
        (fun i => (B.cut l).row (b i)) := funext fun i => (B.cut l).row_shift c (b i)
    refine ⟨hs,himg,hrow.symm ▸ hrows,?_⟩
    intro i hi
    have h := hlabs i hi
    exact ⟨(D.shift_mem_iff l (B.cut l) c _).2 h.1,
      ((B.cut l).row_shift c _).trans h.2⟩

theorem shift_basis_differs (b : Module.Basis (Label D.compatible) ℂ V) :
    b.map (D.shift 1) ≠ b := by
  intro h
  have he : (D.shift 1).toLinearMap = LinearMap.id := by
    apply b.ext
    intro i
    exact congrArg (fun a : Module.Basis (Label D.compatible) ℂ V => a i) h
  apply D.shift_one_not_id
  ext x
  exact LinearMap.congr_fun he x

/-- For every solution of the exact boundary prescriptions there is a
distinct equivariant solution with the same labeled cut data. -/
theorem another_closed_basis (B : BoundaryData D) (b : Module.Basis (Label D.compatible) ℂ V)
    (h : B.Accepts b) : ∃ b' : Module.Basis (Label D.compatible) ℂ V,
      b' ≠ b ∧ B.Accepts b' :=
  ⟨b.map (D.shift 1), shift_basis_differs b, B.accepts_shift b h 1⟩

theorem closed_basis_not_uniquely_determined (B : BoundaryData D) :
    ¬ ∃! b : Module.Basis (Label D.compatible) ℂ V, B.Accepts b := by
  rintro ⟨b,hb,hunique⟩
  obtain ⟨b',hne,hb'⟩ := another_closed_basis B b hb
  exact hne (hunique b' hb')

#print axioms another_closed_basis
#print axioms closed_basis_not_uniquely_determined

end
end FGBasis
