import NT.GeometryAndTopology.Quasifuchsian.Homology

namespace FGProduct

open Set Topology CategoryTheory Limits ContinuousMap

noncomputable section

/-- The usual closed-orbit presentation of the analytic GIT quotient.
Its continuous section into the orbit space comes from Kempf–Ness.
An ordinary quasifuchsian representation already has closed orbit.
The specialization field states that semisimplification belongs to
the closure of the original orbit. -/
structure GITPresentation (D : RankOneInput) (Y : Type) [TopologicalSpace Y] where
  semisimplify : C(Orbit PS,Y)
  closedRepresentatives : C(Y,Orbit PS)
  quotient_section : Function.RightInverse closedRepresentatives semisimplify
  closed_in_closure : ∀ x, closedRepresentatives (semisimplify x) ∈ closure ({x} : Set (Orbit PS))
  stable_on_neighborhood : ∀ x ∈ D.neighborhood, closedRepresentatives (semisimplify x) = x

variable {D : RankOneInput} {Y : Type} [TopologicalSpace Y]
variable (C : GITPresentation D Y)

def GITPresentation.liftable : Set Y := C.closedRepresentatives ⁻¹' Liftable
def GITPresentation.neighborhood : Set Y := C.closedRepresentatives ⁻¹' D.neighborhood
def GITPresentation.base : Y := C.semisimplify D.base

theorem GITPresentation.closed_liftable_iff (x : Orbit PS) :
    C.closedRepresentatives (C.semisimplify x) ∈ Liftable ↔ x ∈ Liftable := by
  have h := C.closed_in_closure x
  constructor
  · intro hf
    by_contra hx
    have hsub : ({x} : Set (Orbit PS)) ⊆ Liftableᶜ := singleton_subset_iff.mpr hx
    have hc := (closure_minimal hsub Liftable_clopen.2.isClosed_compl) h
    exact hc hf
  · intro hx
    have hsub : ({x} : Set (Orbit PS)) ⊆ Liftable := singleton_subset_iff.mpr hx
    exact (closure_minimal hsub Liftable_clopen.1) h

theorem GITPresentation.liftable_image : C.liftable = C.semisimplify '' Liftable := by
  ext y
  constructor
  · intro hy
    exact ⟨C.closedRepresentatives y,hy,C.quotient_section y⟩
  · rintro ⟨x,hx,rfl⟩
    exact (C.closed_liftable_iff x).2 hx

theorem GITPresentation.neighborhood_image :
    C.neighborhood = C.semisimplify '' D.neighborhood := by
  ext y
  constructor
  · intro hy
    exact ⟨C.closedRepresentatives y,hy,C.quotient_section y⟩
  · rintro ⟨x,hx,rfl⟩
    change C.closedRepresentatives (C.semisimplify x) ∈ D.neighborhood
    rwa [C.stable_on_neighborhood x hx]

theorem GITPresentation.liftable_clopen : IsClopen C.liftable :=
  ⟨Liftable_clopen.1.preimage C.closedRepresentatives.continuous,
    Liftable_clopen.2.preimage C.closedRepresentatives.continuous⟩

theorem GITPresentation.liftable_connected : IsConnected C.liftable := by
  rw [C.liftable_image]
  exact (Liftable_connected D.connected_SL).image _ C.semisimplify.continuous.continuousOn

theorem GITPresentation.neighborhood_open : IsOpen C.neighborhood :=
  D.open_neighborhood.preimage C.closedRepresentatives.continuous

theorem GITPresentation.neighborhood_connected : IsConnected C.neighborhood := by
  rw [C.neighborhood_image]
  exact D.connected_neighborhood.image _ C.semisimplify.continuous.continuousOn

theorem GITPresentation.base_liftable : C.base ∈ C.liftable :=
  (C.closed_liftable_iff D.base).2 D.base_lifts

theorem GITPresentation.base_neighborhood : C.base ∈ C.neighborhood := by
  rw [C.neighborhood_image]
  exact mem_image_of_mem _ D.base_in

/-- Under the categorical reading the representative used in the
discrete-faithful test is the unique closed representative in each
factor. The product character space is the product of these quotients. -/
def GITPresentation.dfPairs : Set (Y × Y) :=
  {p | pairClass (C.closedRepresentatives p.1,C.closedRepresentatives p.2) ∈ DFOrbit (PS × PS)}

def GITPresentation.quasi : Set (Y × Y) :=
  interior (connectedComponentIn C.dfPairs (C.base,C.base))

theorem GITPresentation.rect_discrete :
    C.neighborhood ×ˢ C.liftable ⊆ C.dfPairs := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  exact pairClass_DF (D.discrete_neighborhood hx) _

theorem GITPresentation.slice_in_quasi {x : Y} (hx : x ∈ C.liftable) :
    (C.base,x) ∈ C.quasi := by
  let W := C.neighborhood ×ˢ C.liftable
  have ho : IsOpen W := C.neighborhood_open.prod C.liftable_clopen.2
  have hc : IsConnected W := C.neighborhood_connected.prod C.liftable_connected
  have hb : (C.base,C.base) ∈ W := ⟨C.base_neighborhood,C.base_liftable⟩
  exact mem_interior.mpr ⟨W,hc.isPreconnected.subset_connectedComponentIn hb C.rect_discrete,ho,
    ⟨C.base_neighborhood,hx⟩⟩

theorem GITPresentation.quasi_second {p : Y × Y} (hp : p∈C.quasi) : p.2 ∈ C.liftable := by
  let W := connectedComponentIn C.dfPairs (C.base,C.base)
  have hW : IsPreconnected W := isPreconnected_connectedComponentIn
  have hb : (C.base,C.base) ∈ W :=
    mem_connectedComponentIn (C.rect_discrete ⟨C.base_neighborhood,C.base_liftable⟩)
  have hsub := hW.subset_isClopen
    (C.liftable_clopen.preimage (continuous_snd : Continuous (Prod.snd : Y × Y → Y)))
    ⟨(C.base,C.base),hb,C.base_liftable⟩
  exact hsub (interior_subset hp)

def GITPresentation.retract : FGProduct.Retract C.liftable C.quasi where
  inclusion :=
    ⟨fun x => ⟨(C.base,x.val),C.slice_in_quasi x.property⟩,
      (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩
  projection :=
    ⟨fun p => ⟨p.val.2,C.quasi_second p.property⟩,
      (continuous_snd.comp continuous_subtype_val).subtype_mk _⟩
  leftInverse _ := rfl

theorem not_Fock_Goncharov_7_14_GIT (C : GITPresentation D Y) {Core L R : Type}
    [TopologicalSpace Core] [TopologicalSpace L] [TopologicalSpace R]
    (hCore : Core ≃ₕ C.liftable) {n : ℕ} (hn : 0<n)
    (h : ¬ IsZero (HSpace n Core)) (P : PositiveCoordinates L R) :
    ¬ Nonempty (C.quasi ≃ₜ (L × R)) := by
  rintro ⟨e⟩
  haveI := P.contractible
  haveI := e.contractibleSpace
  have he : IsZero (HSpace n C.quasi) := homology_zero_of_contractible _ hn
  exact h ((C.retract.homology_zero n he).of_iso (homologyIso n hCore))

#print axioms not_Fock_Goncharov_7_14_GIT

end
end FGProduct
