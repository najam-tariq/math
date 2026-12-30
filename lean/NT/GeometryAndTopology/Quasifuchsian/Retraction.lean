import NT.GeometryAndTopology.Quasifuchsian.Product
import NT.GeometryAndTopology.Quasifuchsian.Lifting

namespace FGProduct
open Set Topology

/-- A literal continuous retraction. -/
structure Retract (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] where
  inclusion : C(X,Y)
  projection : C(Y,X)
  leftInverse : Function.LeftInverse projection inclusion

namespace Retract

def trans {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (a : Retract X Y) (b : Retract Y Z) : Retract X Z where
  inclusion := b.inclusion.comp a.inclusion
  projection := a.projection.comp b.projection
  leftInverse x := by
    change a.projection (b.projection (b.inclusion (a.inclusion x))) = x
    rw [b.leftInverse,a.leftInverse]

theorem contractible {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (a : Retract X Y) [ContractibleSpace Y] : ContractibleSpace X := by
  apply (contractible_iff_id_nullhomotopic X).mpr
  have hc := (id_nullhomotopic Y).comp_left a.inclusion
  have hr := hc.comp_right a.projection
  have he : a.projection.comp ((ContinuousMap.id Y).comp a.inclusion) = ContinuousMap.id X := by
    ext x
    exact a.leftInverse x
  exact he ▸ hr

end Retract

/-- The open rank-one quasifuchsian neighborhood of a liftable
Fuchsian marking, and the connectedness of the liftable component. -/
structure RankOneInput where
  base : Orbit PS
  base_lifts : base ∈ Liftable
  neighborhood : Set (Orbit PS)
  base_in : base ∈ neighborhood
  open_neighborhood : IsOpen neighborhood
  connected_neighborhood : IsConnected neighborhood
  discrete_neighborhood : neighborhood ⊆ DFOrbit PS
  connected_SL : IsConnected (Set.univ : Set (Rep SL))

def RankOneInput.basePair (D : RankOneInput) : Orbit (PS × PS) :=
  pairClass (D.base,D.base)

/-- The orbit-quotient version of the interior in Definition 7.3. -/
def RankOneInput.quasi (D : RankOneInput) : Set (Orbit (PS × PS)) :=
  interior (connectedComponentIn (DFOrbit (PS × PS)) D.basePair)

theorem RankOneInput.base_pair_discrete (D : RankOneInput) :
    D.basePair ∈ DFOrbit (PS × PS) :=
  pairClass_DF (D.discrete_neighborhood D.base_in) _

theorem RankOneInput.first_slice_interior (D : RankOneInput) {y : Orbit PS}
    (hy : y ∈ Liftable) : pairClass (D.base,y) ∈ D.quasi := by
  let V := D.neighborhood ×ˢ Liftable
  let W := pairClass '' V
  have hV : IsOpen V := D.open_neighborhood.prod Liftable_clopen.2
  have hW : IsOpen W := (orbitProduct (G := PS) (H := PS)).symm.isOpenMap _ hV
  have hVc : IsConnected V := D.connected_neighborhood.prod (Liftable_connected D.connected_SL)
  have hWc : IsPreconnected W := hVc.isPreconnected.image _
    (orbitProduct (G := PS) (H := PS)).symm.continuous.continuousOn
  have hbase : D.basePair ∈ W := mem_image_of_mem _ ⟨D.base_in,D.base_lifts⟩
  have hsub : W ⊆ DFOrbit (PS × PS) := by
    rintro _ ⟨⟨r,s⟩,⟨hr,_⟩,rfl⟩
    exact pairClass_DF (D.discrete_neighborhood hr) s
  exact mem_interior.mpr ⟨W,hWc.subset_connectedComponentIn hbase hsub,hW,
    mem_image_of_mem _ ⟨D.base_in,hy⟩⟩

theorem RankOneInput.second_liftable (D : RankOneInput) {p : Orbit (PS × PS)}
    (h : p ∈ D.quasi) : (splitClass p).2 ∈ Liftable := by
  let f : Orbit (PS × PS) → Orbit PS := fun x => (splitClass x).2
  have hf : Continuous f :=
    continuous_snd.comp (orbitProduct (G := PS) (H := PS)).continuous
  let L := f ⁻¹' Liftable
  have hL : IsClopen L := ⟨Liftable_clopen.1.preimage hf,Liftable_clopen.2.preimage hf⟩
  have hC : IsPreconnected (connectedComponentIn (DFOrbit (PS × PS)) D.basePair) :=
    isPreconnected_connectedComponentIn
  have hbL : D.basePair ∈ L := by
    change (splitClass (pairClass (D.base,D.base))).2 ∈ Liftable
    rw [split_pairClass]
    exact D.base_lifts
  have hsub := hC.subset_isClopen hL
    ⟨D.basePair,mem_connectedComponentIn D.base_pair_discrete,hbL⟩
  exact hsub (interior_subset h)

/-- The liftable rank-one orbit component retracts from the exact
product-group quasifuchsian interior. -/
def RankOneInput.retract (D : RankOneInput) : Retract Liftable D.quasi where
  inclusion :=
    ⟨fun x => ⟨pairClass (D.base,x.val),D.first_slice_interior x.property⟩,
      ((orbitProduct (G := PS) (H := PS)).symm.continuous.comp
        (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
  projection :=
    ⟨fun x => ⟨(splitClass x.val).2,D.second_liftable x.property⟩,
      ((continuous_snd.comp (orbitProduct (G := PS) (H := PS)).continuous).comp
        continuous_subtype_val).subtype_mk _⟩
  leftInverse := by
    intro x
    apply Subtype.ext
    change (splitClass (pairClass (D.base,x.val))).2 = x.val
    rw [split_pairClass]

#print axioms RankOneInput.retract

end FGProduct
