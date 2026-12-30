import NT.MathematicalPhysics.Aklt.Geometry
import NT.MathematicalPhysics.Aklt.InducedAKLT

open Finset SimpleGraph
open scoped BigOperators Matrix

namespace AKLT.CoarseRegion

open Site FiniteTensor ManySite

variable {d r : ℕ}

/-- The selected region contains its coarse hubs and all the pieces
of exactly those chains whose two endpoint hubs are selected. -/
def Selected (U : Finset (Base d)) : Site d r → Prop
  | hub x => x ∈ U
  | node x i _ _ _ => x ∈ U ∧ x+unit i ∈ U

noncomputable def region (U : Finset (Base d)) : Finset (Site d r) := by
  classical
  exact ((U ×ˢ (univ : Finset (Cell d r))).map (cellCoordinates (d:=d) (r:=r)).symm.toEmbedding).filter
    (Selected U)

theorem mem_region (U : Finset (Base d)) (v : Site d r) :
    v∈region U ↔ Selected U v := by
  classical
  unfold region
  rw [mem_filter]
  refine ⟨And.right,fun hv => ⟨?_,hv⟩⟩
  apply mem_map.mpr
  refine ⟨cellCoordinates v,mem_product.mpr ⟨?_,mem_univ _⟩,
    (cellCoordinates (d:=d) (r:=r)).symm_apply_apply v⟩
  cases v
  · exact hv
  · exact hv.1

@[simp] theorem hub_mem_region (U : Finset (Base d)) (x : Base d) :
    hub (r:=r) x ∈ region U ↔ x∈U := mem_region U _

@[simp] theorem node_mem_region (U : Finset (Base d)) (x : Base d) (i : Axis d)
    (k : Layer r) (s : Bool) (a : PortIndex d) :
    node x i k s a ∈ region U ↔ x∈U ∧ x+unit i∈U := mem_region U _

abbrev Region (U : Finset (Base d)) (r : ℕ) := ↥(region (r:=r) U)

noncomputable def coarseNeighbor (x : Base d) (p : Bool × Axis d) : Base d :=
  if p.1 then x-unit p.2 else x+unit p.2

/-- Every selected chain site retains every neighbor, including at
its ports: an external hub reached from the chain is one of its
selected endpoints. -/
theorem node_neighbors_closed (U : Finset (Base d)) (x : Base d) (i : Axis d) (k : Layer r)
    (s : Bool) (a : PortIndex d) (h : node x i k s a ∈ region U) :
    (lattice d r).neighborSet (node x i k s a) ⊆ (↑(region (r:=r) U) : Set (Site d r)) := by
  obtain ⟨hx,ha⟩ := (node_mem_region U x i k s a).mp h
  intro w hw
  change Adj (node x i k s a) w at hw
  change w ∈ region U
  cases w with
  | hub y =>
    change hubPort y x i k s a at hw
    apply (hub_mem_region U y).mpr
    cases s
    · have he : y=x := hw.2.2
      rwa [he]
    · have he : y=x+unit i := hw.2.2
      rwa [he]
  | node y j l t b =>
    have he : x=y ∧ i=j := ⟨hw.1,hw.2.1⟩
    obtain ⟨rfl,rfl⟩ := he
    exact (node_mem_region U x i l t b).mpr ⟨hx,ha⟩

theorem hubNeighbor_mem_region (U : Finset (Base d)) (x : Base d)
    (hx : x∈U) (p : Bool × Axis d) :
    hubNeighbor (r:=r) x p ∈ region U ↔ coarseNeighbor x p ∈ U := by
  rcases p with ⟨s,i⟩
  cases s <;> simp [hubNeighbor,coarseNeighbor,hx]

/-- A selected hub has every original neighbor precisely when
all its neighboring coarse hubs were selected. -/
theorem hub_neighbors_closed_iff (U : Finset (Base d)) (x : Base d) (hx : x ∈ U) :
    (lattice d r).neighborSet (hub x) ⊆ (↑(region (r:=r) U) : Set (Site d r)) ↔
      ∀ p : Bool × Axis d, coarseNeighbor x p ∈ U := by
  constructor
  · intro h p
    apply (hubNeighbor_mem_region (r:=r) U x hx p).mp
    exact h ((hubNeighbor_spec x _).mpr ⟨p,rfl⟩)
  · intro h v hv
    obtain ⟨p,rfl⟩ := (hubNeighbor_spec x v).mp hv
    exact (hubNeighbor_mem_region (r:=r) U x hx p).mpr (h p)

noncomputable def internalBonds (U : Finset (Base d)) (r : ℕ) : Finset (Bond (Region U r)) :=
  regionBonds (lattice d r) (region U)

set_option maxHeartbeats 650000 in
theorem internalBonds_spec (U : Finset (Base d)) (e : Bond (Region U r)) :
    e∈internalBonds U r ↔ (lattice d r).Adj e.lo.val e.hi.val := by
  let T := region (r:=r) U
  let H : SimpleGraph (Region U r) := (lattice d r).induce (T : Set (Site d r))
  change e ∈ graphBonds H ↔ H.Adj e.lo e.hi
  exact mem_graphBonds H e

theorem regular_slot_bound (U : Finset (Base d)) (v : Region U r) :
    internalDegree (internalBonds U r) v ≤ 2*(d+1) := by
  letI : Finite ((lattice d r).neighborSet v.val) :=
    Nat.finite_of_card_ne_zero (by rw [degree_exact]; omega)
  exact (regionDegree_le (lattice d r) (region U) v).trans_eq (degree_exact v.val)

theorem regular_slot_of_closed (U : Finset (Base d)) (v : Region U r)
    (h : (lattice d r).neighborSet v.val ⊆ (↑(region (r:=r) U) : Set (Site d r))) :
    internalDegree (internalBonds U r) v = 2*(d+1) :=
  (regionDegree_of_closed (lattice d r) (region U) v h).trans (degree_exact v.val)

def BoundaryHub (U : Finset (Base d)) (v : Region U r) : Prop :=
  ∃ x, v.val = hub x ∧ ∃ p : Bool × Axis d, coarseNeighbor x p ∉ U

theorem not_boundary_neighbors_closed (U : Finset (Base d)) (v : Region U r)
    (h : ¬BoundaryHub U v) :
    (lattice d r).neighborSet v.val ⊆ (↑(region (r:=r) U) : Set (Site d r)) := by
  cases hv : v.val with
  | hub x =>
    have hx : x∈U := (hub_mem_region U x).mp (hv ▸ v.property)
    have hp (p : Bool × Axis d) : coarseNeighbor x p∈U := by
      by_contra hn
      exact h ⟨x,hv,p,hn⟩
    exact (hub_neighbors_closed_iff U x hx).mpr hp
  | node x i k s a =>
    exact node_neighbors_closed U x i k s a (hv ▸ v.property)

/-- Every slot other than a boundary hub is fully matched in the
finite region, so no boundary spinor variable is available there. -/
theorem not_boundary_full_degree (U : Finset (Base d)) (v : Region U r)
    (h : ¬BoundaryHub U v) : internalDegree (internalBonds U r) v = 2*(d+1) :=
  regular_slot_of_closed U v (not_boundary_neighbors_closed U v h)

/-- The finite Hamiltonian on precisely the selected lattice sites
has a unit ground vector of zero energy with the physical constant
spin (z/2=d+1) at every site, including boundary hubs. -/
theorem region_unit_vbs (U : Finset (Base d)) (r : ℕ) :
    ∃ ψ : State (Region U r) (2*(d+1)), LocalSymmetry ψ ∧
      finiteHamiltonian (internalBonds U r) (2*(d+1)) *ᵥ ψ=0 ∧
      ∑ w, Complex.normSq (ψ w)=1 :=
  finite_vbs_unit_exists (internalBonds U r) _ (regular_slot_bound U)

/-- Every nonzero locally symmetric quantum ground vector of the
actual regional Hamiltonian has its valence-bond quotient
supported only at boundary hubs of the coarse set. -/
theorem region_boundary_support (U : Finset (Base d)) (r : ℕ)
    (ψ : State (Region U r) (2*(d+1))) (hψ : ψ≠0)
    (hs : LocalSymmetry ψ) (hk : finiteHamiltonian (internalBonds U r) (2*(d+1)) *ᵥ ψ=0) :
    ∃ Q : SpinPoly (Region U r) ℂ,
      tensorForm (2*(d+1)) ψ=bondProduct ℂ (internalBonds U r)*Q ∧
      ∀ v : Region U r, ¬BoundaryHub U v → ∀ b : Bool, (v,b) ∉ Q.vars := by
  obtain ⟨Q,hQ,_,hB⟩ := (finiteHamiltonian_kernel_boundary _ ψ hs hψ).mp hk
  exact ⟨Q,hQ,fun v hv => hB v (not_boundary_full_degree U v hv)⟩

/-- The staggered spin sign is inherited from the actual periodic
bipartition, including at all retained ports and hubs. -/
noncomputable def regionSign (U : Finset (Base d)) (r : ℕ) (v : Region U r) : ℝ :=
  if color v.val=0 then 1 else -1

theorem regionSign_bond (U : Finset (Base d)) (e : Bond (Region U r))
    (he : e∈internalBonds U r) : regionSign U r e.lo * regionSign U r e.hi = -1 := by
  have hn := opposite_of_adj ((internalBonds_spec U e).mp he)
  have hb (a : ZMod 2) : a=0 ∨ a=1 := by revert a; decide
  rcases hb (color e.lo.val) with hl|hl <;> rcases hb (color e.hi.val) with hh|hh <;>
    simp_all [regionSign]

/-- On an actual assembled region, a nonzero finite AKLT kernel
vector has squared coherent amplitude equal to the staggered bond
product times a function of only the boundary hubs' Bloch directions.
This is a pointwise identity; no coherent-state measure is assumed. -/
theorem region_coherent_boundary_weight (U : Finset (Base d)) (r : ℕ)
    (ψ : State (Region U r) (2*(d+1))) (hψ : ψ≠0)
    (hs : LocalSymmetry ψ) (hk : finiteHamiltonian (internalBonds U r) (2*(d+1)) *ᵥ ψ=0) :
    ∃ D : (Region U r → Vec3) → ℝ, (∀ w, 0 ≤ D w) ∧
      (∀ x y, (∀ v, BoundaryHub U v → x v=y v) → D x=D y) ∧
      ∀ x : Region U r → Spinor, (∀ v, (x v).mass=1) →
        Complex.normSq (spinorEval x (tensorForm (2*(d+1)) ψ)) =
          D (fun v => (x v).bloch) *
          ∏ e ∈ internalBonds U r,
            (1+dot (staggeredDirection (regionSign U r) x e.lo)
              (staggeredDirection (regionSign U r) x e.hi))/2 := by
  obtain ⟨Q,hQ,hdegrees,hvars⟩ := (finiteHamiltonian_kernel_boundary _ ψ hs hψ).mp hk
  obtain ⟨D,hD,hDdep,hDeval⟩ :=
    boundary_weight_factor_through_directions (internalBonds U r) (2*(d+1)) Q
      (fun v => (hdegrees v).2) hvars
  obtain ⟨P,hP,_,hamp⟩ :=
    finiteHamiltonian_boundary_amplitude _ ψ hs hψ hk (regionSign U r) (regionSign_bond U)
  have he : Q=P := mul_left_cancel₀ (bondProduct_ne_zero ℂ _) (hQ.symm.trans hP)
  refine ⟨D,hD,?_,?_⟩
  · intro x y h
    exact hDdep x y (fun v hne => h v (by
      by_contra hn
      exact hne (not_boundary_full_degree U v hn)))
  · intro x hx
    rw [hDeval x hx,he]
    exact hamp x hx

#print axioms node_neighbors_closed
#print axioms hub_neighbors_closed_iff
#print axioms not_boundary_full_degree
#print axioms region_unit_vbs
#print axioms region_boundary_support
#print axioms region_coherent_boundary_weight

end AKLT.CoarseRegion
