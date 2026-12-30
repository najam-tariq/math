import NT.MathematicalPhysics.Aklt.ChainConditional
import NT.MathematicalPhysics.Aklt.CoarseBox

open Finset
open scoped BigOperators

namespace AKLT.CoarseRegion

variable {d : ℕ}

/-- Update every actual interior hub except the prescribed marked set. -/
noncomputable def updatesAway (U : Finset (Base d)) (r : ℕ) (T : Finset (HubSlots U)) :
    Finset (HubSlots U) :=
  (interiorHubs U r).filter (fun v => v∉T)

theorem updatesAway_subset (U : Finset (Base d)) (r : ℕ) (T : Finset (HubSlots U)) :
    updatesAway U r T ⊆ interiorHubs U r := filter_subset _ _

theorem updatesAway_disjoint (U : Finset (Base d)) (r : ℕ) (T : Finset (HubSlots U)) :
    Disjoint (updatesAway U r T) T := by
  exact Finset.disjoint_left.mpr (fun _ hv => (mem_filter.mp hv).2)

theorem hubInterior_of_neighbors (U : Finset (Base d)) (r : ℕ) (v : HubSlots U)
    (h : ∀ p, coarseNeighbor v.val p∈U) :
    v∈interiorHubs U r := by
  apply (mem_interiorHubs U r v).mpr
  rintro ⟨x,hx,p,hp⟩
  have he : v.val=x := Site.hub.inj hx
  exact hp (he ▸ h p)

theorem coarseNeighbor_coordinate_step (x : Base d) (p : Bool × Axis d) (a : Axis d) :
    x a-1 ≤ coarseNeighbor x p a ∧ coarseNeighbor x p a ≤ x a+1 := by
  rw [coarseNeighbor_apply]
  rcases p with ⟨s,i⟩
  dsimp only
  cases s <;> by_cases h : a=i <;> simp [h] <;> omega

theorem hubNeighbors_coordinate_step (U : Finset (Base d)) (v w : HubSlots U)
    (hw : w∈hubNeighbors U v) (a : Axis d) :
    v.val a-1 ≤ w.val a ∧ w.val a ≤ v.val a+1 := by
  classical
  change w∈(incidentChains U v).image (otherHub U v) at hw
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hw
  rw [otherHub_eq_neighbor U v c ((mem_incidentChains U v c).mp hc)]
  exact coarseNeighbor_coordinate_step _ _ _

/-- The explicit cube margin and coordinate separation from every
marked hub suffice for the corresponding protected layer. The cube
boundary and the marked vertices may carry arbitrary admissible data. -/
theorem cube_hubLayer_of_margin (N r : ℕ) (T : Finset (HubSlots (cube d N)))
    (n : ℕ) (v : HubSlots (cube d N))
    (hbox : ∀ a, (n:ℤ) ≤ v.val a ∧ v.val a+n < (N:ℤ))
    (hT : ∀ t∈T, ∃ a : Axis d, (n:ℤ) ≤ |v.val a-t.val a|) :
    v∈hubLayer (cube d N) (updatesAway (cube d N) r T) n := by
  classical
  induction n generalizing v with
  | zero => exact mem_univ _
  | succ n ih =>
    apply (mem_hubLayer_succ _ _ _ _).mpr
    constructor
    · apply mem_filter.mpr
      refine ⟨hubInterior_of_neighbors _ _ v (fun p => (mem_cube N _).mpr (fun a => ?_)),?_⟩
      · have hb := hbox a
        have hs := coarseNeighbor_coordinate_step v.val p a
        omega
      · intro hv
        obtain ⟨a,ha⟩ := hT v hv
        simp at ha
        omega
    · intro w hw
      apply ih w
      · intro a
        have hb := hbox a
        have hs := hubNeighbors_coordinate_step _ v w hw a
        omega
      · intro t ht
        obtain ⟨a,ha⟩ := hT t ht
        refine ⟨a,?_⟩
        have hs := hubNeighbors_coordinate_step _ v w hw a
        have hab : |v.val a-w.val a|≤1 := abs_le.mpr (by omega)
        have ht := abs_sub_le (v.val a) (w.val a) (t.val a)
        omega

/-- Moving the chain anchor to either endpoint changes each coordinate
by at most one. -/
theorem chainEndpoints_coordinate_step (U : Finset (Base d)) (c : Eligible U)
    (v : HubSlots U) (hv : v∈chainEndpoints U c) (a : Axis d) :
    c.val.1 a ≤ v.val a ∧ v.val a ≤ c.val.1 a+1 := by
  classical
  simp only [chainEndpoints,mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl
  · change c.val.1 a ≤ c.val.1 a ∧ c.val.1 a ≤ c.val.1 a+1
    omega
  · change c.val.1 a ≤ (c.val.1+Site.unit c.val.2) a ∧
      (c.val.1+Site.unit c.val.2) a ≤ c.val.1 a+1
    simp only [Pi.add_apply,unit_apply]
    split <;> omega

#print axioms cube_hubLayer_of_margin
#print axioms chainEndpoints_coordinate_step

end AKLT.CoarseRegion
