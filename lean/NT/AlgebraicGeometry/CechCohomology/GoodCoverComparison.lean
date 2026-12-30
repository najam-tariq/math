import NT.AlgebraicGeometry.CechCohomology.GoodBoxGeometry
import NT.AlgebraicGeometry.CechCohomology.BlockCalculation

open Set Topology
open scoped Classical

namespace SerreFAC.Block
noncomputable section

open Cech

def coverMeet {J : Type*} (U : J → Set Cylinder) (s : Finset J) : Set Cylinder :=
  {x | ∀ j∈s, x∈U j}

def GoodOn {J : Type*} (U : J → Set Cylinder) (A : Set Cylinder) : Prop :=
  (∀ j, IsOpen (U j)) ∧ (∀ x∈A, ∃ j, x∈U j) ∧
  (∀ s : Finset J, s.Nonempty → (coverMeet U s ∩ A).Nonempty →
    ContractibleSpace ↥(coverMeet U s ∩ A))

theorem coverMeet_image {J : Type*} (U : J → Set Cylinder) (s : Finset J) :
    coverMeet U s = groupInter (s.image U) := by
  ext x
  constructor
  · intro h V hV
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hV
    exact h j hj
  · intro h j hj
    exact h (U j) (Finset.mem_image_of_mem _ hj)

theorem box_good_on_fill {J : Type*} (U : J → Set Cylinder)
    (hU : ∀ j, Box (U j)) (hCov : ∀ x : Cylinder, ∃ j, x∈U j)
    {L : Set ℝ} (hL : Convex ℝ L) : GoodOn U (fill L) := by
  refine ⟨fun j => box_open (hU j),fun x _ => hCov x,?_⟩
  intro s hs
  rw [coverMeet_image]
  apply good_box_intersections _ (hs.image U) _ L hL
  intro V hV
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hV
  exact hU j

theorem box_good_on_all {J : Type*} (U : J → Set Cylinder)
    (hU : ∀ j, Box (U j)) (hCov : ∀ x : Cylinder, ∃ j, x∈U j) :
    GoodOn U (univ : Set Cylinder) := by
  have h := box_good_on_fill U hU hCov (convex_univ : Convex ℝ (univ : Set ℝ))
  have he : fill univ=univ := by ext x; simp [fill]
  rwa [he] at h

theorem box_good_on_collar {J : Type*} (U : J → Set Cylinder)
    (hU : ∀ j, Box (U j)) (hCov : ∀ x : Cylinder, ∃ j, x∈U j) :
    GoodOn U collar := by
  have h := box_good_on_fill U hU hCov (convex_empty : Convex ℝ (∅ : Set ℝ))
  rwa [fill_empty] at h

theorem cylinder_contractible : ContractibleSpace ↥(univ : Set Cylinder) := by
  have h := fill_contractible (convex_univ : Convex ℝ (univ : Set ℝ))
    (z := 0) (mem_univ _) (by constructor <;> norm_num)
  have he : fill univ=univ := by ext x; simp [fill]
  rwa [he] at h

/-- Standard good-cover comparison inputs on the open cylinder.
The first field is the comparison on any contractible open;
the second is the usual integral H¹ of the annulus. The GoodOn
premises are derived for the concrete basis, not assumed on the
spaces with exceptional points. -/
structure ClassicalComparison where
  exact_contractible :
    ∀ {J : Type} [LinearOrder J] (U : J → Set Cylinder) (A : Set Cylinder),
      IsOpen A → ContractibleSpace ↥A → GoodOn U A → ExactEvery U A
  annulus :
    ∀ {J : Type} [LinearOrder J] (U : J → Set Cylinder), GoodOn U collar → Hpos U collar 0 ≃+ ℤ

theorem ClassicalComparison.box_data (G : ClassicalComparison) {J : Type} [LinearOrder J]
    (U : J → Set Cylinder) (hU : ∀ j, Box (U j)) (hCov : ∀ x : Cylinder, ∃ j, x∈U j) :
    BoxData U := by
  obtain ⟨hB,hC,hBP,hCP,hAP⟩ := regions_contractible
  refine ⟨fun j => box_open (hU j),hCov,
    G.exact_contractible U univ isOpen_univ cylinder_contractible (box_good_on_all U hU hCov),
    ?_,?_,?_,?_,?_⟩
  · exact G.exact_contractible U B regions.B_open hB (box_good_on_fill U hU hCov (convex_Ioo _ _))
  · exact G.exact_contractible U C regions.C_open hC (box_good_on_fill U hU hCov (convex_Ioo _ _))
  · exact G.exact_contractible U Bplus regions.Bplus_open hBP (box_good_on_fill U hU hCov (convex_Ioo _ _))
  · exact G.exact_contractible U Cplus regions.Cplus_open hCP (box_good_on_fill U hU hCov (convex_Ioo _ _))
  · exact G.exact_contractible U Aplus (fill_open isOpen_Ioo) hAP
      (box_good_on_fill U hU hCov (convex_Ioo _ _))

def ClassicalComparison.box_retained_pair (G : ClassicalComparison) {J : Type} [LinearOrder J]
    (U : J → Set Cylinder) (hU : ∀ j, Box (U j)) (hCov : ∀ x : Cylinder, ∃ j, x∈U j) :
    ℤ ≃+ Hpos (added (added U B) C) univ 2 :=
  (G.annulus U (box_good_on_collar U hU hCov)).symm.trans
    (two_narrow_shift (G.box_data U hU hCov))

#print axioms box_good_on_fill
#print axioms ClassicalComparison.box_retained_pair

end
end SerreFAC.Block
