import NT.AlgebraicGeometry.CechCohomology.BlockGeometry
import NT.AlgebraicGeometry.CechCohomology.FullMember
import NT.AlgebraicGeometry.CechCohomology.CoverCongr
import NT.AlgebraicGeometry.CechCohomology.FixedOpenClass

open Set Topology
open scoped Classical

namespace SerreFAC.Block
noncomputable section

open Cech

variable {J : Type*} [LinearOrder J]

def ExactEvery (U : J → Set Cylinder) (A : Set Cylinder) : Prop := ∀ n, AllExact U A n

/-- Base cohomology to be supplied by the simultaneous good-cover
comparison. No assertion here is about the extra open labels. -/
structure BoxData (U : J → Set Cylinder) : Prop where
  open_member : ∀ j, IsOpen (U j)
  covers : ∀ x : Cylinder, ∃ j, x∈U j
  all : ExactEvery U univ
  narrow_left : ExactEvery U B
  narrow_right : ExactEvery U C
  wide_left : ExactEvery U Bplus
  wide_right : ExactEvery U Cplus
  wide_shared : ExactEvery U Aplus

theorem exact_add {U : J → Set Cylinder} (hopen : ∀ j, IsOpen (U j))
    (hcover : ∀ x : Cylinder, ∃ j, x∈U j)
    {A E : Set Cylinder} (hA : ExactEvery U A) (hAE : ExactEvery U (A∩E)) :
    ExactEvery (added U E) A :=
  added_exact_all hopen (fun x _ => hcover x) hA hAE

omit [LinearOrder J] in
theorem open_added {U : J → Set Cylinder} (h : ∀ j, IsOpen (U j))
    {S : Set Cylinder} (hs : IsOpen S) : ∀ j, IsOpen (added U S j) := by
  intro j
  cases j
  · exact hs
  · exact h _

omit [LinearOrder J] in
theorem cover_added {U : J → Set Cylinder} (h : ∀ x : Cylinder, ∃ j, x∈U j)
    (S : Set Cylinder) : ∀ x, ∃ j, x∈added U S j := by
  intro x
  obtain ⟨j,hj⟩ := h x
  exact ⟨(j:WithTop J),hj⟩

theorem exact_add_empty {U : J → Set Cylinder} (hopen : ∀ j, IsOpen (U j))
    (hcover : ∀ x : Cylinder, ∃ j, x∈U j) {A : Set Cylinder} (hA : ExactEvery U A) :
    ExactEvery (added U ∅) A :=
  exact_add hopen hcover hA (by simpa only [inter_empty] using AllExact.empty U)

theorem full_restriction {U : J → Set Cylinder} {S E : Set Cylinder} (hS : S⊆E) :
    ExactEvery (added U E) S := by
  have h : AgreeOn (added U S) (added U E) S := by
    intro j x hx
    cases j
    · exact ⟨fun _ => hS hx,fun _ => hx⟩
    · rfl
  intro n
  exact (h.exact_iff _).mp (added_full_exact n)

theorem narrowL_exact {U : J → Set Cylinder} (D : BoxData U) :
    ExactEvery (added U B) univ :=
  exact_add D.open_member D.covers D.all (by simpa only [univ_inter] using D.narrow_left)

/-- Two retained narrow labels give exactly the degree-one test on
the annulus, in degree three on the full block. -/
theorem two_narrow_degree_three {U : J → Set Cylinder} (D : BoxData U) :
    AllExact (added (added U B) C) univ 2 ↔ AllExact U collar 0 := by
  rw [added_shift_exactness (n := 1) (narrowL_exact D 1) (narrowL_exact D 2),univ_inter]
  have hop : ExactEvery U C := D.narrow_right
  have h := added_shift_exactness (E := B) (n := 0) (hop 0) (hop 1)
  rwa [inter_comm C B,B_inter_C] at h

theorem two_narrow_nontrivial {U : J → Set Cylinder} (D : BoxData U)
    (hA : ∃ z : Hpos U collar 0, z≠0) :
    ∃ z : Hpos (added (added U B) C) univ 2, z≠0 := by
  classical
  by_contra! h
  have hh := (Hpos_trivial_iff.mp h)
  exact not_exists_of_forall_not (fun z => not_not.mpr
    (Hpos_trivial_iff.mpr ((two_narrow_degree_three D).mp hh) z)) hA

def chooseOpen (b : Bool) (S : Set Cylinder) : Set Cylinder := if b then S else ∅

theorem full_block_missing {U : J → Set Cylinder} (D : BoxData U) (l r : Bool)
    (h : ¬ (l=true ∧ r=true)) :
    ExactEvery (added (added U (chooseOpen l B)) (chooseOpen r C)) univ := by
  cases l <;> cases r
  · exact exact_add_empty (open_added D.open_member isOpen_empty) (cover_added D.covers _)
      (exact_add_empty D.open_member D.covers D.all)
  · apply exact_add (open_added D.open_member isOpen_empty) (cover_added D.covers _)
      (exact_add_empty D.open_member D.covers D.all)
    rw [univ_inter]
    exact exact_add_empty D.open_member D.covers D.narrow_right
  · exact exact_add_empty (open_added D.open_member Block.regions.B_open) (cover_added D.covers _)
      (narrowL_exact D)
  · exact (h ⟨rfl,rfl⟩).elim

/-- In an enlarged exceptional domain, the retained member is
ordered before its counterpart. For a right endpoint use the
symmetric calculation with the two labels exchanged. -/
theorem enlarged_windows {U : J → Set Cylinder}
    {N M W : Set Cylinder}
    (hopen : ∀ j, IsOpen (U j)) (hcover : ∀ x : Cylinder, ∃ j, x∈U j)
    (hNo : IsOpen N) (hNW : N⊆W)
    (hsmall : W∩M⊆N)
    (hW : ExactEvery U W) (hN : ExactEvery U N)
    (l r : Bool) (hkeep : r=true → l=true) :
    ExactEvery (added (added U (chooseOpen l N)) (chooseOpen r M)) W := by
  have hh : W∩N=N := inter_eq_right.mpr hNW
  cases l <;> cases r
  · exact exact_add_empty (open_added hopen isOpen_empty) (cover_added hcover _)
      (exact_add_empty hopen hcover hW)
  · exact (Bool.false_ne_true (hkeep rfl)).elim
  · exact exact_add_empty (open_added hopen hNo) (cover_added hcover _)
      (exact_add hopen hcover hW (hh.symm ▸ hN))
  · exact exact_add (open_added hopen hNo) (cover_added hcover _)
      (exact_add hopen hcover hW (hh.symm ▸ hN)) (full_restriction hsmall)

theorem enlarged_left {U : J → Set Cylinder} (D : BoxData U) (l r : Bool)
    (h : r=true → l=true) :
    ExactEvery (added (added U (chooseOpen l B)) (chooseOpen r C)) Bplus :=
  enlarged_windows D.open_member D.covers (show IsOpen B from regions.B_open) (show B ⊆ Bplus from regions.B_le)
    (by rw [Bplus_inter_C,← B_inter_C]; exact inter_subset_left)
    D.wide_left D.narrow_left l r h

theorem enlarged_right {U : J → Set Cylinder} (D : BoxData U) (r l : Bool)
    (h : l=true → r=true) :
    ExactEvery (added (added U (chooseOpen r C)) (chooseOpen l B)) Cplus :=
  enlarged_windows D.open_member D.covers (show IsOpen C from regions.C_open) (show C ⊆ Cplus from regions.C_le)
    (by rw [inter_comm Cplus B,B_inter_Cplus]; rw [← B_inter_C]; exact inter_subset_right)
    D.wide_right D.narrow_right r l h

/-- A retained pair identifies its degree-three group with the
annular degree-one group via the two literal fixed-open maps. -/
def two_narrow_shift {U : J → Set Cylinder} (D : BoxData U) :
    Hpos U collar 0 ≃+ Hpos (added (added U B) C) univ 2 := by
  have e₁ : Hpos U (C∩B) 0 ≃+ Hpos (added U B) C 1 :=
    shiftEquiv (D.narrow_right 0) (D.narrow_right 1)
  have e₂ : Hpos (added U B) (univ∩C) 1 ≃+ Hpos (added (added U B) C) univ 2 :=
    shiftEquiv (narrowL_exact D 1) (narrowL_exact D 2)
  have e₁' : Hpos U collar 0 ≃+ Hpos (added U B) C 1 := by
    rwa [inter_comm C B,B_inter_C] at e₁
  have e₂' : Hpos (added U B) C 1 ≃+ Hpos (added (added U B) C) univ 2 := by
    rwa [univ_inter] at e₂
  exact e₁'.trans e₂'

#print axioms two_narrow_shift
#print axioms two_narrow_degree_three
#print axioms enlarged_left
#print axioms enlarged_right

end
end SerreFAC.Block
