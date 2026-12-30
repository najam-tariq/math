import NT.AlgebraicGeometry.CechCohomology.GoodCoverComparison
import NT.AlgebraicGeometry.CechCohomology.SpaceTransport
import NT.AlgebraicGeometry.CechCohomology.IndexSubset
import NT.AlgebraicGeometry.CechCohomology.Windows

open Set Topology
open scoped Classical

namespace SerreFAC
noncomputable section

open Block Cech

variable {I : Type*} [LinearOrder I]

abbrev ConcreteStage (I : Type*) [LinearOrder I] := Stage I Block.regions cylinderBoxes

def Stage.boxFamily (R : ConcreteStage I) (e : Edge I) (j : ↥(R.boxes e)) :
    Set Cylinder := j.val

theorem Stage.box_coverage (R : ConcreteStage I) (e : Edge I) (x : Cylinder) :
    ∃ j, x∈R.boxFamily e j := by
  obtain ⟨S,hS,hx⟩ := R.covers e x
  exact ⟨⟨S,hS⟩,hx⟩

theorem Stage.box_member (R : ConcreteStage I) (e : Edge I) (j : ↥(R.boxes e)) :
    Box (R.boxFamily e j) := R.sub e j.property

theorem Stage.good_windows (R : ConcreteStage I) (e : Edge I) {J : Set ℝ}
    (hJ : Convex ℝ J) : GoodOn (R.boxFamily e) (fill J) :=
  box_good_on_fill (R.boxFamily e) (R.box_member e) (R.box_coverage e) hJ

def Stage.boxData (R : ConcreteStage I) (G : ClassicalComparison) (e : Edge I)
    [LinearOrder ↥(R.boxes e)] : BoxData (R.boxFamily e) :=
  G.box_data (R.boxFamily e) (R.box_member e) (R.box_coverage e)

def Stage.pairClass (R : ConcreteStage I) (G : ClassicalComparison) (e : Edge I)
    [LinearOrder ↥(R.boxes e)] :
    ℤ ≃+ Hpos (added (added (R.boxFamily e) Block.B) Block.C) univ 2 :=
  G.box_retained_pair (R.boxFamily e) (R.box_member e) (R.box_coverage e)

theorem pull_apex (R : ConcreteStage I) (a : I) (e : Edge I) :
    pullCover (PairSpace.point e) R.openSet (Sum.inl a) =
      if e∈R.omitted a then ∅ else smallSide Block.regions a e := by
  by_cases h : e∈R.omitted a <;> ext y <;>
    simp [pullCover,Stage.openSet,h]

theorem pull_box_same (R : ConcreteStage I) (e : Edge I) (S : ↥(R.boxes e)) :
    pullCover (PairSpace.point e) R.openSet (Sum.inr ⟨e,S⟩) = S.val := by
  ext x
  simp [pullCover,Stage.openSet]

theorem pull_box_other (R : ConcreteStage I) {e f : Edge I} (h : e≠f)
    (S : ↥(R.boxes f)) :
    pullCover (PairSpace.point e) R.openSet (Sum.inr ⟨f,S⟩) = ∅ := by
  ext x
  simp [pullCover,Stage.openSet,h]

theorem pull_original_apex (a : I) (e : Edge I) :
    pullCover (PairSpace.point e) (original Block.regions) (Sum.inl a) =
      largeSide Block.regions a e := rfl

theorem pull_whole (e : Edge I) :
    PairSpace.point (D := Block.regions) e ⁻¹' PairSpace.whole e = univ := by
  ext x
  simp

theorem pull_local_apex (a : I) (e : Edge I) :
    PairSpace.point (D := Block.regions) e ⁻¹' (PairSpace.originalApex a ∩ PairSpace.whole e) =
      largeSide Block.regions a e := by
  ext x
  simp

theorem synchronized_no_orphan (R : ConcreteStage I) (a : I) {e : Edge I}
    (h : e ∈ (R.synchronize a).omitted a) {b : I} (hb : b≠a) :
    e∈(R.synchronize a).omitted b := by
  rw [Stage.synchronize_at] at h
  exact R.synchronize_other hb h

theorem retained_local_configuration (R : ConcreteStage I) (a : I) (e : Edge I) :
    let S := R.synchronize a
    (e∉S.omitted e.hi → e∉S.omitted a) ∨ (e∉S.omitted e.lo → e∉S.omitted a) := by
  dsimp only
  by_cases hA : a=e.hi
  · exact Or.inl (fun h => hA.symm ▸ h)
  · exact Or.inl (fun h h' => h (synchronized_no_orphan R a h' (Ne.symm hA)))

#print axioms Stage.good_windows
#print axioms Stage.pairClass
#print axioms pull_local_apex
#print axioms synchronized_no_orphan

end
end SerreFAC
