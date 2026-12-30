import NT.AlgebraicGeometry.CechCohomology.StageOrders
import NT.AlgebraicGeometry.CechCohomology.RefinementSquares

open Set Topology
open scoped Classical

namespace SerreFAC
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

open Block Cech

/-- The annulus is given one orientation. The standard good-cover
comparison sends a primitive class to the same integer under
refinement. This is used on the Euclidean collar only. -/
structure OrientedAnnulus (F : MonoRules Cylinder) where
  compare : ClassicalComparison
  natural :
    ∀ {J K : Type} [LinearOrder J] [LinearOrder K] {U : J → Set Cylinder}
      {V : K → Set Cylinder} (p : MonoParent V U)
      (hU : GoodOn U collar) (hV : GoodOn V collar) (z : Hpos U collar 0),
      compare.annulus V hV ((monoChain F p collar).onH 0 z)=compare.annulus U hU z

def domainH {J X : Type*} [LinearOrder J] [TopologicalSpace X]
    (U : J → Set X) {A B : Set X} (h : A=B) (n : ℕ) : Hpos U A n ≃+ Hpos U B n := by
  subst B
  exact AddEquiv.refl _

theorem domainH_pull {J K X : Type} [LinearOrder J] [LinearOrder K] [TopologicalSpace X]
    (F : MonoRules X) {U : J → Set X} {V : K → Set X}
    (p : MonoParent V U) {A B : Set X} (h : A=B) (n : ℕ) (z : Hpos U A n) :
    domainH V h n ((monoChain F p A).onH n z) =
      (monoChain F p B).onH n (domainH U h n z) := by
  subst B
  rfl

abbrev annulusDomain : Set Cylinder := (univ ∩ Block.C) ∩ Block.B

theorem annulusDomain_eq : annulusDomain=collar := by
  rw [annulusDomain,univ_inter,inter_comm Block.C Block.B,Block.B_inter_C]

def collar1 {J : Type} [LinearOrder J] {U : J → Set Cylinder}
    (F : MonoRules Cylinder) (G : OrientedAnnulus F) (hU : GoodOn U collar) :
    Hpos U annulusDomain 0 :=
  domainH U annulusDomain_eq.symm 0 ((G.compare.annulus U hU).symm 1)

theorem collar1_ne_zero {J : Type} [LinearOrder J] {U : J → Set Cylinder}
    (F : MonoRules Cylinder) (G : OrientedAnnulus F) (hU : GoodOn U collar) :
    collar1 F G hU≠0 := by
  intro h
  apply one_ne_zero (α := ℤ)
  have hh := (domainH U annulusDomain_eq.symm 0).map_eq_zero_iff.mp h
  exact (G.compare.annulus U hU).symm.map_eq_zero_iff.mp hh

theorem collar1_natural {J K : Type} [LinearOrder J] [LinearOrder K]
    (F : MonoRules Cylinder) (G : OrientedAnnulus F) {U : J → Set Cylinder} {V : K → Set Cylinder}
    (p : MonoParent V U) (hU : GoodOn U collar) (hV : GoodOn V collar) :
    (monoChain F p annulusDomain).onH 0 (collar1 F G hU)=collar1 F G hV := by
  unfold collar1
  rw [← domainH_pull]
  apply congrArg (domainH V annulusDomain_eq.symm 0)
  apply (G.compare.annulus V hV).injective
  rw [G.natural p hU hV,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]

def pairGenerator {J : Type} [LinearOrder J] {U : J → Set Cylinder}
    (F : MonoRules Cylinder) (G : OrientedAnnulus F) (hU : GoodOn U collar) :
    Hpos (added (added U Block.B) Block.C) univ 2 :=
  shiftMap 1 (shiftMap 0 (collar1 F G hU))

theorem pairGenerator_ne_zero {J : Type} [LinearOrder J] {U : J → Set Cylinder}
    (F : MonoRules Cylinder) (G : OrientedAnnulus F) (hU : GoodOn U collar) (D : BoxData U) :
    pairGenerator F G hU≠0 := by
  intro h
  unfold pairGenerator at h
  apply collar1_ne_zero F G hU
  have h₁ := shiftMap_inj (E := Block.C) (narrowL_exact D 1)
  have hA : AllExact U (univ∩Block.C) 0 := by simpa only [univ_inter] using D.narrow_right 0
  have h₂ := shiftMap_inj (E := Block.B) hA
  have hh := h₁ (h.trans (map_zero _).symm)
  exact h₂ (hh.trans (map_zero _).symm)

theorem pairGenerator_natural {J K : Type} [LinearOrder J] [LinearOrder K]
    (F : MonoRules Cylinder) (G : OrientedAnnulus F) {U : J → Set Cylinder} {V : K → Set Cylinder}
    (p : MonoParent V U) (hU : GoodOn U collar) (hV : GoodOn V collar) :
    (monoChain F ((p.liftTop Block.B).liftTop Block.C) univ).onH 2 (pairGenerator F G hU) =
      pairGenerator F G hV := by
  unfold pairGenerator
  rw [shiftMap_pull F (p.liftTop Block.B),shiftMap_pull F p,collar1_natural]

variable {I : Type} [LinearOrder I]

def blockFamily (R : ConcreteStage I) (e : Edge I) :
    WithTop (WithTop (FiberBox R e)) → Set Cylinder :=
  added (added (fiberCover R e) Block.B) Block.C

theorem orderedLocal_family (R : ConcreteStage I) (e : Edge I) (h : Retained R.omitted e) :
    blockFamily R e = pullCover (PairSpace.point e) (orderedOpen R) ∘ orderedLocalTag R e := by
  funext j
  rcases j with _ | (_ | j)
  · change Block.C = (PairSpace.point (D := Block.regions) e) ⁻¹'
      PairSpace.atOpen e.hi (R.omitted e.hi)
    ext y
    simp [h.2,Block.regions]
  · change Block.B = (PairSpace.point (D := Block.regions) e) ⁻¹'
      PairSpace.atOpen e.lo (R.omitted e.lo)
    ext y
    simp [h.1,Block.regions]
  · change j.val.box.val = (PairSpace.point (D := Block.regions) e) ⁻¹'
      PairSpace.block j.val.edge j.val.box.val
    ext y
    simp [j.property]

theorem orderedLocal_null (R : ConcreteStage I) (e : Edge I) [LinearOrder (OrdBox R)]
    (A : Set Cylinder) :
    NullOffRange (orderedLocalEmbedding R e) (pullCover (PairSpace.point e) (orderedOpen R)) A := by
  intro j hj
  apply Set.disjoint_left.mpr
  intro x hx _
  rcases j with b|a
  · change PairSpace.point (D := Block.regions) e x∈PairSpace.block b.edge b.box.val at hx
    have h := (PairSpace.point_mem_block.mp hx).1
    exact hj ⟨some (some ⟨b,h.symm⟩),rfl⟩
  · change PairSpace.point (D := Block.regions) e x∈PairSpace.atOpen a (R.omitted a) at hx
    have h := incident_of_side (PairSpace.point_mem_atOpen.mp hx).2
    rcases h with h|h
    · subst a
      apply hj
      refine ⟨(some (Option.none : WithTop (FiberBox R e)) : WithTop (WithTop (FiberBox R e))),?_⟩
      change orderedLocalTag R e (some Option.none) = toLex (Sum.inr e.lo)
      rfl
    · subst a
      apply hj
      refine ⟨(Option.none : WithTop (WithTop (FiberBox R e))),?_⟩
      change orderedLocalTag R e Option.none = toLex (Sum.inr e.hi)
      rfl

theorem block_range (e : Edge I) : (univ : Set (Space I))∩PairSpace.whole e ⊆ range (PairSpace.point e) := by
  rw [PairSpace.point_range]
  exact inter_subset_right

theorem pulling_whole (e : Edge I) :
    PairSpace.point (D := Block.regions) e ⁻¹' (univ∩PairSpace.whole e)=univ := by
  rw [univ_inter,pull_whole]

abbrev EdgeH3 (R : ConcreteStage I) [LinearOrder (OrdBox R)] (e : Edge I) :=
  Hpos (orderedOpen R) (univ∩PairSpace.whole e) 2

def blockCompare (R : ConcreteStage I) [LinearOrder (OrdBox R)] (e : Edge I) (h : Retained R.omitted e) :
    EdgeH3 R e ≃+ Hpos (blockFamily R e) univ 2 :=
  (embedding_equivH (PairSpace.point_embedding e).toIsEmbedding (block_range e) 2).trans
    ((indexEquiv (orderedLocalEmbedding R e) (orderedLocal_family R e h)
      (orderedLocal_null R e _) 2).trans (domainH (blockFamily R e) (pulling_whole e) 2))

theorem blockCompare_natural {S R : ConcreteStage I} (p : StageParent S R)
    [LinearOrder (OrdBox R)] (FX : MonoRules (Space I)) (FY : MonoRules Cylinder)
    (e : Edge I) (h : Retained S.omitted e) :
    letI : LinearOrder (OrdBox S) := targetBoxOrder p
    ∀ z : EdgeH3 R e,
    blockCompare S e h ((monoChain FX p.mono (univ∩PairSpace.whole e)).onH 2 z) =
      (monoChain FY (((p.localMono e).liftTop Block.B).liftTop Block.C) univ).onH 2
        (blockCompare R e (retained_anti p.omissions h) z) := by
  letI : LinearOrder (OrdBox S) := targetBoxOrder p
  intro z
  simp only [blockCompare,AddEquiv.trans_apply]
  rw [embeddingH_pull FY FX]
  rw [indexH_pull FY (orderedLocalEmbedding R e) (orderedLocalEmbedding S e)
    (orderedLocal_family R e (retained_anti p.omissions h)) (orderedLocal_family S e h)
    (p.mono.preimage (PairSpace.point e)) (((p.localMono e).liftTop Block.B).liftTop Block.C)
    (p.local_square e) (orderedLocal_null R e _) (orderedLocal_null S e _)]
  rw [domainH_pull]
  all_goals rfl

#print axioms pairGenerator_natural
#print axioms blockCompare_natural

end
end SerreFAC
