/- Frozen reference for family 029. Keep separate from the candidate import graph. -/
import NT.AlgebraicGeometry.CechCohomology.BlockNaturality
import NT.AlgebraicGeometry.CechCohomology.ProductCohomology

open Set Topology
open scoped Classical

namespace SerreFAC
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000

open Block Cech

variable {I : Type} [LinearOrder I]

def allBoxes : ConcreteStage I where
  omitted := fun _ => ∅
  boxes := fun _ => cylinderBoxes.family
  sub := fun _ => subset_rfl
  covers := fun _ x => by
    obtain ⟨B,hB,hx,_⟩ := cylinderBoxes.basis isOpen_univ x (mem_univ x)
    exact ⟨B,hB,hx⟩

theorem ordered_apex_unique (R : ConcreteStage I) {a : I} {j k : OrderedLabel R}
    (hj : PairSpace.apex a∈orderedOpen R j) (hk : PairSpace.apex a∈orderedOpen R k) :
    j=k := by
  have inv : Function.LeftInverse (tagOrdered R) (orderedTag R) := by
    rintro (⟨e,b⟩|a) <;> rfl
  exact inv.injective ((R.apex_unique hj).trans (R.apex_unique hk).symm)

def orderedProduct (R : ConcreteStage I) [LinearOrder (OrdBox R)] :
    Hpos (orderedOpen R) univ 2 ≃+ (∀ e : Edge I, EdgeH3 R e) := by
  apply AddEquiv.ofBijective (intoProduct (P := fun e : Edge I => PairSpace.whole e) univ 2)
  apply product_cohomology whole_pieces
  intro k hk t
  cases k with
  | zero => omega
  | succ k =>
    exact tuples_covered (orderedOpen R) (fun h h' => ordered_apex_unique R h h') univ t

def boxSeed (FY : MonoRules Cylinder) (G : OrientedAnnulus FY)
    (R : ConcreteStage I) [LinearOrder (OrdBox R)] (e : Edge I) : EdgeH3 R e :=
  if h : Retained R.omitted e then
    (blockCompare R e h).symm
      (pairGenerator FY G (box_good_on_collar (fiberCover R e) (fiber_good R e) (fiber_covers R e)))
  else 0

def orderedSeed (FY : MonoRules Cylinder) (G : OrientedAnnulus FY)
    (R : ConcreteStage I) [LinearOrder (OrdBox R)] : Hpos (orderedOpen R) univ 2 :=
  (orderedProduct R).symm (boxSeed FY G R)

theorem orderedSeed_projection (FY : MonoRules Cylinder) (G : OrientedAnnulus FY)
    (R : ConcreteStage I) [LinearOrder (OrdBox R)] (e : Edge I) :
    Hrestrict (U := orderedOpen R) (inter_subset_left : univ∩PairSpace.whole e ⊆ univ) 2
      (orderedSeed FY G R) = boxSeed FY G R e :=
  congrFun ((orderedProduct R).apply_symm_apply _) e

theorem retained_projection_natural {S R : ConcreteStage I} (p : StageParent S R)
    [LinearOrder (OrdBox R)] (FX : MonoRules (Space I)) (FY : MonoRules Cylinder) (G : OrientedAnnulus FY)
    (e : Edge I) (h : Retained S.omitted e) :
    letI : LinearOrder (OrdBox S) := targetBoxOrder p
    blockCompare S e h (Hrestrict (U := orderedOpen S)
      (inter_subset_left : univ∩PairSpace.whole e ⊆ univ) 2
      ((monoChain FX p.mono univ).onH 2 (orderedSeed FY G R))) =
    pairGenerator FY G (box_good_on_collar (fiberCover S e) (fiber_good S e) (fiber_covers S e)) := by
  letI : LinearOrder (OrdBox S) := targetBoxOrder p
  rw [monoH_restrict,orderedSeed_projection,blockCompare_natural]
  have hR := retained_anti p.omissions h
  rw [boxSeed,dif_pos hR,AddEquiv.apply_symm_apply]
  exact pairGenerator_natural FY G (p.localMono e)
    (box_good_on_collar _ (fiber_good R e) (fiber_covers R e))
    (box_good_on_collar _ (fiber_good S e) (fiber_covers S e))

theorem seed_survives [Uncountable I] {S R : ConcreteStage I} (p : StageParent S R)
    [LinearOrder (OrdBox R)] (FX : MonoRules (Space I)) (FY : MonoRules Cylinder) (G : OrientedAnnulus FY) :
    letI : LinearOrder (OrdBox S) := targetBoxOrder p
    (monoChain FX p.mono univ).onH 2 (orderedSeed FY G R)≠0 := by
  letI : LinearOrder (OrdBox S) := targetBoxOrder p
  intro hz
  obtain ⟨e,he⟩ := exists_retained S.omitted
  have h := retained_projection_natural p FX FY G e he
  rw [hz,map_zero,map_zero] at h
  apply pairGenerator_ne_zero FY G _ (G.compare.box_data _
    (fiber_good S e) (fiber_covers S e))
  exact h.symm

/-- Standard ordinary Čech refinement and filtered-colimit facts in
degree three. The groups fed to the comparison are the normalized
ordered-index complexes. The monotone clause identifies their
explicit pullback with the ordinary ordered-tuple transition. -/
structure DirectCech (X : Type) [TopologicalSpace X] (F : MonoRules X) where
  H : Type
  [ab : AddCommGroup H]
  image :
    ∀ {J : Type} [LinearOrder J] {U : J → Set X},
      IsCover U → Hpos U univ 2 →+ H
  refineH :
    ∀ {J K : Type} [LinearOrder J] [LinearOrder K] {U : J → Set X} {V : K → Set X},
      Parent V U → Hpos U univ 2 →+ Hpos V univ 2
  independent :
    ∀ {J K : Type} [LinearOrder J] [LinearOrder K] {U : J → Set X} {V : K → Set X}
      (r s : Parent V U), refineH r=refineH s
  composition :
    ∀ {J K L : Type} [LinearOrder J] [LinearOrder K] [LinearOrder L]
      {U : J → Set X} {V : K → Set X} {W : L → Set X} (r : Parent V U) (s : Parent W V)
      (z : Hpos U univ 2), refineH (r.comp s) z=refineH s (refineH r z)
  mono_agree :
    ∀ {J K : Type} [LinearOrder J] [LinearOrder K] {U : J → Set X} {V : K → Set X}
      (r : MonoParent V U), refineH r.val=(monoChain F r univ).onH 2
  eventual_zero :
    ∀ {J : Type} [LinearOrder J] {U : J → Set X} (h : IsCover U) (z : Hpos U univ 2),
      image h z=0 →
      ∃ (K : Type) (o : LinearOrder K) (V : K → Set X) (_ : IsCover V) (r : Parent V U),
        letI := o; refineH r z=0
attribute [instance] DirectCech.ab

def chooseParent {X J K : Type*} [TopologicalSpace X] {U : J → Set X} {V : K → Set X}
    (h : Refines V U) : Parent V U :=
  ⟨fun k => Classical.choose (h k),fun k => Classical.choose_spec (h k)⟩

theorem nonzero_global [Uncountable I] (FX : MonoRules (Space I)) (FY : MonoRules Cylinder)
    (G : OrientedAnnulus FY) (T : DirectCech (Space I) FX) :
    ∃ z : T.H, z≠0 := by
  let R : ConcreteStage I := allBoxes
  letI : LinearOrder (OrdBox R) := linearOrderOfSTO WellOrderingRel
  let z := orderedSeed FY G R
  refine ⟨T.image (orderedCover R) z,?_⟩
  intro hz
  obtain ⟨K,o,V,hV,r,hr⟩ := T.eventual_zero (orderedCover R) z hz
  letI := o
  obtain ⟨W,hW⟩ := Stage.cofinal (B := cylinderBoxes) hV
  obtain ⟨S,hSR,hSW⟩ := R.directed W
  let p := StageParent.ofFiner hSR
  letI : LinearOrder (OrdBox S) := targetBoxOrder p
  let s : Parent (orderedOpen S) V := chooseParent (ordered_refines (hSW.refines.trans hW))
  have hzero : T.refineH (r.comp s) z=0 := by rw [T.composition,hr,map_zero]
  rw [T.independent (r.comp s) p.parent] at hzero
  change T.refineH p.mono.val z=0 at hzero
  rw [T.mono_agree p.mono] at hzero
  exact seed_survives p FX FY G hzero

theorem Stage.refines_original (R : ConcreteStage I) : Refines R.openSet (original Block.regions) := by
  rintro (a | ⟨e,S⟩)
  · exact ⟨Sum.inl a,PairSpace.atOpen_le_original a _⟩
  · exact ⟨Sum.inr e,Set.image_mono (subset_univ _)⟩

theorem original_ordered_window {n : ℕ} (t : Fin (n+1) → Sum I (Edge I)) :
    originalInter (Finset.univ.image t) = {x | ∀ i, x∈original Block.regions (t i)} := by
  ext x
  constructor
  · intro hx i
    exact hx _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  · intro hx j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact hx i

theorem actual_b_prime_ordered (G : ClassicalComparison) (O : OrderComparison)
    (R : ConcreteStage I) {q : ℕ} (t : Fin (q+1) → Sum I (Edge I)) :
    ∃ S : ConcreteStage I, S.Finer R ∧
      ∀ o : LinearOrder S.Label, ∀ n,
        @AllExact S.Label (Space I) o _ S.openSet
          {x | ∀ i, x∈original Block.regions (t i)} n := by
  rw [← original_ordered_window t]
  exact actual_b_prime_stages G O R _ ⟨t 0,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

/-- The actual constant-integer pair-block counterexample to the
replacement of (b) by (b′) in FAC, §29, Remark (1).
The comparison inputs are the usual ordered/normalized Čech and
good-cover results; they contain no pair-block or survival claim. -/
theorem contreexemple_FAC_29 (FX : MonoRules (Space ℝ)) (FY : MonoRules Cylinder)
    (G : OrientedAnnulus FY) (O : OrderComparison) (T : DirectCech (Space ℝ) FX)
    [LinearOrder (Sum ℝ (Edge ℝ))] :
    T2Space (Space ℝ) ∧
    (∀ (q : ℕ) (t : Fin (q+1) → Sum ℝ (Edge ℝ)),
      ∀ R : ConcreteStage ℝ, ∃ S : ConcreteStage ℝ, S.Finer R ∧
        ∀ o : LinearOrder S.Label, ∀ n, @AllExact S.Label (Space ℝ) o _ S.openSet
          {x | ∀ i, x∈original Block.regions (t i)} n) ∧
    ¬ Function.Surjective (T.image (original_cover (I := ℝ) (D := Block.regions))) := by
  refine ⟨PairSpace.hausdorff,fun _ t R => actual_b_prime_ordered G.compare O R t,?_⟩
  intro h
  obtain ⟨z,hz⟩ := nonzero_global FX FY G T
  obtain ⟨w,hw⟩ := h z
  rw [original_degree_three_zero O w,map_zero] at hw
  exact hz hw.symm

#print axioms retained_projection_natural
#print axioms seed_survives
#print axioms nonzero_global
#print axioms contreexemple_FAC_29

end
end SerreFAC
