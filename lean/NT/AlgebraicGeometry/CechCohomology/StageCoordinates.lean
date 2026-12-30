import NT.AlgebraicGeometry.CechCohomology.CohomologyTransport
import NT.AlgebraicGeometry.CechCohomology.ProductCohomology
import NT.AlgebraicGeometry.CechCohomology.Transitions

open Set
open scoped Classical

namespace SerreFAC
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000

open Block Cech

/-- The standard change of ordering is a group isomorphism, not
just a comparison of which groups vanish. -/
structure OrderEquivalences where
  change :
    ∀ {J X : Type} [TopologicalSpace X] (o p : LinearOrder J)
      (U : J → Set X) (A : Set X) (n : ℕ),
      @Hpos J X o _ U A n ≃+ @Hpos J X p _ U A n

def indices_equiv_any_order (O : OrderEquivalences) {J K X : Type} [o : LinearOrder K]
    [LinearOrder J] [TopologicalSpace X] (i : J → K) (hi : Function.Injective i)
    {U : K → Set X} {A : Set X} (hU : ∀ k∉range i, Disjoint (U k) A) (n : ℕ) :
    Hpos U A n ≃+ Hpos (U ∘ i) A n := by
  classical
  have h := extend_order i hi
  let p := Classical.choose h
  have hp := Classical.choose_spec h
  let e : @OrderEmbedding J K _ p.toLE := by
    letI := p
    exact OrderEmbedding.ofStrictMono i hp
  exact (O.change o p U A n).trans (@indices_equivH J K X _ p _ e U A hU n)

variable {I : Type} [LinearOrder I]

def local_equivH (O : OrderEquivalences) (R : ConcreteStage I) [LinearOrder R.Label]
    (e : Edge I) [LinearOrder ↥(R.boxes e)] (n : ℕ) :
    Hpos R.openSet (PairSpace.whole e) n ≃+ Hpos (blockLocal R e false) univ n := by
  have hs : PairSpace.whole (D := Block.regions) e ⊆ range (PairSpace.point e) := by
    rw [PairSpace.point_range]
  let q₁ := embedding_equivH (PairSpace.point_embedding e).toIsEmbedding (U := R.openSet) hs n
  let q₂ := indices_equiv_any_order O (localTag R e false) (localTag_injective R e false)
    (localTag_null R e false (PairSpace.point (D := Block.regions) e ⁻¹' PairSpace.whole e)) n
  have q := q₁.trans q₂
  rwa [local_family,pull_whole] at q

abbrev LocalH3 (R : ConcreteStage I) [LinearOrder R.Label] (e : Edge I) :=
  Hpos R.openSet (PairSpace.whole e) 2

def retainedH3 (G : ClassicalComparison) (O : OrderEquivalences) (R : ConcreteStage I)
    [LinearOrder R.Label] (e : Edge I) (h : Retained R.omitted e) : LocalH3 R e ≃+ ℤ := by
  letI : LinearOrder ↥(R.boxes e) := linearOrderOfSTO WellOrderingRel
  have hL : active R e.lo e=true := decide_eq_true h.1
  have hR : active R e.hi e=true := decide_eq_true h.2
  have L := local_equivH O R e 2
  have hF : blockLocal R e false = added (added (R.boxFamily e) Block.B) Block.C := by
    simp [blockLocal,chooseOpen,hL,hR]
  have transport (U V : LocalIndex R e → Set Cylinder) (h : U=V) :
      Hpos U univ 2 ≃+ Hpos V univ 2 := by
    subst V
    exact AddEquiv.refl _
  exact L.trans ((transport _ _ hF).trans (R.pairClass G e).symm)

theorem omittedH3_zero (G : ClassicalComparison) (O : OrderEquivalences) (R : ConcreteStage I)
    [LinearOrder R.Label] (e : Edge I) (h : ¬ Retained R.omitted e) :
    ∀ z : LocalH3 R e, z=0 := by
  letI : LinearOrder ↥(R.boxes e) := linearOrderOfSTO WellOrderingRel
  have hh : ¬ (active R e.lo e=true ∧ active R e.hi e=true) := by
    rintro ⟨ha,hb⟩
    exact h ⟨of_decide_eq_true ha,of_decide_eq_true hb⟩
  have L := local_equivH O R e 2
  have hE : AllExact (blockLocal R e false) univ 2 :=
    full_block_missing (R.boxData G e) _ _ hh 2
  intro z
  apply L.injective
  rw [map_zero]
  exact Hpos_trivial_iff.mpr hE (L z)

def tupleH3 (R : ConcreteStage I) [LinearOrder R.Label] :
    Hpos R.openSet univ 2 ≃+ (∀ e : Edge I, LocalH3 R e) := by
  have cov (k : ℕ) (hk : 2≤k) (t : Tuple R.Label k) :
      ∀ x∈domain R.openSet t∩univ, ∃ e : Edge I, x∈PairSpace.whole e := by
    cases k
    · omega
    · exact R.positiveTuple _ t
  have h := product_cohomology (P := fun e : Edge I => PairSpace.whole e) whole_pieces (n := 2)
    (A := (univ : Set (Space I))) cov
  let q := AddEquiv.ofBijective (intoProduct (U := R.openSet)
    (P := fun e : Edge I => PairSpace.whole e) univ 2) h
  have q₂ (S T : Set (Space I)) (h : S=T) : Hpos R.openSet S 2 ≃+ Hpos R.openSet T 2 := by
    subst T
    exact AddEquiv.refl _
  exact q.trans (AddEquiv.piCongrRight fun e => q₂ _ _ (univ_inter _))

def coordinateH3 (G : ClassicalComparison) (O : OrderEquivalences) (R : ConcreteStage I)
    [LinearOrder R.Label] : (∀ e : Edge I, LocalH3 R e) ≃+ At R.omitted where
  toFun := fun z e => retainedH3 G O R e.val e.property (z e.val)
  invFun := fun z e => if h : Retained R.omitted e then
    (retainedH3 G O R e h).symm (z ⟨e,h⟩) else 0
  left_inv := fun z => by
    funext e
    by_cases h : Retained R.omitted e
    · simp [h]
    · simp [h,omittedH3_zero G O R e h (z e)]
  right_inv := fun z => by
    funext e
    have h : Retained R.omitted e.val := e.property
    simp [h]
  map_add' := fun z w => funext fun e => map_add _ _ _

/-- Actual degree-three cohomology of each concrete global stage is
the full product over the pairs retained at that stage. -/
def stageH3 (G : ClassicalComparison) (O : OrderEquivalences) (R : ConcreteStage I)
    [LinearOrder R.Label] : Hpos R.openSet univ 2 ≃+ At R.omitted :=
  (tupleH3 R).trans (coordinateH3 G O R)

theorem actual_stage_H3_nonzero [Uncountable I] (G : ClassicalComparison) (O : OrderEquivalences)
    (R : ConcreteStage I) [LinearOrder R.Label] : ∃ z : Hpos R.openSet univ 2, z≠0 := by
  let z : At R.omitted := fun _ => 1
  have hz : z≠0 := by
    intro h
    obtain ⟨e,he⟩ := exists_retained R.omitted
    exact one_ne_zero (congrFun h ⟨e,he⟩)
  exact ⟨(stageH3 G O R).symm z,fun h => hz (((stageH3 G O R).symm.map_eq_zero_iff).mp h)⟩

#print axioms stageH3
#print axioms actual_stage_H3_nonzero

end
end SerreFAC
