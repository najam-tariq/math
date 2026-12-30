import NT.AlgebraicGeometry.CechCohomology.StageBlocks
import NT.AlgebraicGeometry.CechCohomology.OrderChange

open Set Topology
open scoped Classical

namespace SerreFAC
noncomputable section

open Block Cech

variable {I : Type} [LinearOrder I]

abbrev LocalIndex (R : ConcreteStage I) (e : Edge I) := WithTop (WithTop ↥(R.boxes e))

def localTag (R : ConcreteStage I) (e : Edge I) (swap : Bool) : LocalIndex R e → R.Label
  | none => .inl (if swap then e.lo else e.hi)
  | some none => .inl (if swap then e.hi else e.lo)
  | some (some j) => .inr ⟨e,j⟩

theorem localTag_injective (R : ConcreteStage I) (e : Edge I) (swap : Bool) :
    Function.Injective (localTag R e swap) := by
  intro a b h
  rcases a with _ | (_ | a) <;> rcases b with _ | (_ | b) <;> cases swap <;>
    simp_all [localTag,e.ordered.ne,e.ordered.ne']

theorem localTag_all_apices (R : ConcreteStage I) (e : Edge I) (swap : Bool) {a : I}
    (ha : e.Incident a) : Sum.inl a ∈ range (localTag R e swap) := by
  rcases ha with h | h <;> subst a <;> cases swap
  · exact ⟨some none,rfl⟩
  · exact ⟨none,rfl⟩
  · exact ⟨none,rfl⟩
  · exact ⟨some none,rfl⟩

theorem localTag_null (R : ConcreteStage I) (e : Edge I) (swap : Bool) (A : Set Cylinder) :
    ∀ j∉range (localTag R e swap), Disjoint (pullCover (PairSpace.point e) R.openSet j) A := by
  intro j hj
  apply Set.disjoint_left.mpr
  intro x hx _
  rcases j with a | ⟨f,S⟩
  · change PairSpace.point e x∈PairSpace.atOpen a (R.omitted a) at hx
    exact hj (localTag_all_apices R e swap (incident_of_side (PairSpace.point_mem_atOpen.mp hx).2))
  · change PairSpace.point e x∈PairSpace.block f S.val at hx
    have hf := (PairSpace.point_mem_block.mp hx).1
    subst f
    exact hj ⟨some (some S),rfl⟩

def active (R : ConcreteStage I) (a : I) (e : Edge I) : Bool := decide (e∉R.omitted a)

def blockLocal (R : ConcreteStage I) (e : Edge I) (swap : Bool) : LocalIndex R e → Set Cylinder :=
  if swap then
    added (added (R.boxFamily e) (chooseOpen (active R e.hi e) Block.C))
      (chooseOpen (active R e.lo e) Block.B)
  else added (added (R.boxFamily e) (chooseOpen (active R e.lo e) Block.B))
      (chooseOpen (active R e.hi e) Block.C)

theorem local_family (R : ConcreteStage I) (e : Edge I) (swap : Bool) :
    pullCover (PairSpace.point e) R.openSet ∘ localTag R e swap = blockLocal R e swap := by
  have hL : pullCover (PairSpace.point e) R.openSet (Sum.inl e.lo) =
      chooseOpen (active R e.lo e) Block.B := by
    rw [pull_apex]
    by_cases h : e∈R.omitted e.lo <;> simp [active,chooseOpen,h,smallSide,Block.regions]
  have hR : pullCover (PairSpace.point e) R.openSet (Sum.inl e.hi) =
      chooseOpen (active R e.hi e) Block.C := by
    rw [pull_apex]
    by_cases h : e∈R.omitted e.hi <;> simp [active,chooseOpen,h,smallSide,Block.regions]
  funext j
  cases swap <;> rcases j with _ | (_ | j)
  · exact hR
  · exact hL
  · exact pull_box_same R e j
  · exact hL
  · exact hR
  · exact pull_box_same R e j

theorem pull_block (e : Edge I) (A : Set Cylinder) :
    (PairSpace.point (D := Block.regions) e) ⁻¹' PairSpace.block e A=A := by
  ext x
  simp

theorem local_exact_iff (O : OrderComparison) (R : ConcreteStage I) [LinearOrder R.Label]
    (e : Edge I) [LinearOrder ↥(R.boxes e)] (swap : Bool)
    {S : Set (Space I)} (hS : S⊆PairSpace.whole e) (n : ℕ) :
    AllExact R.openSet S n ↔ AllExact (blockLocal R e swap) (PairSpace.point e ⁻¹' S) n := by
  have hs := hS.trans (show PairSpace.whole e ⊆ range (PairSpace.point e) by rw [PairSpace.point_range])
  have h₁ := embedding_exact (PairSpace.point_embedding e).toIsEmbedding (U := R.openSet) hs n
  have h₂ := indices_exact_any_order O (localTag R e swap) (localTag_injective R e swap)
    (localTag_null R e swap (PairSpace.point e ⁻¹' S)) n
  rw [local_family] at h₂
  exact h₁.trans h₂

theorem exact_window_boxes {J : Type} [LinearOrder J]
    (U : J → Set Cylinder) (D : BoxData U) (W : BlockWindow) : ExactEvery U W.carrier := by
  cases W
  · exact D.all
  · exact D.wide_left
  · exact D.wide_right
  · exact D.wide_shared

theorem Stage.cleared_window (G : ClassicalComparison) (O : OrderComparison)
    (R : ConcreteStage I) (e : Edge I) [LinearOrder (R.omitBlock e).Label] (W : BlockWindow) (n : ℕ) :
    AllExact (R.omitBlock e).openSet (PairSpace.block e W.carrier) n := by
  let S := R.omitBlock e
  letI : LinearOrder ↥(S.boxes e) := linearOrderOfSTO WellOrderingRel
  have hS : PairSpace.block (D := Block.regions) e W.carrier ⊆ PairSpace.whole e := image_mono (subset_univ _)
  have h := local_exact_iff O S e false hS n
  rw [pull_block] at h
  apply h.mpr
  have ho (a : I) : active S a e=false := by
    have hmem : e∈S.omitted a := Finset.mem_union_right _ (Finset.mem_singleton_self _)
    simp [active,hmem]
  let D := S.boxData G e
  have h₀ := exact_window_boxes (S.boxFamily e) D W
  have h₁ := exact_add_empty D.open_member D.covers h₀
  simpa [blockLocal,ho] using
    exact_add_empty (open_added D.open_member isOpen_empty) (cover_added D.covers _) h₁ n

theorem Stage.synced_block (G : ClassicalComparison) (O : OrderComparison)
    (R : ConcreteStage I) (a : I) [LinearOrder (R.synchronize a).Label] (e : Edge I) (n : ℕ) :
    AllExact (R.synchronize a).openSet (PairSpace.originalApex a∩PairSpace.whole e) n := by
  let S := R.synchronize a
  letI : LinearOrder ↥(S.boxes e) := linearOrderOfSTO WellOrderingRel
  let D := S.boxData G e
  have hkeep {b : I} (hb : b≠a) : active S b e=true → active S a e=true := by
    intro h
    apply decide_eq_true
    intro h'
    exact (of_decide_eq_true h : e∉S.omitted b) (synchronized_no_orphan R a h' hb)
  by_cases hA : e.Incident a
  · rcases hA with ha | ha
    · subst a
      have H := local_exact_iff O S e false
        (inter_subset_right : PairSpace.originalApex e.lo ∩ PairSpace.whole e ⊆ PairSpace.whole e) n
      have hW : PairSpace.point (D := Block.regions) e ⁻¹'
          (PairSpace.originalApex e.lo∩PairSpace.whole e) = Block.Bplus :=
        (pull_local_apex e.lo e).trans (onSide_lo _ _ e)
      rw [hW] at H
      exact H.mpr (enlarged_left D _ _ (hkeep e.ordered.ne') n)
    · subst a
      have H := local_exact_iff O S e true
        (inter_subset_right : PairSpace.originalApex e.hi ∩ PairSpace.whole e ⊆ PairSpace.whole e) n
      have hW : PairSpace.point (D := Block.regions) e ⁻¹'
          (PairSpace.originalApex e.hi∩PairSpace.whole e) = Block.Cplus :=
        (pull_local_apex e.hi e).trans (onSide_hi _ _ e)
      rw [hW] at H
      exact H.mpr (enlarged_right D _ _ (hkeep e.ordered.ne) n)
  · have H := local_exact_iff O S e false
      (inter_subset_right : PairSpace.originalApex a ∩ PairSpace.whole e ⊆ PairSpace.whole e) n
    have hW : PairSpace.point (D := Block.regions) e ⁻¹'
        (PairSpace.originalApex a∩PairSpace.whole e)=∅ :=
      (pull_local_apex a e).trans (onSide_of_not_incident _ _ hA)
    rw [hW] at H
    exact H.mpr (AllExact.empty _ _)

theorem Stage.synced_apex (G : ClassicalComparison) (O : OrderComparison)
    (R : ConcreteStage I) (a : I) [LinearOrder (R.synchronize a).Label] (n : ℕ) :
    AllExact (R.synchronize a).openSet (PairSpace.originalApex a) n := by
  cases n with
  | zero => exact (R.synchronize a).restrictedOne a (fun e => R.synced_block G O a e 0)
  | succ n =>
    exact (R.synchronize a).restrictedHigher (PairSpace.originalApex a) n
      (fun e => R.synced_block G O a e (n+1))

/-- The literal restricted global stages in Serre's condition (b′):
for each fixed original finite intersection, a cofinal choice of
finer global stages has zero positive cohomology in every degree. -/
theorem actual_b_prime_stages (G : ClassicalComparison) (O : OrderComparison)
    (R : ConcreteStage I) (F : Finset (Sum I (Edge I))) (hF : F.Nonempty) :
    ∃ S : ConcreteStage I, S.Finer R ∧
      ∀ o : LinearOrder S.Label, ∀ n, @AllExact S.Label (Space I) o _ S.openSet (originalInter F) n := by
  classical
  by_cases h : (originalInter F).Nonempty
  · obtain ⟨a,ha⟩ | ⟨e,W,hW⟩ := original_windows F hF h
    · refine ⟨R.synchronize a,R.enlarge_finer _,fun o n => ?_⟩
      letI := o
      rw [ha]
      exact R.synced_apex G O a n
    · refine ⟨R.omitBlock e,R.enlarge_finer _,fun o n => ?_⟩
      letI := o
      rw [hW]
      exact R.cleared_window G O e W n
  · refine ⟨R,⟨fun _ => Finset.Subset.refl _,fun _ V hV => ⟨V,hV,subset_rfl⟩⟩,?_⟩
    · intro o n
      letI := o
      rw [Set.not_nonempty_iff_eq_empty.mp h]
      exact AllExact.empty _ _

#print axioms Stage.synced_apex
#print axioms actual_b_prime_stages

end
end SerreFAC
