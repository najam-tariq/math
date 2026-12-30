import NT.AlgebraicGeometry.CechCohomology.Covers
import NT.AlgebraicGeometry.CechCohomology.BlockGeometry
import NT.AlgebraicGeometry.CechCohomology.DegreeOne

open Set Topology
open scoped Classical

namespace SerreFAC
noncomputable section

variable {I : Type*} [LinearOrder I]

abbrev Space (I : Type*) [LinearOrder I] := PairSpace I Block.regions

def originalInter (S : Finset (Sum I (Edge I))) : Set (Space I) :=
  {x | ∀ j∈S, x∈original Block.regions j}

inductive BlockWindow
  | all
  | left
  | right
  | shared

def BlockWindow.carrier : BlockWindow → Set Block.Cylinder
  | .all => univ
  | .left => Block.Bplus
  | .right => Block.Cplus
  | .shared => Block.Aplus

theorem original_windows (S : Finset (Sum I (Edge I))) (hn : S.Nonempty)
    (h : (originalInter S).Nonempty) :
    (∃ a, originalInter S = PairSpace.originalApex a) ∨
    ∃ (e : Edge I) (W : BlockWindow), originalInter S = PairSpace.block e W.carrier := by
  by_cases hex : ∃ a : I, PairSpace.apex (D := Block.regions) a∈originalInter S
  · obtain ⟨a,ha⟩ := hex
    left
    have hs (j : Sum I (Edge I)) (hj : j∈S) : j=Sum.inl a := by
      have hh := ha j hj
      cases j with
      | inl b => exact congrArg Sum.inl (PairSpace.apex_mem_original.mp hh).symm
      | inr e => exact (PairSpace.apex_not_whole a e hh).elim
    obtain ⟨j,hj⟩ := hn
    have hm := hs j hj
    refine ⟨a,Set.Subset.antisymm ?_ ?_⟩
    · intro x hx
      have hh := hx j hj
      rw [hm] at hh
      exact hh
    · intro x hx j hj
      rw [hs j hj]
      exact hx
  · right
    obtain ⟨x,hx⟩ := h
    cases x with
    | apex a => exact (hex ⟨a,hx⟩).elim
    | point e y =>
      let l : Sum I (Edge I) := .inl e.lo
      let r : Sum I (Edge I) := .inl e.hi
      let s : Sum I (Edge I) := .inr e
      have hlist (j : Sum I (Edge I)) (hj : j∈S) : j=l ∨ j=r ∨ j=s := by
        have hh := hx j hj
        cases j with
        | inl a =>
          obtain h | h := incident_of_side (PairSpace.point_mem_original.mp hh)
          · exact Or.inl (congrArg Sum.inl h)
          · exact Or.inr (Or.inl (congrArg Sum.inl h))
        | inr f => exact Or.inr (Or.inr (congrArg Sum.inr
          (PairSpace.point_mem_whole.mp (show PairSpace.point e y∈PairSpace.whole f from hh)).symm))
      have hwhole : originalInter S ⊆ PairSpace.whole e := by
        intro v hv
        by_cases hs : s∈S
        · exact hv s hs
        · have hL : l∈S := by
            by_contra hl
            apply hex
            refine ⟨e.hi,?_⟩
            intro j hj
            obtain hh | hh | hh := hlist j hj
            · exact (hl (hh ▸ hj)).elim
            · exact hh.symm ▸ (show PairSpace.apex e.hi ∈ original Block.regions r from rfl)
            · exact (hs (hh ▸ hj)).elim
          have hR : r∈S := by
            by_contra hr
            apply hex
            refine ⟨e.lo,?_⟩
            intro j hj
            obtain hh | hh | hh := hlist j hj
            · exact hh.symm ▸ (show PairSpace.apex e.lo ∈ original Block.regions l from rfl)
            · exact (hr (hh ▸ hj)).elim
            · exact (hs (hh ▸ hj)).elim
          have hir := PairSpace.apex_inter_subset e.ordered.ne ⟨hv l hL,hv r hR⟩
          have hep := Edge.pair_of_incident e.ordered.ne
            (e := e) (Or.inl rfl) (Or.inr rfl)
          rwa [← hep] at hir
      have hcoord (z : Block.Cylinder) :
          PairSpace.point (D := Block.regions) e z∈originalInter S ↔
          (l∈S → z∈Block.Bplus) ∧ (r∈S → z∈Block.Cplus) := by
        constructor
        · intro hz
          refine ⟨fun hl => ?_,fun hr => ?_⟩
          · have H : PairSpace.point e z ∈ PairSpace.originalApex (D := Block.regions) e.lo := hz l hl
            simpa only [onSide_lo,Block.regions] using (PairSpace.point_mem_original.mp H)
          · have H : PairSpace.point e z ∈ PairSpace.originalApex (D := Block.regions) e.hi := hz r hr
            simpa only [onSide_hi,Block.regions] using (PairSpace.point_mem_original.mp H)
        · rintro ⟨hL,hR⟩ j hj
          obtain hh | hh | hh := hlist j hj
          · subst j
            change PairSpace.point e z ∈ PairSpace.originalApex (D := Block.regions) e.lo
            apply PairSpace.point_mem_original.mpr
            simpa only [onSide_lo,Block.regions] using hL hj
          · subst j
            change PairSpace.point e z ∈ PairSpace.originalApex (D := Block.regions) e.hi
            apply PairSpace.point_mem_original.mpr
            simpa only [onSide_hi,Block.regions] using hR hj
          · subst j
            exact PairSpace.point_mem_whole.mpr rfl
      have lift (W : BlockWindow) (H : ∀ z, PairSpace.point (D := Block.regions) e z∈originalInter S
          ↔ z∈W.carrier) : originalInter S=PairSpace.block e W.carrier := by
        ext v
        cases v with
        | apex a =>
          exact iff_of_false (fun ha => hex ⟨a,ha⟩) (PairSpace.apex_not_block a e _)
        | point f z =>
          by_cases he : f=e
          · subst f; simpa using H z
          · exact iff_of_false (fun h => he (PairSpace.point_mem_whole.mp (hwhole h)))
              (fun hh => he (PairSpace.point_mem_block.mp hh).1)
      by_cases hl : l∈S <;> by_cases hr : r∈S
      · refine ⟨e,.shared,lift .shared fun z => ?_⟩
        rw [hcoord,show BlockWindow.carrier .shared = Block.Bplus∩Block.Cplus from
          Block.Bplus_inter_Cplus.symm]
        simp [hl,hr]
      · exact ⟨e,.left,lift .left fun z => by simp [hcoord,hl,hr,BlockWindow.carrier]⟩
      · exact ⟨e,.right,lift .right fun z => by simp [hcoord,hl,hr,BlockWindow.carrier]⟩
      · exact ⟨e,.all,lift .all fun z => by simp [hcoord,hl,hr,BlockWindow.carrier]⟩

theorem whole_pieces {Y : Type*} [TopologicalSpace Y] {D : Regions Y} :
    Cech.Pieces (fun e : Edge I => PairSpace.whole (D := D) e) := by
  refine ⟨PairSpace.whole_open,fun e f h => Set.disjoint_left.mpr ?_⟩
  intro x hx hy
  cases x with
  | apex a => exact PairSpace.apex_not_whole a e hx
  | point g y => exact h ((PairSpace.point_mem_whole.mp hx).symm.trans (PairSpace.point_mem_whole.mp hy))

variable {Y : Type*} [TopologicalSpace Y] {D : Regions Y} {B : BoxBasis Y}

theorem Stage.apex_unique (R : Stage I D B) {a : I} {j : R.Label}
    (h : PairSpace.apex a∈R.openSet j) : j=Sum.inl a := by
  cases j with
  | inl b => exact congrArg Sum.inl (PairSpace.apex_mem_atOpen.mp h).symm
  | inr t => exact (PairSpace.apex_not_block a t.1 _ h).elim

theorem original_apex_unique {a : I} {j : Sum I (Edge I)}
    (h : PairSpace.apex (D := D) a∈original D j) : j=Sum.inl a := by
  cases j with
  | inl b => exact congrArg Sum.inl (PairSpace.apex_mem_original.mp h).symm
  | inr e => exact (PairSpace.apex_not_whole a e h).elim

theorem tuples_covered {J : Type*} [LinearOrder J] (U : J → Set (PairSpace I D))
    (unique : ∀ {a j k}, PairSpace.apex a∈U j → PairSpace.apex a∈U k → j=k)
    {n : ℕ} (A : Set (PairSpace I D)) (t : Cech.Tuple J (n+1)) :
    ∀ x∈Cech.domain U t∩A, ∃ e, x∈PairSpace.whole e := by
  intro x hx
  cases x with
  | apex a =>
    have h := unique (hx.1 (0 : Fin (n+1+1))) (hx.1 1)
    have hf := t.property.injective h
    simp at hf
  | point e y => exact ⟨e,PairSpace.point_mem_whole.mpr rfl⟩

theorem Stage.positiveTuple (R : Stage I D B) [LinearOrder R.Label] {n : ℕ}
    (A : Set (PairSpace I D)) (t : Cech.Tuple R.Label (n+1)) :
    ∀ x∈Cech.domain R.openSet t∩A, ∃ e, x∈PairSpace.whole e :=
  tuples_covered _ (fun h h' => (R.apex_unique h).trans (R.apex_unique h').symm) A t

theorem Stage.restrictedHigher (R : Stage I D B) [LinearOrder R.Label]
    (A : Set (PairSpace I D)) (n : ℕ)
    (hLocal : ∀ e, Cech.AllExact R.openSet (A∩PairSpace.whole e) (n+1)) :
    Cech.AllExact R.openSet A (n+1) :=
  Cech.exact_by_blocks whole_pieces (R.positiveTuple A) (R.positiveTuple A) hLocal

theorem Stage.other_members (R : Stage I D B) (a : I) (j : R.Label) (h : j≠Sum.inl a) :
    ∀ x∈R.openSet j∩PairSpace.originalApex a, ∃ e, x∈PairSpace.whole e := by
  rintro x ⟨hx,ha⟩
  cases x with
  | apex b =>
    exact (h ((R.apex_unique hx).trans (congrArg Sum.inl (PairSpace.apex_mem_original.mp ha)))).elim
  | point e y => exact ⟨e,PairSpace.point_mem_whole.mpr rfl⟩

theorem Block.small_preconn (a : I) (e : Edge I) :
    IsPreconnected (smallSide Block.regions a e) := by
  change IsPreconnected (onSide Block.B Block.C a e)
  by_cases h₁ : a=e.lo
  · rw [h₁,onSide_lo]
    letI := Block.regions_contractible.1
    exact isPreconnected_iff_preconnectedSpace.mpr inferInstance
  · by_cases h₂ : a=e.hi
    · rw [h₂,onSide_hi]
      letI := Block.regions_contractible.2.1
      exact isPreconnected_iff_preconnectedSpace.mpr inferInstance
    · rw [onSide_of_not_incident _ _ (fun h => h.elim h₁ h₂)]
      exact isPreconnected_empty

/-- On the unique label through the exceptional point, each
block portion is empty or the connected narrow tail. -/
theorem Stage.special_in_block {B : BoxBasis Block.Cylinder}
    (R : Stage I Block.regions B) (a : I) (e : Edge I) :
    IsPreconnected (R.openSet (Sum.inl a) ∩ (PairSpace.originalApex a ∩ PairSpace.whole e)) := by
  have he : R.openSet (Sum.inl a) ∩ (PairSpace.originalApex a ∩ PairSpace.whole e) =
      if e∈R.omitted a then ∅ else PairSpace.block e (smallSide Block.regions a e) := by
    ext x
    cases x with
    | apex b => by_cases hb : e∈R.omitted a <;> simp [hb]
    | point f y =>
      by_cases hf : f=e
      · subst f
        by_cases h : e∈R.omitted a
        · simp [Stage.openSet,h]
        · simp only [Stage.openSet,mem_inter_iff,PairSpace.point_mem_atOpen,
            PairSpace.point_mem_original,PairSpace.point_mem_whole,not_false_eq_true,h,
            if_false,true_and,and_true,PairSpace.point_mem_block]
          exact ⟨And.left,fun h => ⟨h,side_mono Block.regions a e h⟩⟩
      · by_cases hh : e∈R.omitted a <;> simp [hf,hh]
  rw [he]
  split
  · exact isPreconnected_empty
  · exact (Block.small_preconn a e).image _ ((PairSpace.continuous_point e).continuousOn)

theorem Stage.restrictedOne {B : BoxBasis Block.Cylinder} (R : Stage I Block.regions B)
    [LinearOrder R.Label] (a : I)
    (hLocal : ∀ e, Cech.AllExact R.openSet (PairSpace.originalApex a∩PairSpace.whole e) 0) :
    Cech.AllExact R.openSet (PairSpace.originalApex a) 0 :=
  Cech.exact_one_by_blocks whole_pieces (Sum.inl a) (R.other_members a)
    (R.positiveTuple _) (R.special_in_block a) hLocal

#print axioms original_windows
#print axioms Stage.restrictedHigher
#print axioms Stage.restrictedOne

end
end SerreFAC
