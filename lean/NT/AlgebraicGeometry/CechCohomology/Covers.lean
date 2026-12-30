import NT.AlgebraicGeometry.CechCohomology.Omissions

open Set Topology

namespace SerreFAC
noncomputable section
open scoped Classical

variable {I : Type*} [LinearOrder I] {Y : Type*} [TopologicalSpace Y] {D : Regions Y}

structure BoxBasis (Y : Type*) [TopologicalSpace Y] where
  family : Set (Set Y)
  open_box : ∀ {S}, S∈family → IsOpen S
  basis : ∀ {V : Set Y}, IsOpen V → ∀ y∈V, ∃ S∈family, y∈S ∧ S⊆V

structure IsCover {J X : Type*} [TopologicalSpace X] (U : J → Set X) : Prop where
  open_member : ∀ j, IsOpen (U j)
  covers : ∀ x : X, ∃ j, x∈U j

def Refines {J K X : Type*} (V : K → Set X) (U : J → Set X) : Prop :=
  ∀ k, ∃ j, V k ⊆ U j

theorem Refines.trans {J K L X : Type*} {U : J → Set X} {V : K → Set X} {W : L → Set X}
    (h₁ : Refines W V) (h₂ : Refines V U) : Refines W U := by
  intro l
  obtain ⟨k,hK⟩ := h₁ l
  obtain ⟨j,hJ⟩ := h₂ k
  exact ⟨j,hK.trans hJ⟩

def original (D : Regions Y) : Sum I (Edge I) → Set (PairSpace I D)
  | .inl a => PairSpace.originalApex a
  | .inr e => PairSpace.whole e

theorem original_cover : IsCover (original (I := I) D) := by
  refine ⟨?_,?_⟩
  · rintro (a|e)
    · exact PairSpace.originalApex_open a
    · exact PairSpace.whole_open e
  · intro x
    cases x with
    | apex a => exact ⟨.inl a,rfl⟩
    | point e y => exact ⟨.inr e,PairSpace.point_mem_whole.mpr rfl⟩

structure Stage (I : Type*) [LinearOrder I] (D : Regions Y) (B : BoxBasis Y) where
  omitted : Omissions I
  boxes : Edge I → Set (Set Y)
  sub : ∀ e, boxes e ⊆ B.family
  covers : ∀ e (y : Y), ∃ S∈boxes e, y∈S

variable {B : BoxBasis Y}

abbrev Stage.Label (R : Stage I D B) := Sum I (Σ e, ↥(R.boxes e))

def Stage.openSet (R : Stage I D B) : R.Label → Set (PairSpace I D)
  | .inl a => PairSpace.atOpen a (R.omitted a)
  | .inr ⟨e,S⟩ => PairSpace.block e S.val

theorem Stage.isCover (R : Stage I D B) : IsCover R.openSet := by
  refine ⟨?_,?_⟩
  · rintro (a|⟨e,⟨S,hS⟩⟩)
    · exact PairSpace.isOpen_atOpen a _
    · exact PairSpace.block_open e (B.open_box (R.sub e hS))
  · intro x
    cases x with
    | apex a => exact ⟨.inl a,rfl⟩
    | point e y =>
      obtain ⟨S,hS,hy⟩ := R.covers e y
      exact ⟨.inr ⟨e,⟨S,hS⟩⟩,⟨y,hy,rfl⟩⟩

def Stage.Finer (S R : Stage I D B) : Prop :=
  (∀ a, R.omitted a ⊆ S.omitted a) ∧ ∀ e V, V∈S.boxes e → ∃ U∈R.boxes e, V⊆U

theorem Stage.Finer.refines {S R : Stage I D B} (h : S.Finer R) :
    Refines S.openSet R.openSet := by
  rintro (a|⟨e,⟨V,hV⟩⟩)
  · exact ⟨.inl a,PairSpace.atOpen_anti a (h.1 a)⟩
  · obtain ⟨U,hU,hsub⟩ := h.2 e V hV
    exact ⟨.inr ⟨e,⟨U,hU⟩⟩,Set.image_mono hsub⟩

theorem Stage.directed (R S : Stage I D B) : ∃ T : Stage I D B, T.Finer R ∧ T.Finer S := by
  let boxes (e : Edge I) : Set (Set Y) := {Z∈B.family |
    ∃ V∈R.boxes e, ∃ U∈S.boxes e, Z⊆V∩U}
  let T : Stage I D B := {
    omitted := fun a => R.omitted a ∪ S.omitted a
    boxes := boxes
    sub := fun _ _ h => h.1
    covers := fun e y => by
      obtain ⟨V,hV,hyV⟩ := R.covers e y
      obtain ⟨U,hU,hyU⟩ := S.covers e y
      obtain ⟨Z,hZ,hyZ,hsub⟩ := B.basis ((B.open_box (R.sub e hV)).inter (B.open_box (S.sub e hU)))
        y ⟨hyV,hyU⟩
      exact ⟨Z,⟨hZ,V,hV,U,hU,hsub⟩,hyZ⟩ }
  refine ⟨T,⟨fun a => Finset.subset_union_left,?_⟩,⟨fun a => Finset.subset_union_right,?_⟩⟩
  · rintro e V ⟨_,S,hS,U,hU,h⟩
    exact ⟨S,hS,h.trans inter_subset_left⟩
  · rintro e V ⟨_,S,hS,U,hU,h⟩
    exact ⟨U,hU,h.trans inter_subset_right⟩

theorem Stage.cofinal {J : Type*} {V : J → Set (PairSpace I D)} (h : IsCover V) :
    ∃ R : Stage I D B, Refines R.openSet V := by
  have H (a : I) : ∃ F : Finset (Edge I), ∃ j, PairSpace.atOpen a F ⊆ V j := by
    obtain ⟨j,hj⟩ := h.covers (.apex a)
    obtain ⟨F,hF⟩ := (PairSpace.open_iff.mp (h.open_member j)).2 a hj
    exact ⟨F,j,hF⟩
  choose F k hk using H
  let boxes (e : Edge I) : Set (Set Y) := {U∈B.family | ∃ j, PairSpace.block e U ⊆ V j}
  let R : Stage I D B := {
    omitted := F
    boxes := boxes
    sub := fun _ _ h => h.1
    covers := fun e y => by
      obtain ⟨j,hj⟩ := h.covers (.point e y)
      obtain ⟨U,hU,hy,hsub⟩ := B.basis ((PairSpace.open_iff.mp (h.open_member j)).1 e) y hj
      refine ⟨U,⟨hU,j,?_⟩,hy⟩
      rintro _ ⟨t,ht,rfl⟩
      exact hsub ht }
  refine ⟨R,?_⟩
  rintro (a|⟨e,⟨U,hU⟩⟩)
  · exact ⟨k a,hk a⟩
  · exact hU.2

def Stage.enlarge (R : Stage I D B) (F : Omissions I) : Stage I D B :=
  {R with omitted := fun a => R.omitted a ∪ F a}

theorem Stage.enlarge_finer (R : Stage I D B) (F : Omissions I) : (R.enlarge F).Finer R :=
  ⟨fun _ => Finset.subset_union_left,fun _ V h => ⟨V,h,subset_rfl⟩⟩

def Stage.omitBlock (R : Stage I D B) (e : Edge I) : Stage I D B :=
  R.enlarge (fun _ => {e})

theorem Stage.omitBlock_clears (R : Stage I D B) (e : Edge I) (a : I) :
    Disjoint ((R.omitBlock e).openSet (Sum.inl a)) (PairSpace.whole e) := by
  apply Set.disjoint_left.mpr
  rintro x hx hx'
  cases x with
  | apex a' => exact PairSpace.apex_not_whole a' e hx'
  | point e' y =>
    have h := PairSpace.point_mem_whole.mp hx'
    subst e'
    exact hx.1 (Finset.mem_union_right _ (Finset.mem_singleton_self _))

def Stage.synchronize (R : Stage I D B) (a : I) : Stage I D B :=
  R.enlarge (fun b => if b=a then ∅ else R.omitted a)

theorem Stage.synchronize_at (R : Stage I D B) (a : I) :
    (R.synchronize a).omitted a=R.omitted a := by simp [Stage.synchronize,Stage.enlarge]

theorem Stage.synchronize_other (R : Stage I D B) {a b : I} (h : b≠a) {e : Edge I}
    (hE : e∈R.omitted a) : e∈(R.synchronize a).omitted b := by
  exact Finset.mem_union_right _ (by simpa [h] using hE)

#print axioms Stage.cofinal
#print axioms Stage.directed

end
end SerreFAC
