import Mathlib

open Set Topology

namespace SerreFAC
noncomputable section
open scoped Classical

structure Edge (I : Type*) [LT I] where
  lo : I
  hi : I
  ordered : lo < hi

namespace Edge
variable {I : Type*} [LinearOrder I]

theorem ext_endpoints {e f : Edge I} (h₁ : e.lo=f.lo) (h₂ : e.hi=f.hi) : e=f := by
  cases e; cases f; cases h₁; cases h₂; rfl

def Incident (e : Edge I) (a : I) : Prop := a=e.lo ∨ a=e.hi

def pair (a b : I) (h : a≠b) : Edge I :=
  if h : a<b then ⟨a,b,h⟩ else ⟨b,a,lt_of_le_of_ne (le_of_not_gt h) (Ne.symm ‹a≠b›)⟩

theorem pair_incident (a b : I) (h : a≠b) :
    (pair a b h).Incident a ∧ (pair a b h).Incident b := by
  unfold pair Incident
  split <;> simp

theorem unique {a b : I} (h : a≠b) {e f : Edge I}
    (ha : e.Incident a) (hb : e.Incident b) (ha' : f.Incident a) (hb' : f.Incident b) : e=f := by
  obtain ⟨el,eh,he⟩ := e
  obtain ⟨fl,fh,hf⟩ := f
  simp only [Incident] at ha hb ha' hb'
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb' <;>
    apply ext_endpoints <;> dsimp <;> grind

theorem pair_of_incident {a b : I} (h : a≠b) {e : Edge I}
    (ha : e.Incident a) (hb : e.Incident b) : e=pair a b h :=
  unique h ha hb (pair_incident a b h).1 (pair_incident a b h).2

end Edge

variable {I : Type*} [LinearOrder I] {Y : Type*}

structure Regions (Y : Type*) [TopologicalSpace Y] where
  B : Set Y
  C : Set Y
  Bplus : Set Y
  Cplus : Set Y
  B_open : IsOpen B
  C_open : IsOpen C
  Bplus_open : IsOpen Bplus
  Cplus_open : IsOpen Cplus
  B_le : B ⊆ Bplus
  C_le : C ⊆ Cplus

variable [TopologicalSpace Y] (D : Regions Y)

def onSide (L R : Set Y) (a : I) (e : Edge I) : Set Y :=
  if a=e.lo then L else if a=e.hi then R else ∅

abbrev smallSide (a : I) (e : Edge I) : Set Y := onSide D.B D.C a e
abbrev largeSide (a : I) (e : Edge I) : Set Y := onSide D.Bplus D.Cplus a e

omit [TopologicalSpace Y] in
@[simp] theorem onSide_lo (L R : Set Y) (e : Edge I) :
    onSide L R e.lo e = L := by simp [onSide]
omit [TopologicalSpace Y] in
@[simp] theorem onSide_hi (L R : Set Y) (e : Edge I) :
    onSide L R e.hi e = R := by simp [onSide,e.ordered.ne']

omit [TopologicalSpace Y] in
theorem onSide_of_not_incident (L R : Set Y) {e : Edge I} {a : I} (ha : ¬e.Incident a) :
    onSide L R a e=∅ := by
  simp only [Edge.Incident,not_or] at ha
  simp [onSide,ha.1,ha.2]

omit [TopologicalSpace Y] in
theorem incident_of_side {L R : Set Y} {a : I} {e : Edge I} {y : Y}
    (h : y∈onSide L R a e) : e.Incident a := by
  by_contra hn
  simp [onSide_of_not_incident L R hn] at h

theorem onSide_open {L R : Set Y} (hL : IsOpen L) (hR : IsOpen R) (a : I) (e : Edge I) :
    IsOpen (onSide L R a e) := by unfold onSide; split <;> first | assumption | split <;> simp_all

theorem side_mono (a : I) (e : Edge I) : smallSide D a e ⊆ largeSide D a e := by
  unfold smallSide largeSide onSide
  split <;> first | exact D.B_le | split <;> simp [D.C_le]

inductive PairSpace (I : Type*) [LinearOrder I] {Y : Type*} [TopologicalSpace Y]
    (D : Regions Y) where
  | apex (a : I)
  | point (e : Edge I) (y : Y)

variable {D}

namespace PairSpace

def block (e : Edge I) (S : Set Y) : Set (PairSpace I D) := point e '' S

def whole (e : Edge I) : Set (PairSpace I D) := block e univ

def atOpen (a : I) (F : Finset (Edge I)) : Set (PairSpace I D) :=
  {x | match x with
    | apex b => b=a
    | point e y => e∉F ∧ y∈smallSide D a e}

def originalApex (a : I) : Set (PairSpace I D) :=
  {x | match x with
    | apex b => b=a
    | point e y => y∈largeSide D a e}

@[simp] theorem point_mem_block {e f : Edge I} {y : Y} {S : Set Y} :
    point (D := D) f y ∈ block e S ↔ f=e ∧ y∈S := by
  constructor
  · rintro ⟨z,hz,h⟩
    cases h
    exact ⟨rfl,hz⟩
  · rintro ⟨rfl,hy⟩
    exact ⟨y,hy,rfl⟩

@[simp] theorem apex_not_block (a : I) (e : Edge I) (S : Set Y) :
    apex (D := D) a ∉ block e S := by
  rintro ⟨y,hy,h⟩
  cases h

@[simp] theorem point_mem_whole {e f : Edge I} {y : Y} :
    point (D := D) f y ∈ whole e ↔ f=e := by simp [whole]

@[simp] theorem apex_not_whole (a : I) (e : Edge I) :
    apex (D := D) a ∉ whole e := apex_not_block a e _

@[simp] theorem apex_mem_atOpen {a b : I} {F : Finset (Edge I)} :
    apex (D := D) a ∈ atOpen b F ↔ a=b := Iff.rfl
@[simp] theorem point_mem_atOpen {a : I} {e : Edge I} {y : Y} {F : Finset (Edge I)} :
    point (D := D) e y ∈ atOpen a F ↔ e∉F ∧ y∈smallSide D a e := Iff.rfl
@[simp] theorem apex_mem_original {a b : I} :
    apex (D := D) a ∈ originalApex b ↔ a=b := Iff.rfl
@[simp] theorem point_mem_original {a : I} {e : Edge I} {y : Y} :
    point (D := D) e y ∈ originalApex a ↔ y∈largeSide D a e := Iff.rfl

theorem atOpen_anti (a : I) {F G : Finset (Edge I)} (h : F ⊆ G) :
    atOpen (D := D) a G ⊆ atOpen a F := by
  intro x hx
  cases x
  · exact hx
  · exact ⟨fun he => hx.1 (h he),hx.2⟩

theorem atOpen_le_original (a : I) (F : Finset (Edge I)) :
    atOpen (D := D) a F ⊆ originalApex a := by
  intro x hx
  cases x
  · exact hx
  · exact side_mono D _ _ hx.2

def PairOpen (S : Set (PairSpace I D)) : Prop :=
  (∀ e : Edge I, IsOpen ((point e) ⁻¹' S)) ∧
  (∀ a : I, apex a∈S → ∃ F : Finset (Edge I), atOpen a F ⊆ S)

instance : TopologicalSpace (PairSpace I D) where
  IsOpen := PairOpen
  isOpen_univ := ⟨fun _ => isOpen_univ,fun _ _ => ⟨∅,subset_univ _⟩⟩
  isOpen_inter := by
    intro S T hS hT
    refine ⟨fun e => (hS.1 e).inter (hT.1 e),?_⟩
    intro a h
    obtain ⟨F,hF⟩ := hS.2 a h.1
    obtain ⟨G,hG⟩ := hT.2 a h.2
    exact ⟨F∪G,subset_inter ((atOpen_anti a Finset.subset_union_left).trans hF)
      ((atOpen_anti a Finset.subset_union_right).trans hG)⟩
  isOpen_sUnion := by
    intro S hs
    refine ⟨fun e => ?_,?_⟩
    · have h : (point e) ⁻¹' ⋃₀ S = ⋃ T : S, (point e) ⁻¹' (T:Set (PairSpace I D)) := by
        ext y; simp
      rw [h]
      exact isOpen_iUnion fun T => (hs _ T.property).1 e
    · rintro a ⟨T,hTS,haT⟩
      obtain ⟨F,hF⟩ := (hs _ hTS).2 a haT
      exact ⟨F,hF.trans (subset_sUnion_of_mem hTS)⟩

theorem open_iff {S : Set (PairSpace I D)} : IsOpen S ↔ PairOpen S := Iff.rfl

theorem continuous_point (e : Edge I) : Continuous (point (D := D) e) :=
  continuous_def.mpr fun _ hs => (open_iff.mp hs).1 e

theorem block_open (e : Edge I) {S : Set Y} (hs : IsOpen S) :
    IsOpen (block (D := D) e S) := by
  apply open_iff.mpr
  refine ⟨fun f => ?_,fun a ha => False.elim (apex_not_block a e S ha)⟩
  by_cases h : f=e
  · simpa [preimage,h] using hs
  · have H : point (D := D) f ⁻¹' block e S = ∅ := by ext y; simp [h]
    rw [H]; exact isOpen_empty

theorem whole_open (e : Edge I) : IsOpen (whole (D := D) e) :=
  block_open e isOpen_univ

theorem whole_closed (e : Edge I) : IsClosed (whole (D := D) e) := by
  rw [← isOpen_compl_iff]
  apply open_iff.mpr
  refine ⟨fun f => ?_, fun a _ => ⟨{e},?_⟩⟩
  · have H : point (D := D) f ⁻¹' (whole e)ᶜ = if f=e then ∅ else univ := by
      by_cases h : f=e <;> ext y <;> simp [h]
    rw [H]; split <;> simp
  · intro x hx
    cases x with
    | apex b => exact apex_not_whole _ _
    | point f y =>
      simp only [mem_compl_iff,point_mem_whole]
      exact fun he => hx.1 (Finset.mem_singleton.mpr he)

theorem isOpen_atOpen (a : I) (F : Finset (Edge I)) : IsOpen (atOpen (D := D) a F) := by
  apply open_iff.mpr
  refine ⟨fun e => ?_,fun b hb => ?_⟩
  · have H : point (D := D) e ⁻¹' atOpen a F = if e∈F then ∅ else smallSide D a e := by
      by_cases h : e∈F <;> ext y <;> simp [h]
    rw [H]
    split
    · exact isOpen_empty
    · exact onSide_open D.B_open D.C_open _ _
  · have h : b=a := hb
    subst b
    exact ⟨F,subset_rfl⟩

theorem originalApex_open (a : I) : IsOpen (originalApex (D := D) a) := by
  apply open_iff.mpr
  exact ⟨fun e => onSide_open D.Bplus_open D.Cplus_open a e,
    fun b hb => by
      have h : b=a := hb
      subst b
      exact ⟨∅,atOpen_le_original a _⟩⟩

theorem apex_inter_subset {a b : I} (h : a≠b) :
    originalApex (D := D) a ∩ originalApex b ⊆ whole (Edge.pair a b h) := by
  intro x hx
  cases x with
  | apex t => exact (h (hx.1.symm.trans hx.2)).elim
  | point e y =>
    exact point_mem_whole.mpr
      (Edge.pair_of_incident h (incident_of_side hx.1) (incident_of_side hx.2))

theorem hausdorff [T2Space Y] : T2Space (PairSpace I D) := by
  refine ⟨fun x y h => ?_⟩
  cases x with
  | apex a =>
    cases y with
    | apex b =>
      have h' : a≠b := fun he => h (congrArg apex he)
      let e := Edge.pair a b h'
      refine ⟨atOpen a {e},atOpen b {e},isOpen_atOpen _ _,isOpen_atOpen _ _,rfl,rfl,?_⟩
      apply Set.disjoint_left.mpr
      intro x hx hy
      have hz := apex_inter_subset h'
        ⟨atOpen_le_original a _ hx,atOpen_le_original b _ hy⟩
      cases x with
      | apex c => exact apex_not_whole c _ hz
      | point f t => exact hx.1 (Finset.mem_singleton.mpr (point_mem_whole.mp hz))
    | point e z =>
      exact ⟨(whole e)ᶜ,whole e,(whole_closed e).isOpen_compl,whole_open _,apex_not_whole _ _,
        point_mem_whole.mpr rfl,disjoint_compl_left⟩
  | point e z =>
    cases y with
    | apex a =>
      exact ⟨whole e,(whole e)ᶜ,whole_open _,(whole_closed e).isOpen_compl,point_mem_whole.mpr rfl,
        apex_not_whole _ _,disjoint_compl_right⟩
    | point f t =>
      by_cases he : e=f
      · subst f
        have hz : z≠t := fun he => h (congrArg (point e) he)
        obtain ⟨S,T,hS,hT,hs,ht,hd⟩ := t2_separation hz
        refine ⟨block e S,block e T,block_open _ hS,block_open _ hT,⟨z,hs,rfl⟩,⟨t,ht,rfl⟩,?_⟩
        apply Set.disjoint_left.mpr
        rintro x ⟨u,hu,rfl⟩ hx
        exact Set.disjoint_left.mp hd hu (point_mem_block.mp hx).2
      · refine ⟨whole e,whole f,whole_open _,whole_open _,point_mem_whole.mpr rfl,point_mem_whole.mpr rfl,?_⟩
        apply Set.disjoint_left.mpr
        intro x hx hy
        cases x with
        | apex a => exact apex_not_whole _ _ hx
        | point g z => exact he ((point_mem_whole.mp hx).symm.trans (point_mem_whole.mp hy))

#print axioms PairSpace.hausdorff

end PairSpace
end
end SerreFAC
