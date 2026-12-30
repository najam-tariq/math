import NT.Shared.EndRepresentations.Book

open Set Topology Filter

namespace FGEnds
namespace Rep

variable {P Q G H : Type*} [Group G] [Group H]

def IsConjugate (a b : Rep P G) : Prop := ∃ g : G, a.conjugated g = b

@[simp] theorem conjugated_one (a : Rep P G) : a.conjugated 1 = a := by
  apply Subtype.ext
  funext i
  exact one_conjugate _

theorem conjugated_comp (a : Rep P G) (g h : G) :
    (a.conjugated h).conjugated g = a.conjugated (g*h) := by
  apply Subtype.ext
  funext i
  exact conjugate_comp _ _ _

def conjSetoid (P G : Type*) [Group G] : Setoid (Rep P G) where
  r := IsConjugate
  iseqv :=
    ⟨fun a => ⟨1,conjugated_one a⟩,fun {a b} ⟨g,h⟩ => ⟨g⁻¹,by
      rw [← h,conjugated_comp,inv_mul_cancel,conjugated_one]⟩,
    fun {a b c} ⟨g,h⟩ ⟨i,j⟩ => ⟨i*g,by rw [← conjugated_comp,h,j]⟩⟩

abbrev ConjClass (P G : Type*) [Group G] := Quotient (conjSetoid P G)

def cls (a : Rep P G) : ConjClass P G := @Quotient.mk' (Rep P G) (conjSetoid P G) a

theorem cls_eq {a b : Rep P G} : cls a = cls b ↔ IsConjugate a b := @Quotient.eq (Rep P G) (conjSetoid P G) a b

def restrictClass (k : P → Q) : ConjClass Q G → ConjClass P G :=
  Quotient.map (fun r => r.pull k) (by
    rintro a b ⟨g,h⟩
    exact ⟨g,by rw [← pull_conjugated,h]⟩)

@[simp] theorem restrictClass_cls (k : P → Q) (r : Rep Q G) :
    restrictClass k (cls r) = cls (r.pull k) := rfl

variable [TopologicalSpace G] [TopologicalSpace H]

/-- Continuity in marked generator values is exactly the subtype
topology from the finite tuple of values. -/
theorem continuous_of_coord {X : Type*} [TopologicalSpace X] (f : X → Rep P G)
    (h : ∀ i, Continuous fun x => (f x).val i) : Continuous f :=
  continuous_induced_rng.mpr (continuous_pi h)

theorem coord_continuous (i : Gen P) : Continuous fun r : Rep P G => r.val i :=
  (continuous_apply i).comp continuous_subtype_val

theorem continuous_pull (k : P → Q) : Continuous (fun r : Rep Q G => r.pull k) := by
  apply continuous_of_coord
  intro i
  exact coord_continuous _

theorem continuous_pair : Continuous (fun p : Rep P G × Rep P H => p.1.pair p.2) := by
  apply continuous_of_coord
  intro i
  exact ((coord_continuous i).comp continuous_fst).prodMk ((coord_continuous i).comp continuous_snd)

theorem continuous_post (f : G →* H) (h : Continuous f) :
    Continuous (fun r : Rep P G => r.post f) := by
  apply continuous_of_coord
  intro i
  exact h.comp (coord_continuous i)

theorem continuous_cls : Continuous (cls : Rep P G → ConjClass P G) :=
  @continuous_quotient_mk' (Rep P G) _ (conjSetoid P G)

variable [IsTopologicalGroup G]

/-- The finite generator topology is also the pointwise topology on
all marked word evaluations. -/
theorem continuous_eval (w : BookGroup P) : Continuous (fun r : Rep P G => r.eval w) := by
  obtain ⟨w,rfl⟩ := PresentedGroup.mk_surjective (rels P) w
  induction w using FreeGroup.induction_on with
  | C1 =>
    simpa only [map_one] using (continuous_const : Continuous (fun _ : Rep P G => (1 : G)))
  | of i =>
    change Continuous (fun r : Rep P G => r.eval (generator i))
    simpa only [eval_generator] using (coord_continuous (G := G) i)
  | inv_of i ih =>
    simpa only [map_inv] using ih.inv
  | mul x y ihx ihy =>
    simpa only [map_mul] using ihx.mul ihy

theorem continuous_iff_words {X : Type*} [TopologicalSpace X] (f : X → Rep P G) :
    Continuous f ↔ ∀ w, Continuous (fun t => (f t).eval w) := by
  constructor
  · intro h w
    exact (continuous_eval w).comp h
  · intro h
    apply continuous_of_coord
    intro i
    simpa only [eval_generator] using h (generator i)

theorem continuous_conjugated (g : G) : Continuous (fun r : Rep P G => r.conjugated g) := by
  apply continuous_of_coord
  intro i
  exact (continuous_const.mul (coord_continuous i)).mul continuous_const

theorem cls_open : IsOpenMap (cls : Rep P G → ConjClass P G) := by
  intro s hs
  have hq : IsQuotientMap (cls : Rep P G → ConjClass P G) :=
    @isQuotientMap_quotient_mk' (Rep P G) _ (conjSetoid P G)
  apply hq.isOpen_preimage.mp
  have h : cls ⁻¹' (cls '' s) = ⋃ g : G, (fun r : Rep P G => r.conjugated g) ⁻¹' s := by
    ext a
    constructor
    · rintro ⟨b,hb,hba⟩
      obtain ⟨g,h⟩ := cls_eq.mp hba.symm
      exact Set.mem_iUnion.mpr ⟨g,show a.conjugated g ∈ s from h.symm ▸ hb⟩
    · intro ha
      obtain ⟨g,hg⟩ := Set.mem_iUnion.mp ha
      exact ⟨a.conjugated g,hg,cls_eq.mpr ⟨g⁻¹,by
        rw [conjugated_comp,inv_mul_cancel,conjugated_one]⟩⟩
  rw [h]
  exact isOpen_iUnion (fun g => hs.preimage (continuous_conjugated g))

end Rep

open Rep

variable {P Q G H : Type*} [Group G] [Group H]
variable [TopologicalSpace G] [TopologicalSpace H]

def discreteFaithful (r : Rep P G) : Prop :=
  Function.Injective r.eval ∧ DiscreteTopology (Set.range r.eval)

def stableDF (P G : Type*) [Group G] [TopologicalSpace G] : Set (Rep P G) :=
  interior {r | discreteFaithful r}

theorem df_of_first (r : Rep P (G × H))
    (h : discreteFaithful (r.post (MonoidHom.fst G H))) : discreteFaithful r := by
  constructor
  · intro a b hab
    apply h.1
    have hh := congrArg Prod.fst hab
    change (r.post (MonoidHom.fst G H)).eval a = (r.post (MonoidHom.fst G H)).eval b
    rw [eval_post]
    exact hh
  · haveI := h.2
    let f : Set.range r.eval → Set.range (r.post (MonoidHom.fst G H)).eval := fun x =>
      ⟨x.val.1,by
        obtain ⟨a,ha⟩ := x.property
        exact ⟨a,by rw [eval_post]; exact congrArg Prod.fst ha⟩⟩
    have hc : Continuous f := continuous_fst.comp continuous_subtype_val |>.subtype_mk _
    have hi : Function.Injective f := by
      rintro ⟨a,⟨x,rfl⟩⟩ ⟨b,⟨y,rfl⟩⟩ he
      have hh : (r.post (MonoidHom.fst G H)).eval x = (r.post (MonoidHom.fst G H)).eval y :=
        by rw [eval_post]; exact congrArg Subtype.val he
      exact Subtype.ext (congrArg r.eval (h.1 hh))
    exact DiscreteTopology.of_continuous_injective hc hi

theorem stable_of_first (r : Rep P (G × H))
    (h : r.post (MonoidHom.fst G H) ∈ stableDF P G) :
    r ∈ stableDF P (G × H) := by
  let f := fun x : Rep P (G × H) => x.post (MonoidHom.fst G H)
  apply mem_interior_iff_mem_nhds.mpr
  have ho : IsOpen (f ⁻¹' stableDF P G) :=
    isOpen_interior.preimage (continuous_post _ continuous_fst)
  apply Filter.mem_of_superset (ho.mem_nhds h)
  intro a ha
  have hs : a.post (MonoidHom.fst G H) ∈ stableDF P G := ha
  have hd : a.post (MonoidHom.fst G H) ∈ {v : Rep P G | discreteFaithful v} := interior_subset hs
  exact df_of_first a hd

theorem stable_pair {r : Rep P G} (h : r ∈ stableDF P G) (s : Rep P H) :
    r.pair s ∈ stableDF P (G × H) := stable_of_first _ h

theorem pair_joined {x : Rep P G} {a b : Rep P H}
    (h : x ∈ stableDF P G) (j : Joined a b) :
    JoinedIn (stableDF P (G × H)) (x.pair a) (x.pair b) := by
  obtain ⟨p⟩ := j
  let f := fun r : Rep P H => x.pair r
  have hc : Continuous f := continuous_pair.comp (continuous_const.prodMk continuous_id)
  exact ⟨p.map hc,fun _ => stable_pair h _⟩

theorem diagonal_joined {x y : Rep P G} (h : JoinedIn (stableDF P G) x y) :
    JoinedIn (stableDF P (G × G)) (x.pair x) (y.pair y) := by
  obtain ⟨p,hp⟩ := h
  let f := fun r : Rep P G => r.pair r
  have hc : Continuous f := continuous_pair.comp (continuous_id.prodMk continuous_id)
  exact ⟨p.map hc,fun t => stable_pair (hp t) _⟩

/-- The interior of the connected component of discrete-faithful marked
local systems modulo conjugation, based at a prescribed class. -/
def deformation (a : ConjClass P G) : Set (ConjClass P G) :=
  interior (connectedComponentIn (cls '' {r : Rep P G | discreteFaithful r}) a)

theorem deformation_of_open_path [IsTopologicalGroup G] [LocPathConnectedSpace (Rep P G)]
    {a b : Rep P G} (h : JoinedIn (stableDF P G) a b) : cls b ∈ deformation (cls a) := by
  let U := pathComponentIn (stableDF P G) a
  have ho : IsOpen U := isOpen_interior.pathComponentIn a
  have ha : a ∈ U := mem_pathComponentIn_self h.source_mem
  have hu : IsPreconnected (cls '' U) :=
    (IsPathConnected.isConnected (isPathConnected_pathComponentIn h.source_mem)).2.image
      _ continuous_cls.continuousOn
  have hsub : cls '' U ⊆ cls '' {r : Rep P G | discreteFaithful r} :=
    Set.image_mono (pathComponentIn_subset.trans interior_subset)
  have hinc := hu.subset_connectedComponentIn (Set.mem_image_of_mem cls ha) hsub
  change cls b ∈ interior _
  exact mem_interior_iff_mem_nhds.mpr <|
    Filter.mem_of_superset ((cls_open _ ho).mem_nhds (Set.mem_image_of_mem cls h)) hinc

#print axioms deformation_of_open_path
end FGEnds
