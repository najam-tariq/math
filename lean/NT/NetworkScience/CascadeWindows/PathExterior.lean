import NT.NetworkScience.CascadeWindows.EdgeCounts
import NT.NetworkScience.CascadeWindows.FirstRound

open Set Finset SimpleGraph
open scoped BigOperators

namespace Watts

variable {V : Type*} {m : ℕ}

/-- The unordered edges of a labelled simple path of length m+1. -/
def pathEdge (f : Fin (m+2) ↪ V) (i : Fin (m+1)) : Sym2 V :=
  s(f i.castSucc, f i.succ)

theorem pathEdge_injective (f : Fin (m+2) ↪ V) : Function.Injective (pathEdge f) := by
  intro i j h
  change s(f i.castSucc, f i.succ) = s(f j.castSucc, f j.succ) at h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h₁,_⟩|⟨h₁,h₂⟩
  · have hv := congrArg (fun t : Fin (m+2) => t.val) (f.injective h₁)
    exact Fin.ext hv
  · have ha : i.val=j.val+1 := congrArg Fin.val (f.injective h₁)
    have hb : i.val+1=j.val := congrArg Fin.val (f.injective h₂)
    omega

def pathEdges (f : Fin (m+2) ↪ V) : Finset (Sym2 V) :=
  Finset.univ.map ⟨pathEdge f,pathEdge_injective f⟩

theorem mem_pathEdges_iff (f : Fin (m+2) ↪ V) (e : Sym2 V) :
    e∈pathEdges f ↔ ∃ i : Fin (m+1), pathEdge f i=e := by
  simp [pathEdges]

@[simp] theorem pathEdges_card (f : Fin (m+2) ↪ V) :
    (pathEdges f).card=m+1 := by simp [pathEdges]

theorem pathEdges_nondiag (f : Fin (m+2) ↪ V) :
    ∀ e∈pathEdges f, ¬e.IsDiag := by
  intro e he
  obtain ⟨i,rfl⟩ := (mem_pathEdges_iff f e).mp he
  rw [pathEdge,Sym2.mk_isDiag_iff]
  intro h
  have heq : i.val=i.val+1 := congrArg Fin.val (f.injective h)
  omega

/-- First and last labels are excluded from the threshold tests. -/
def pathInterior (f : Fin (m+2) ↪ V) : Fin m ↪ V :=
  ((Fin.succEmb m).trans Fin.castSuccEmb).trans f

@[simp] theorem pathInterior_apply (f : Fin (m+2) ↪ V) (i : Fin m) :
    pathInterior f i = f i.succ.castSucc := rfl

section Finite

variable [Fintype V] [DecidableEq V] (f : Fin (m+2) ↪ V)

def outsidePath : Finset V := Finset.univ \ Finset.univ.image f

theorem mem_outsidePath_iff (x : V) :
    x∈outsidePath f ↔ ∀ i, x≠f i := by
  simp [outsidePath,eq_comm]

@[simp] theorem not_label_mem_outsidePath (i : Fin (m+2)) : f i ∉ outsidePath f :=
  fun h => (mem_outsidePath_iff f _).mp h i rfl

@[simp] theorem outsidePath_card : (outsidePath f).card=Fintype.card V-(m+2) := by
  unfold outsidePath
  rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ f.injective]
  simp

def exteriorEdges (i : Fin m) : Finset (Sym2 V) :=
  (outsidePath f).map (Sym2.mkEmbedding (pathInterior f i))

theorem mem_exteriorEdges_iff (i : Fin m) (e : Sym2 V) :
    e ∈ exteriorEdges f i ↔ ∃ x∈outsidePath f, s(pathInterior f i,x)=e := by
  exact Finset.mem_map

@[simp] theorem exteriorEdges_card (i : Fin m) :
    (exteriorEdges f i).card=Fintype.card V-(m+2) := by simp [exteriorEdges]

theorem pathEdges_disjoint_exterior (i : Fin m) :
    Disjoint (pathEdges f) (exteriorEdges f i) := by
  apply Finset.disjoint_left.mpr
  intro e h₁ h₂
  obtain ⟨j,rfl⟩ := (mem_pathEdges_iff f e).mp h₁
  obtain ⟨x,hx,he⟩ := (mem_exteriorEdges_iff f i _).mp h₂
  change s(pathInterior f i,x) = s(f j.castSucc,f j.succ) at he
  rw [Sym2.eq_iff] at he
  exact he.elim
    (fun h => (mem_outsidePath_iff f x).mp hx j.succ h.2)
    (fun h => (mem_outsidePath_iff f x).mp hx j.castSucc h.2)

theorem exteriorEdges_pairwise : Pairwise (fun i j => Disjoint (exteriorEdges f i) (exteriorEdges f j)) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro e hi hj
  obtain ⟨x,hx,rfl⟩ := (mem_exteriorEdges_iff f i e).mp hi
  obtain ⟨y,hy,he⟩ := (mem_exteriorEdges_iff f j _).mp hj
  rw [Sym2.eq_iff] at he
  exact he.elim (fun h => hij ((pathInterior f).injective h.1.symm))
    (fun h => (mem_outsidePath_iff f x).mp hx j.succ.castSucc h.1.symm)

theorem exteriorEdges_nondiag (i : Fin m) : ∀ e∈exteriorEdges f i, ¬e.IsDiag := by
  intro e he
  obtain ⟨x,hx,rfl⟩ := (mem_exteriorEdges_iff f i e).mp he
  rw [Sym2.mk_isDiag_iff]
  exact fun h => (mem_outsidePath_iff f x).mp hx i.succ.castSucc h.symm

/-- A path's interior vertex has its two forced path neighbors
and all present outside neighbors, whether or not additional
chords are present. -/
theorem two_add_exterior_le_degree (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin m)
    (hE : (↑(pathEdges f) : Set (Sym2 V)) ⊆ G.edgeSet) :
    2+(presentAmong G (exteriorEdges f i)).card ≤ G.degree (pathInterior f i) := by
  classical
  let u := pathInterior f i
  let a := f i.castSucc.castSucc
  let b := f i.succ.succ
  let B : Finset V := {a,b}
  let C := (outsidePath f).filter (G.Adj u)
  have hmap : C.map (Sym2.mkEmbedding u) = presentAmong G (exteriorEdges f i) := by
    ext e
    rw [Finset.mem_map,presentAmong_spec,mem_exteriorEdges_iff]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨hO,h⟩ := Finset.mem_filter.mp hx
      exact ⟨⟨x,hO,rfl⟩,h⟩
    · rintro ⟨⟨x,hO,rfl⟩,h⟩
      exact ⟨x,Finset.mem_filter.mpr ⟨hO,h⟩,rfl⟩
  have hleft : G.Adj u a := by
    have ha : pathEdge f i.castSucc∈G.edgeSet :=
      hE ((mem_pathEdges_iff f _).mpr ⟨_,rfl⟩)
    exact G.symm (show G.Adj a u from ha)
  have hright : G.Adj u b := by
    have hb : pathEdge f i.succ∈G.edgeSet :=
      hE ((mem_pathEdges_iff f _).mpr ⟨_,rfl⟩)
    exact hb
  have hB : B ⊆ G.neighborFinset u := by
    intro x hx
    simp only [B,Finset.mem_insert,Finset.mem_singleton] at hx
    rw [SimpleGraph.mem_neighborFinset]
    exact hx.elim (fun h => h ▸ hleft) (fun h => h ▸ hright)
  have hC : C ⊆ G.neighborFinset u :=
    fun _ hx => by rw [SimpleGraph.mem_neighborFinset]; exact (Finset.mem_filter.mp hx).2
  have hdis : Disjoint B C := by
    apply Finset.disjoint_left.mpr
    intro x hx hc
    have hc' := (Finset.mem_filter.mp hc).1
    simp only [B,Finset.mem_insert,Finset.mem_singleton] at hx
    exact hx.elim (fun h => not_label_mem_outsidePath f _ (h ▸ hc'))
      (fun h => not_label_mem_outsidePath f _ (h ▸ hc'))
  have hBcard : B.card=2 := by
    apply Finset.card_pair
    intro hab
    have hi : i.val=i.val+2 := congrArg Fin.val (f.injective hab)
    omega
  have hle := Finset.card_le_card (Finset.union_subset hB hC)
  rw [Finset.card_union_of_disjoint hdis,hBcard] at hle
  rwa [← hmap,Finset.card_map]

end Finite

#print axioms two_add_exterior_le_degree

end Watts
