import NT.GraphAlgorithms.FixedDegree.Subdivision

open Finset
open scoped BigOperators

namespace FixedDegree

variable {V E : Type*}

abbrev Segments (E : Type*) := E × Fin 1000

def coordinate : VertexOf V E → ℕ
  | .inl _ => 0
  | .inr (_,j) => j.val

theorem Network.coordinate_vertex (G : Network V E) (e : E) {j : ℕ} (hj : j < 1000) :
    coordinate (G.vertex e j) = j := by
  by_cases hz : j = 0
  · subst j
    rw [G.vertex_zero]
    rfl
  · have hi : j ∈ Ico 1 1000 := mem_Ico.mpr ⟨by omega,hj⟩
    rw [Network.vertex,dif_pos hi]
    rfl

theorem Network.coordinate_next (G : Network V E) (e : E) (i : Fin 1000) :
    coordinate (G.vertex e (i.val+1)) = if i.val = 999 then 0 else i.val+1 := by
  split
  · rename_i h
    rw [h, show 999+1 = 1000 by decide, G.vertex_end]
    rfl
  · have hi := i.isLt
    rw [G.coordinate_vertex e (by omega)]

theorem Network.internal_vertex_labels (G : Network V E) (e f : E) {j : ℕ}
    (hj : j ∈ Ico 1 1000) (h : G.vertex e j = G.vertex f j) : e = f := by
  rw [Network.vertex,dif_pos hj,Network.vertex,dif_pos hj] at h
  exact congrArg Prod.fst (Sum.inr.inj h)

def Network.segment (G : Network V E) (e : Segments E) : Sym2 (VertexOf V E) :=
  s(G.vertex e.1 e.2.val, G.vertex e.1 (e.2.val+1))

theorem Network.segment_nondiagonal (G : Network V E) (e : Segments E) :
    ¬ (G.segment e).IsDiag := by
  intro h
  have ht := congrArg coordinate (Sym2.mk_isDiag_iff.mp h)
  rw [G.coordinate_vertex _ e.2.isLt,G.coordinate_next] at ht
  split at ht <;> omega

theorem Network.segment_injective (G : Network V E) : Function.Injective G.segment := by
  intro a b h
  rcases a with ⟨e,i⟩
  rcases b with ⟨f,j⟩
  have hi := i.isLt
  have hj := j.isLt
  rcases Sym2.eq_iff.mp h with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
  · have hs := congrArg coordinate h₀
    have hh : i.val = j.val := by simpa only [G.coordinate_vertex _ hi,G.coordinate_vertex _ hj] using hs
    have heq : i = j := Fin.ext hh
    subst j
    have hef : e = f := by
      by_cases hz : i.val = 0
      · apply G.internal_vertex_labels e f (j := i.val+1) (mem_Ico.mpr ⟨by omega,by omega⟩) h₁
      · exact G.internal_vertex_labels e f (mem_Ico.mpr ⟨by omega,hi⟩) h₀
    exact Prod.ext hef rfl
  · have hs₀ := congrArg coordinate h₀
    have hs₁ := congrArg coordinate h₁
    change coordinate (G.vertex e i.val) = coordinate (G.vertex f (j.val+1)) at hs₀
    change coordinate (G.vertex e (i.val+1)) = coordinate (G.vertex f j.val) at hs₁
    rw [G.coordinate_vertex _ hi,G.coordinate_next] at hs₀
    rw [G.coordinate_vertex _ hj,G.coordinate_next] at hs₁
    split at hs₀ <;> split at hs₁ <;> omega

def Network.graph (G : Network V E) : SimpleGraph (VertexOf V E) :=
  SimpleGraph.fromEdgeSet (Set.range G.segment)

theorem Network.edgeSet_exact (G : Network V E) : G.graph.edgeSet = Set.range G.segment := by
  rw [Network.graph,SimpleGraph.edgeSet_fromEdgeSet]
  ext x
  change x ∈ Set.range G.segment ∧ x ∉ Sym2.diagSet ↔ x ∈ Set.range G.segment
  constructor
  · exact And.left
  · rintro ⟨e,rfl⟩
    exact ⟨⟨e,rfl⟩, G.segment_nondiagonal e⟩

noncomputable def Network.edgeEquiv (G : Network V E) : Segments E ≃ G.graph.edgeSet :=
  (Equiv.ofInjective G.segment G.segment_injective).trans (Equiv.setCongr G.edgeSet_exact.symm)

variable [Fintype V] [Fintype E]

theorem Network.edge_count (G : Network V E) :
    Nat.card G.graph.edgeSet = 1000 * Fintype.card E := by
  rw [← Nat.card_congr G.edgeEquiv,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin]
  exact Nat.mul_comm _ _

theorem internal_count : Fintype.card Internal = 999 := by
  change Fintype.card ↥(Ico (1 : ℕ) 1000) = _
  rw [Fintype.card_coe,Nat.card_Ico]

theorem vertex_count :
    Fintype.card (VertexOf V E) = Fintype.card V + 999 * Fintype.card E := by
  rw [Fintype.card_sum,Fintype.card_prod,internal_count,Nat.mul_comm 999]

theorem Network.base_counts (G : Network V E) (hc : G.Cubic) :
    (2 : ℝ)*(Fintype.card E : ℝ) = 3*(Fintype.card V : ℝ) := by
  have h := hc (fun _ => (1 : ℝ))
  simp only [sum_const,card_univ,nsmul_eq_mul] at h
  linarith

noncomputable def ordinaryAverageDegree {α : Type*} [Fintype α] (G : SimpleGraph α) : ℝ :=
  2*(Nat.card G.edgeSet : ℝ)/(Fintype.card α : ℝ)

theorem Network.ordinary_average_degree (G : Network V E) [Nonempty V] (hc : G.Cubic) :
    ordinaryAverageDegree G.graph = (6000/2999 : ℝ) := by
  unfold ordinaryAverageDegree
  rw [G.edge_count,vertex_count]
  push_cast
  have hN : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hp : (0 : ℝ) < (Fintype.card V : ℝ) + 999*(Fintype.card E : ℝ) :=
    add_pos_of_pos_of_nonneg hN (by positivity)
  apply (div_eq_iff hp.ne').mpr
  linarith [G.base_counts hc]

#print axioms Network.edge_count
#print axioms Network.ordinary_average_degree

end FixedDegree
