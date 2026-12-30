/- Frozen reference for family 068. Keep separate from the candidate import graph. -/
import NT.GraphTheory.Graffiti449.Statement

open Finset
open scoped BigOperators Sym2

namespace W449

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def cross (S T : Finset V) : ℕ := ∑ v ∈ S, (neighborsIn G T v).card

def crossArcs (S T : Finset V) : Finset (V × V) :=
  (S ×ˢ T).filter (fun vw => G.Adj vw.1 vw.2)

private theorem card_filter_as_sum {T : Type*} (s : Finset T) (P : T → Prop)
    [DecidablePred P] : (s.filter P).card = ∑ v ∈ s, if P v then (1 : ℕ) else 0 := by
  rw [← Finset.sum_filter]
  simp

omit [Fintype V] [DecidableEq V] in
theorem crossArcs_card (S T : Finset V) : (crossArcs G S T).card = cross G S T := by
  simp only [crossArcs, cross, neighborsIn, card_filter_as_sum, Finset.sum_product]

omit [Fintype V] [DecidableEq V] in
theorem cross_symm (S T : Finset V) : cross G S T = cross G T S := by
  simp only [cross, neighborsIn, card_filter_as_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : G.Adj w v
  · simp [h, h.symm]
  · have hn : ¬ G.Adj v w := fun hh => h hh.symm
    simp [h, hn]

omit [Fintype V] in
theorem cross_union (S T U : Finset V) (h : Disjoint T U) :
    cross G S (T ∪ U) = cross G S T + cross G S U := by
  simp only [cross, neighborsIn, ← Finset.sum_add_distrib, filter_union]
  refine Finset.sum_congr rfl fun v _ => Finset.card_union_of_disjoint ?_
  exact h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

theorem neighbor_degree_split (X : Finset V) (v : V) :
    (neighborsIn G X v).card + (neighborsIn G (univ \ X) v).card = G.degree v := by
  have i : neighborsIn G X v = (G.neighborFinset v).filter (· ∈ X) := by
    ext y
    simp [neighborsIn, and_comm]
  have o : neighborsIn G (univ \ X) v = (G.neighborFinset v).filter (· ∉ X) := by
    ext y
    simp [neighborsIn, and_comm]
  rw [i, o, Finset.card_filter_add_card_filter_not]
  exact G.card_neighborFinset_eq_degree v

theorem neighbor_le_degree (X : Finset V) (v : V) : (neighborsIn G X v).card ≤ G.degree v := by
  have h := neighbor_degree_split G X v
  omega

theorem cross_high_le_edges (A B : Finset V) (aH : A ⊆ highVertices G)
    (bH : B ⊆ highVertices G) (hab : Disjoint A B) :
    cross G A B ≤ (highEdges G).card := by
  rw [← crossArcs_card]
  refine Finset.card_le_card_of_injOn (fun p : V × V => s(p.1,p.2)) ?_ ?_
  · intro p hp
    have hp' := (Finset.mem_filter.mp hp)
    have hAB := Finset.mem_product.mp hp'.1
    exact Finset.mem_inter.mpr ⟨G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hp'.2),
      Finset.mk_mem_sym2_iff.mpr ⟨aH hAB.1, bH hAB.2⟩⟩
  · intro p hp q hq he
    rcases Sym2.mk_eq_mk_iff.mp he with eq | flip
    · exact eq
    · have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have hq' := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
      have e : p.1 = q.2 := congrArg Prod.fst flip
      exact False.elim (Finset.disjoint_left.mp hab hp'.1 (e.symm ▸ hq'.2))

/-- The high-edge finset counts exactly the edges of the induced high-vertex graph. -/
theorem highEdges_card_induced :
    (highEdges G).card = (G.induce (highVertices G : Set V)).edgeFinset.card := by
  classical
  let H := highVertices G
  let em : Sym2 (H : Set V) ↪ Sym2 V := (Function.Embedding.subtype (· ∈ (H : Set V))).sym2Map
  have he : (G.induce (H : Set V)).edgeFinset.map em = highEdges G := by
    unfold em highEdges H
    aesop (add simp [Finset.ext_iff, Sym2.exists, Sym2.forall, SimpleGraph.adj_comm])
  calc
    (highEdges G).card = ((G.induce (H : Set V)).edgeFinset.map em).card :=
      congrArg Finset.card he.symm
    _ = _ := Finset.card_map em

/-- Count only the cut between selected and unselected high-degree vertices. -/
theorem per_set_cut_bound (X : Finset V) (hX : TwoIndependent G X) :
    X.card ≤ (univ \ highVertices G).card +
      cross G (X ∩ highVertices G) (highVertices G \ X) / 2 := by
  let H := highVertices G
  let L : Finset V := univ \ H
  let A := X ∩ H
  let B := H \ X
  let D := L \ X
  have hBD : B ∪ D = univ \ X := by
    ext v
    simp only [B, D, L, mem_union, mem_sdiff, mem_univ, true_and]
    tauto
  have hBDdis : Disjoint B D := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).2
      (Finset.mem_sdiff.mp hv).1
  have hcap : 2 * A.card ≤ cross G A (univ \ X) := by
    calc
      2 * A.card = ∑ v ∈ A, (2 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ cross G A (univ \ X) := by
        apply Finset.sum_le_sum
        intro v hv
        have hdeg : 3 ≤ G.degree v :=
          (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
        have hinside := hX v (Finset.mem_inter.mp hv).1
        have hsplit := neighbor_degree_split G X v
        omega
  rw [← hBD, cross_union G _ _ _ hBDdis] at hcap
  have hlow : cross G A D ≤ 2 * D.card := by
    rw [cross_symm]
    calc
      cross G D A ≤ ∑ v ∈ D, (2 : ℕ) := by
        apply Finset.sum_le_sum
        intro v hv
        have hvL := (Finset.mem_sdiff.mp hv).1
        have hvH := (Finset.mem_sdiff.mp hvL).2
        have hdeg : ¬ 3 ≤ G.degree v := fun hh =>
          hvH (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
        have hn := neighbor_le_degree G A v
        omega
      _ = 2 * D.card := by simp [Nat.mul_comm]
  have hsplitX : A ∪ (X ∩ L) = X := by
    ext v
    simp only [A, L, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
    tauto
  have hdisX : Disjoint A (X ∩ L) := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw).2).2
      (Finset.mem_inter.mp hv).2
  have hXcard : X.card = A.card + (X ∩ L).card := by
    calc
      X.card = (A ∪ (X ∩ L)).card := congrArg Finset.card hsplitX.symm
      _ = _ := Finset.card_union_of_disjoint hdisX
  have hLcard : L.card = D.card + (X ∩ L).card := by
    have hdis : Disjoint (L \ X) (L ∩ X) := by
      apply Finset.disjoint_left.mpr
      intro v hv hw
      exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_inter.mp hw).2
    calc
      L.card = ((L \ X) ∪ (L ∩ X)).card :=
        congrArg Finset.card (Finset.sdiff_union_inter L X).symm
      _ = _ := by rw [Finset.card_union_of_disjoint hdis, Finset.inter_comm X L]
  change X.card ≤ L.card + cross G A B / 2
  omega

/-- The original Graffiti bound holds even without connectedness or a
lower bound on the order. This formalization does not assign priority. -/
theorem written449 : Written449 G := by
  intro X hX
  have hcut := per_set_cut_bound G X hX
  have hab : Disjoint (X ∩ highVertices G) (highVertices G \ X) := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_inter.mp hv).1
  have he := cross_high_le_edges G _ _ Finset.inter_subset_right Finset.sdiff_subset hab
  omega

theorem official_rounding (m : ℕ) :
    ⌈((m : ℚ) - 1) / 2⌉ = ((m / 2 : ℕ) : ℤ) := by
  apply le_antisymm
  · apply Int.ceil_le.mpr
    have h : m ≤ 2 * (m/2) + 1 := by omega
    have hh : (m : ℚ) ≤ 2 * ((m/2 : ℕ) : ℚ) + 1 := by exact_mod_cast h
    rw [Int.cast_natCast]
    linarith
  · have h : 2 * (m/2) ≤ m := by omega
    have hh : 2 * ((m/2 : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast h
    have hlt : ((m/2 : ℕ) : ℤ) - 1 < ⌈((m : ℚ) - 1) / 2⌉ := by
      apply Int.lt_ceil.mpr
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_one]
      linarith
    omega

/-- Literal catalogue inequality for every 2-independent vertex set, with the
edge count expressed on the induced graph and the original ceiling. -/
theorem written449_literal (X : Finset V) (hX : TwoIndependent G X) :
    (X.card : ℤ) ≤ ((univ \ highVertices G).card : ℤ) +
      ⌈(((G.induce (highVertices G : Set V)).edgeFinset.card : ℚ) - 1) / 2⌉ := by
  rw [official_rounding, ← highEdges_card_induced G]
  exact_mod_cast written449 G X hX

/-- The maximum cardinality of a 2-independent set. -/
noncomputable def alphaTwo : ℕ := by
  classical
  exact ((Finset.univ : Finset V).powerset.filter (TwoIndependent G)).sup Finset.card

theorem alphaTwo_bound :
    (alphaTwo G : ℤ) ≤ ((univ \ highVertices G).card : ℤ) +
      ⌈(((G.induce (highVertices G : Set V)).edgeFinset.card : ℚ) - 1) / 2⌉ := by
  have h : alphaTwo G ≤ (univ \ highVertices G).card + (highEdges G).card / 2 := by
    classical
    unfold alphaTwo
    exact Finset.sup_le (fun X hx => written449 G X (Finset.mem_filter.mp hx).2)
  rw [official_rounding, ← highEdges_card_induced G]
  exact_mod_cast h

/-- Maximum cut size in the high-vertex induced graph. -/
noncomputable def highMaxCut : ℕ :=
  (highVertices G).powerset.sup (fun A => cross G A (highVertices G \ A))

theorem alphaTwo_maxcut_bound :
    alphaTwo G ≤ (univ \ highVertices G).card + highMaxCut G / 2 := by
  classical
  unfold alphaTwo
  apply Finset.sup_le
  intro X hx
  have hX := (Finset.mem_filter.mp hx).2
  have hcut := per_set_cut_bound G X hX
  let H := highVertices G
  have hA : X ∩ H ∈ H.powerset := Finset.mem_powerset.mpr Finset.inter_subset_right
  have heq : H \ (X ∩ H) = H \ X := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have he : cross G (X ∩ H) (H \ X) ≤ highMaxCut G := by
    rw [← heq]
    exact Finset.le_sup (f := fun A => cross G A (H \ A)) hA
  change X.card ≤ (univ \ H).card + highMaxCut G / 2
  change X.card ≤ (univ \ H).card + cross G (X ∩ H) (H \ X) / 2 at hcut
  omega

#print axioms highEdges_card_induced
#print axioms written449_literal
#print axioms alphaTwo_bound
#print axioms alphaTwo_maxcut_bound

end W449
