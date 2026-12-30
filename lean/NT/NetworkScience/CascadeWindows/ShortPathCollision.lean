import NT.NetworkScience.CascadeWindows.FirstRound
import NT.NetworkScience.CascadeWindows.RootedPatterns

open SimpleGraph Finset Set MeasureTheory Filter
open scoped ENNReal Topology BigOperators

namespace Watts

/-- The union of two distinct short simple paths is a small connected
graph with a cycle. It therefore has at least as many edges as vertices. -/
theorem short_path_collision_pattern {V : Type*} [Fintype V] (G : SimpleGraph V)
    (seed : V) (r : ℕ) (h : ¬UniqueShortPaths G seed r) :
    ∃ k ≤ 2*r+1, ∃ H : SimpleGraph (Fin (k+1)),
      k+1 ≤ Nat.card H.edgeSet ∧ G∈rootedPatternEvent H seed := by
  classical
  unfold UniqueShortPaths at h
  push Not at h
  obtain ⟨v,p,q,hp,hq,hpl,hql,hne⟩ := h
  let U : Finset V := p.support.toFinset ∪ q.support.toFinset
  let S : Set V := ↑U
  let T := G.induce S
  have hpS : ∀ x∈p.support, x∈S := fun x hx => Finset.mem_union_left _ (List.mem_toFinset.mpr hx)
  have hqS : ∀ x∈q.support, x∈S := fun x hx => Finset.mem_union_right _ (List.mem_toFinset.mpr hx)
  let root : S := ⟨seed,hpS _ p.start_mem_support⟩
  have hconn : T.Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨root,?_⟩
    intro x
    have hx : x.val∈p.support ∨ x.val∈q.support := by simpa [S,U] using x.property
    rcases hx with hxp|hxq
    · refine ⟨(p.takeUntil x.val hxp).induce S ?_⟩
      exact fun y hy => hpS y (p.support_takeUntil_subset hxp hy)
    · refine ⟨(q.takeUntil x.val hxq).induce S ?_⟩
      exact fun y hy => hqS y (q.support_takeUntil_subset hxq hy)
  have hcyc : ¬T.IsAcyclic := by
    intro ha
    apply hne
    have hp' : (p.induce S hpS).IsPath := by
      rw [← Walk.map_induce (s:=S) p hpS] at hp
      exact hp.of_map
    have hq' : (q.induce S hqS).IsPath := by
      rw [← Walk.map_induce (s:=S) q hqS] at hq
      exact hq.of_map
    have he : p.induce S hpS=q.induce S hqS :=
      congrArg Subtype.val (ha.path_unique ⟨_,hp'⟩ ⟨_,hq'⟩)
    have hm := congrArg (fun w : T.Walk _ _ => w.map (Embedding.induce S).toHom) he
    simpa only [Walk.map_induce] using hm
  have hcount : Nat.card S ≤ Nat.card T.edgeSet := by
    have hle := hconn.card_vert_le_card_edgeSet_add_one
    have hne' : Nat.card T.edgeSet+1 ≠ Nat.card S := fun hcount =>
      hcyc ((isTree_iff_connected_and_card.mpr ⟨hconn,hcount⟩).isAcyclic)
    omega
  have hU : U.card ≤ 2*r+2 := by
    have hu := Finset.card_union_le (s:=p.support.toFinset) (t:=q.support.toFinset)
    have ha := p.support.toFinset_card_le
    have hb := q.support.toFinset_card_le
    rw [p.length_support] at ha
    rw [q.length_support] at hb
    dsimp [U]
    omega
  have hU₀ : 0 < U.card := card_pos.2 ⟨seed,root.property⟩
  let k := U.card-1
  have hk : k+1=U.card := by dsimp [k]; omega
  let e₀ : Fin (k+1) ≃ S := Fintype.equivOfCardEq (by simp [S,hk])
  let e : Fin (k+1) ≃ S := e₀.trans (Equiv.swap (e₀ 0) root)
  have he : e 0=root := by simp [e]
  let H := T.comap e.toEmbedding
  let iso := SimpleGraph.Iso.comap e T
  have hice : Nat.card H.edgeSet = Nat.card T.edgeSet := Nat.card_congr iso.mapEdgeSet
  let j : Fin (k+1) ↪ V := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hj : j 0=seed := by change (e 0).val=seed; rw [he]
  have hk' : k ≤ 2*r+1 := by omega
  refine ⟨k,hk',H,?_,Set.mem_iUnion.mpr ⟨⟨j,hj⟩,?_⟩⟩
  · rw [hice,hk]
    simpa only [S,Nat.card_coe_set_eq,Set.ncard_coe_finset] using hcount
  · change (↑(patternEdges H j) : Set (Sym2 V)) ⊆ G.edgeSet ∧
      Disjoint (↑(∅ : Finset (Sym2 V)) : Set (Sym2 V)) G.edgeSet
    refine ⟨?_,by simp⟩
    intro edge hed
    obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp hed
    let Hom : H →g G := (Embedding.induce S).toHom.comp iso.toHom
    exact Hom.map_mem_edgeSet (mem_edgeFinset.mp hf)

/-- It is a high-probability property of the actual sparse graph that
all short rooted simple paths to any particular endpoint agree. -/
theorem unique_short_paths_with_high_probability_at {z : ℝ} (hz : 0 ≤ z) (r : ℕ)
    (seed : ∀ n : ℕ, Fin (n+1)) :
    Tendsto (fun n : ℕ =>
      (binomialRandom (Fin (n+1)) (erParam z n)
        {G | ¬UniqueShortPaths G (seed n) r}).toReal)
      atTop (𝓝 0) := by
  classical
  let I := Σ k : Fin (2*r+2),
    {H : SimpleGraph (Fin (k.val+1)) // k.val+1 ≤ Nat.card H.edgeSet}
  letI : Fintype I := Fintype.ofFinite _
  let E : (n : ℕ) → I → Set (SimpleGraph (Fin (n+1))) :=
    fun n i => rootedPatternEvent i.2.val (seed n)
  let M (n : ℕ) := binomialRandom (Fin (n+1)) (erParam z n)
  have hlimit (i : I) : Tendsto (fun n => (M n (E n i)).toReal) atTop (𝓝 0) := by
    apply sparse_rooted_pattern_vanishes_at hz i.2.val _ seed
    have he := i.2.property
    rw [Nat.card_eq_fintype_card,← edgeFinset_card] at he
    exact he
  have hsum : Tendsto (fun n => ∑ i : I, (M n (E n i)).toReal) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum (Finset.univ : Finset I) (fun i _ => hlimit i)
  apply squeeze_zero (fun _ => ENNReal.toReal_nonneg) ?_ hsum
  intro n
  have hs : {G : SimpleGraph (Fin (n+1)) | ¬UniqueShortPaths G (seed n) r} ⊆ ⋃ i : I, E n i := by
    intro G hG
    obtain ⟨k,hk,H,hH,he⟩ := short_path_collision_pattern G (seed n) r hG
    exact mem_iUnion.mpr ⟨⟨⟨k,by omega⟩,H,hH⟩,he⟩
  have hb := (measure_mono (μ:=M n) hs).trans (measure_iUnion_le (μ:=M n) (E n))
  have hfinite : (∑' i : I, M n (E n i)) ≠ ⊤ := by
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.2 (fun _ _ => measure_ne_top _ _)
  exact (ENNReal.toReal_mono hfinite hb).trans_eq (by
    rw [ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _),tsum_fintype])

theorem unique_short_paths_with_high_probability {z : ℝ} (hz : 0 ≤ z) (r : ℕ) :
    Tendsto (fun n : ℕ =>
      (binomialRandom (Fin (n+1)) (erParam z n)
        {G | ¬UniqueShortPaths G (0:Fin (n+1)) r}).toReal)
      atTop (𝓝 0) :=
  unique_short_paths_with_high_probability_at hz r (fun _ => 0)

#print axioms unique_short_paths_with_high_probability

end Watts
