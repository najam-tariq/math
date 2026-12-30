import NT.GraphTheory.LoopyGames.Bookkeeping

namespace KNSV

open List

/-- A leaf including its chosen forest edges, externally active edges,
and the actual connected blocks. The counting scan only needs the blocks. -/
structure RecordedForest where
  chosen : List Edge
  marked : List Edge
  blocks : State

def recorded : List Edge → List Edge → List Edge → State → List RecordedForest
  | [], F, M, s => [⟨F,M,s⟩]
  | e::es, F, M, s =>
    if s.any (spans e) then recorded es F (e::M) (s.map (bump e))
    else recorded es F M s ++ recorded es (e::F) M (contract e s)

theorem recorded_blocks (es F M : List Edge) (s : State) :
    (recorded es F M s).map RecordedForest.blocks=exhaustive es s := by
  induction es generalizing F M s with
  | nil => rfl
  | cons e es ih =>
    simp only [recorded,exhaustive,steps]
    split
    · simp [ih]
    · simp [List.map_append,ih]

theorem recorded_legal {n : Nat} {es F M : List Edge} {s : State} {a : RecordedForest}
    (edges_ok : ∀ e∈es,e.1<n ∧ e.2<n)
    (h : ModelsConnectivity n F s) (hd : DisjointState s) (hc : HasCounts n M s)
    (ha : a∈recorded es F M s) :
    Trace n es F M s a.chosen a.marked a.blocks ∧
      ModelsConnectivity n a.chosen a.blocks ∧ DisjointState a.blocks ∧ HasCounts n a.marked a.blocks := by
  induction es generalizing F M s with
  | nil =>
    have he : a=⟨F,M,s⟩ := by simpa [recorded] using ha
    subst a
    exact ⟨.nil _ _ _,h,hd,hc⟩
  | cons e es ih =>
    have he := edges_ok e (List.mem_cons_self)
    have htail : ∀ e'∈es,e'.1<n ∧ e'.2<n :=
      fun _ h' => edges_ok _ (List.mem_cons_of_mem _ h')
    have hi := active_iff_connected h he.1 he.2
    rw [recorded] at ha
    by_cases hA : s.any (spans e)=true
    · rw [if_pos hA] at ha
      obtain ⟨hh,hb,hc,hd⟩ := ih htail (bump_connectivity h e) (disjoint_bump _ _ hd) (counts_bump hd hc hA) ha
      exact ⟨.active (hi.mp hA) hh,hb,hc,hd⟩
    · have hn : ¬Connected F e.1 e.2 := fun h' => hA (hi.mpr h')
      rw [if_neg hA,List.mem_append] at ha
      rcases ha with hl | hr
      · obtain ⟨hh,hb,hc,hd⟩ := ih htail h hd hc hl
        exact ⟨.skipped hn hh,hb,hc,hd⟩
      · obtain ⟨hh,hb,hc,hd⟩ := ih htail (contraction_connectivity h he.1 he.2)
          (disjoint_contract _ _ hd) (counts_contract hd hc _) hr
        exact ⟨.use hn hh,hb,hc,hd⟩

/-- Conversely, every legal ordered forest trace is visited. -/
theorem trace_visited {n : Nat} {es A M F N : List Edge} {s t : State}
    (edges_ok : ∀ e∈es,e.1<n ∧ e.2<n) (h : ModelsConnectivity n A s)
    (tr : Trace n es A M s F N t) :
    (⟨F,N,t⟩ : RecordedForest) ∈ recorded es A M s := by
  induction tr with
  | nil => simp [recorded]
  | active hc tr ih =>
    have he := edges_ok _ (List.mem_cons_self)
    rw [recorded,if_pos ((active_iff_connected h he.1 he.2).mpr hc)]
    exact ih (fun e he' => edges_ok e (List.mem_cons_of_mem _ he')) (bump_connectivity h _)
  | skipped hn tr ih =>
    have he := edges_ok _ (List.mem_cons_self)
    have h' : ¬_ = true := fun h' => hn ((active_iff_connected h he.1 he.2).mp h')
    rw [recorded,if_neg h',List.mem_append]
    exact Or.inl (ih (fun e he' => edges_ok e (List.mem_cons_of_mem _ he')) h)
  | use hn tr ih =>
    have he := edges_ok _ (List.mem_cons_self)
    have h' : ¬_ = true := fun h' => hn ((active_iff_connected h he.1 he.2).mp h')
    rw [recorded,if_neg h',List.mem_append]
    exact Or.inr (ih (fun e he' => edges_ok e (List.mem_cons_of_mem _ he'))
      (contraction_connectivity h he.1 he.2))

private theorem chosen_bounds {es F M : List Edge} {s : State} {a : RecordedForest}
    (ha : a∈recorded es F M s) : F⊆a.chosen ∧ a.chosen⊆F++es := by
  induction es generalizing F M s with
  | nil =>
    have h : a=⟨F,M,s⟩ := by simpa [recorded] using ha
    subst a
    simp
  | cons e es ih =>
    unfold recorded at ha
    split at ha
    · exact ⟨(ih ha).1,fun _ hv => by
        rcases List.mem_append.mp ((ih ha).2 hv) with hl | hr
        · exact List.mem_append_left _ hl
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hr)⟩
    · rw [List.mem_append] at ha
      rcases ha with hl | hr
      · exact ⟨(ih hl).1,fun _ hv => by
          rcases List.mem_append.mp ((ih hl).2 hv) with hl | hr
          · exact List.mem_append_left _ hl
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hr)⟩
      · refine ⟨fun _ hv => (ih hr).1 (List.mem_cons_of_mem _ hv),?_⟩
        intro j hj
        have hb := (ih hr).2 hj
        simp only [List.cons_append,List.mem_cons,List.mem_append] at hb ⊢
        tauto

theorem recorded_unique_choices {es F M : List Edge} {s : State}
    (hn : es.Nodup) (hD : F.Disjoint es) : ((recorded es F M s).map RecordedForest.chosen).Nodup := by
  induction es generalizing F M s with
  | nil => simp [recorded]
  | cons e es ih =>
    have htail : F.Disjoint es := fun _ ha hb => hD ha (List.mem_cons_of_mem _ hb)
    unfold recorded
    split
    · exact ih hn.of_cons htail
    · rw [List.map_append,List.nodup_append]
      refine ⟨ih hn.of_cons htail,ih hn.of_cons ?_,?_⟩
      · intro a ha hb
        rcases List.mem_cons.mp ha with rfl | ha
        · exact (List.nodup_cons.mp hn).1 hb
        · exact htail ha hb
      · intro c hc d hd heq
        obtain ⟨x,hx,hx'⟩ := List.mem_map.mp hc
        obtain ⟨y,hy,hy'⟩ := List.mem_map.mp hd
        have hxy : y.chosen=x.chosen := hy'.trans (heq.symm.trans hx'.symm)
        have he : e∈y.chosen := (chosen_bounds hy).1 List.mem_cons_self
        rw [hxy] at he
        have hh := (chosen_bounds hx).2 he
        rcases List.mem_append.mp hh with hf | hh
        · exact hD hf List.mem_cons_self
        · exact (List.nodup_cons.mp hn).1 hh

#print axioms recorded_legal
#print axioms trace_visited
#print axioms recorded_unique_choices

end KNSV
