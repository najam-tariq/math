import NT.GraphTheory.LoopyGames.Connectivity

namespace KNSV

open List

def Apart (a b : Block) : Prop := ∀ v, a.has v=true → b.has v=true → False
def DisjointState (s : State) : Prop := s.Pairwise Apart

private theorem apart_symm {a b : Block} (h : Apart a b) : Apart b a :=
  fun v hb ha => h v ha hb

private theorem apart_of_ne {s : State} (hd : DisjointState s) {a b : Block}
    (ha : a∈s) (hb : b∈s) (hn : a≠b) : Apart a b := by
  induction s with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨hfirst,htail⟩ := List.pairwise_cons.mp hd
    rcases List.mem_cons.mp ha with hax | ha'
    · subst a
      rcases List.mem_cons.mp hb with h | h
      · exact (hn h.symm).elim
      · exact hfirst _ h
    · rcases List.mem_cons.mp hb with hbx | hb'
      · subst b
        exact apart_symm (hfirst _ ha')
      · exact ih htail ha' hb'

theorem disjoint_contract (s : State) (e : Edge) (hd : DisjointState s) :
    DisjointState (contract e s) := by
  unfold contract DisjointState
  apply List.pairwise_cons.mpr
  refine ⟨fun b hb v ht hv => ?_,hd.filter _⟩
  have hb' := List.mem_filter.mp hb
  obtain ⟨a,ha,ha'⟩ := (aggregate_has _ _).mp ht
  have ha'' := List.mem_filter.mp ha
  have hn : a≠b := by
    intro he
    subst a
    simp [ha''.2] at hb'
  exact apart_of_ne hd ha''.1 hb'.1 hn v ha' hv

private theorem bump_has (e : Edge) (b : Block) (v : Nat) : (bump e b).has v=b.has v := by
  unfold bump
  split <;> rfl

theorem disjoint_bump (s : State) (e : Edge) (hd : DisjointState s) :
    DisjointState (s.map (bump e)) := by
  apply List.pairwise_map.mpr
  exact hd.imp (fun h v ha hb => h v (by simpa only [bump_has] using ha)
    (by simpa only [bump_has] using hb))

private theorem singleton_has (i v : Nat) : (singleton i).has v=true ↔ i=v := by
  simp [singleton,Block.has,Nat.one_shiftLeft,Nat.testBit_two_pow]

theorem disjoint_initial (n : Nat) : DisjointState (initial n) := by
  unfold initial DisjointState
  apply List.pairwise_map.mpr
  apply (List.nodup_range (n:=n)).pairwise_of_forall_ne
  intro i _ j _ hne v hi hj
  exact hne (((singleton_has _ _).mp hi).trans ((singleton_has _ _).mp hj).symm)

private theorem aggregate_count (s : State) (hd : DisjointState s) (xs : List Nat) :
    xs.countP (aggregate s).has=(s.map (fun b => xs.countP b.has)).sum := by
  have hp (v : Nat) :
      (if (aggregate s).has v=true then 1 else 0) =
        (s.map (fun b => if b.has v=true then 1 else 0)).sum := by
    induction s with
    | nil => simp [aggregate,Block.has]
    | cons b bs ih =>
      obtain ⟨hdis,hrest⟩ := List.pairwise_cons.mp hd
      have eqI : (aggregate (b::bs)).has v=(b.has v || (aggregate bs).has v) := by
        apply Bool.eq_iff_iff.mpr
        simp [aggregate_has,List.mem_cons]
      rw [eqI,List.map_cons,List.sum_cons,← ih hrest]
      cases h₁ : b.has v <;> cases h₂ : (aggregate bs).has v <;> simp [h₁,h₂]
      obtain ⟨c,hc,hc'⟩ := (aggregate_has _ _).mp h₂
      exact (hdis c hc v h₁ hc').elim
  induction xs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.countP_cons,List.sum_map_add]
    rw [ih,hp]

/-- Direct component cardinalities and per-component active-edge
counts, maintained along the decreasing-edge scan. -/
def HasCounts (n : Nat) (marks : List Edge) (s : State) : Prop :=
  ∀ b∈s, b.size=(List.range n).countP b.has ∧
    b.activity=(marks.map Prod.fst).countP b.has

theorem counts_initial (n : Nat) : HasCounts n [] (initial n) := by
  intro b hb
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
  refine ⟨?_,rfl⟩
  have hf : (singleton i).has=(fun v => v==i) := by
    funext v
    apply Bool.eq_iff_iff.mpr
    rw [singleton_has,beq_iff_eq]
    exact eq_comm
  rw [hf]
  change 1=(List.range n).count i
  exact (List.count_eq_one_of_mem List.nodup_range hi).symm

theorem counts_contract {n : Nat} {marks : List Edge} {s : State}
    (hd : DisjointState s) (h : HasCounts n marks s) (e : Edge) :
    HasCounts n marks (contract e s) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · have hg := hd.filter (touches e)
    constructor
    · rw [aggregate_count _ hg]
      simp only [aggregate]
      apply congrArg List.sum
      apply List.map_congr_left
      intro b hb
      exact (h b (List.mem_filter.mp hb).1).1
    · rw [aggregate_count _ hg]
      simp only [aggregate]
      apply congrArg List.sum
      apply List.map_congr_left
      intro b hb
      exact (h b (List.mem_filter.mp hb).1).2
  · exact h b (List.mem_filter.mp hb).1

theorem counts_bump {n : Nat} {marks : List Edge} {s : State} {e : Edge}
    (hd : DisjointState s) (h : HasCounts n marks s) (he : s.any (spans e)=true) :
    HasCounts n (e::marks) (s.map (bump e)) := by
  intro b hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  have hh : (bump e a).has=a.has := funext (bump_has e a)
  have hflag : spans e a=a.has e.1 := by
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h'
      have hh : a.has e.1=true ∧ a.has e.2=true := by simpa only [spans,Bool.and_eq_true] using h'
      exact hh.1
    · intro h'
      obtain ⟨d,hd',hd''⟩ := List.any_eq_true.mp he
      have hc : d.has e.1=true ∧ d.has e.2=true := by simpa only [spans,Bool.and_eq_true] using hd''
      have eq : a=d := by
        by_contra hn
        exact apart_of_ne hd ha hd' hn e.1 h' hc.1
      exact eq.symm ▸ hd''
  simp only [List.map_cons,List.countP_cons,hh]
  obtain ⟨hs,ht⟩ := h a ha
  unfold bump
  split
  · rename_i hc
    have ha' : a.has e.1=true := by rwa [hflag] at hc
    simp [hs,ht,ha']
  · rename_i hc
    have ha' : ¬a.has e.1=true := by rwa [hflag] at hc
    simp [hs,ht,ha']

/-- Each branch carries the selected forest edges and the rejected edges
recognized as active, without their order being lost by compression. -/
inductive Trace (n : Nat) :
    List Edge → List Edge → List Edge → State → List Edge → List Edge → State → Prop
  | nil (A M : List Edge) (s : State) : Trace n [] A M s A M s
  | active {e : Edge} {es A M F N : List Edge} {s t : State}
      (h : Connected A e.1 e.2) (tail : Trace n es A (e::M) (s.map (bump e)) F N t) :
      Trace n (e::es) A M s F N t
  | skipped {e : Edge} {es A M F N : List Edge} {s t : State}
      (h : ¬Connected A e.1 e.2) (tail : Trace n es A M s F N t) :
      Trace n (e::es) A M s F N t
  | use {e : Edge} {es A M F N : List Edge} {s t : State}
      (h : ¬Connected A e.1 e.2) (tail : Trace n es (e::A) M (contract e s) F N t) :
      Trace n (e::es) A M s F N t

/-- Each computed leaf has exactly the connected components of its
selected forest, with the correct size and external activity in each. -/
theorem exhaustive_trace {n : Nat} {es A M : List Edge} {s t : State}
    (edges_ok : ∀ e∈es,e.1<n ∧ e.2<n)
    (h : ModelsConnectivity n A s) (hd : DisjointState s) (hc : HasCounts n M s)
    (ht : t∈exhaustive es s) :
    ∃ F N, Trace n es A M s F N t ∧ ModelsConnectivity n F t ∧ DisjointState t ∧ HasCounts n N t := by
  induction es generalizing A M s with
  | nil =>
    have he : t=s := by simpa [exhaustive] using ht
    subst t
    exact ⟨A,M,.nil _ _ _,h,hd,hc⟩
  | cons e es ih =>
    have he := edges_ok e (List.mem_cons_self)
    have htail : ∀ e'∈es,e'.1<n ∧ e'.2<n :=
      fun _ h' => edges_ok _ (List.mem_cons_of_mem _ h')
    rw [exhaustive,List.mem_flatMap] at ht
    obtain ⟨s',hs',ht⟩ := ht
    have hei := active_iff_connected h he.1 he.2
    unfold steps at hs'
    by_cases hap : s.any (spans e)=true
    · have h' : s'=s.map (bump e) := by simpa [hap] using hs'
      subst s'
      obtain ⟨F,N,hh,hm,dd,cc⟩ := ih htail (bump_connectivity h e) (disjoint_bump _ _ hd)
        (counts_bump hd hc hap) ht
      exact ⟨F,N,.active (hei.mp hap) hh,hm,dd,cc⟩
    · have hnot : ¬Connected A e.1 e.2 := fun h' => hap (hei.mpr h')
      have hh : s'=s ∨ s'=contract e s := by simpa [hap] using hs'
      rcases hh with rfl | rfl
      · obtain ⟨F,N,hh,hm,dd,cc⟩ := ih htail h hd hc ht
        exact ⟨F,N,.skipped hnot hh,hm,dd,cc⟩
      · obtain ⟨F,N,hh,hm,dd,cc⟩ := ih htail (contraction_connectivity h he.1 he.2)
          (disjoint_contract _ _ hd) (counts_contract hd hc _) ht
        exact ⟨F,N,.use hnot hh,hm,dd,cc⟩

#print axioms exhaustive_trace

end KNSV
