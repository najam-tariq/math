import NT.NetworkScience.CascadeWindows.GraphQueue
import NT.NetworkScience.CascadeWindows.RevealMarkedHistory

open Finset Set SimpleGraph MeasureTheory
open scoped BigOperators ENNReal unitInterval MeasureTheory

namespace Watts.GraphQueue

variable {V : Type*} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A recorded mark is only a Boolean cutoff comparison, and records
its actual degree. No unqueried threshold value enters the record. -/
structure MarkAnswer (V : Type*) where
  vertex : V
  degree : ℕ
  yes : Bool

def MarkAnswer.obeys (a : MarkAnswer V) (φ : V → ℝ) : Prop :=
  (φ a.vertex ≤ cut a.degree) ↔ a.yes = true

noncomputable def rowMark (S : GraphQueue V) (φ : V → ℝ) (v : V) (K : ℕ) :
    List (MarkAnswer V) := by
  classical
  exact if (S.scan G v K).passed then
    [⟨v,(S.hits G v K).card+1,decide (φ v ≤ cut ((S.hits G v K).card+1))⟩]
    else []

noncomputable def tickMarks (S : GraphQueue V) (φ : V → ℝ) (K : ℕ) :
    List (MarkAnswer V) :=
  if h : S.queue.Nonempty then S.rowMark G φ (S.queue.min' h) K else []

noncomputable def recordedMarks (φ : V → ℝ) (seed : V) (K : ℕ) :
    ℕ → List (MarkAnswer V)
  | 0 => []
  | n+1 => recordedMarks φ seed K n ++ (visited G φ seed K n).tickMarks G φ K

theorem rowMark_obeys (S : GraphQueue V) (φ : V → ℝ) (v : V) (K : ℕ)
    (a : MarkAnswer V) (ha : a ∈ S.rowMark G φ v K) : a.obeys φ := by
  unfold rowMark at ha
  split at ha
  · obtain rfl : a = _ := List.mem_singleton.mp ha
    simp [MarkAnswer.obeys]
  · exact (List.not_mem_nil ha).elim

theorem recordedMarks_obeys (φ : V → ℝ) (seed : V) (K n : ℕ)
    (a : MarkAnswer V) (ha : a ∈ recordedMarks G φ seed K n) : a.obeys φ := by
  induction n with
  | zero => exact (List.not_mem_nil ha).elim
  | succ n ih =>
    rw [recordedMarks,List.mem_append] at ha
    rcases ha with h|h
    · exact ih h
    · unfold tickMarks at h
      split at h
      · exact rowMark_obeys G _ φ _ K a h
      · exact (List.not_mem_nil h).elim

theorem recordedMarks_queried_used (φ : V → ℝ) (seed : V) (K n : ℕ)
    (a : MarkAnswer V) (ha : a ∈ recordedMarks G φ seed K n) :
    a.vertex ∈ (visited G φ seed K n).used := by
  induction n with
  | zero => exact (List.not_mem_nil ha).elim
  | succ n ih =>
    rw [recordedMarks,List.mem_append] at ha
    rw [visited_succ]
    let S := visited G φ seed K n
    change a.vertex ∈ (S.tick G φ K).used
    by_cases h : S.queue.Nonempty
    · rw [tick,dif_pos h]
      change a.vertex ∈ insert (S.queue.min' h) S.used
      rcases ha with ho|hv
      · exact mem_insert_of_mem (ih ho)
      · change a ∈ S.tickMarks G φ K at hv
        rw [tickMarks,dif_pos h] at hv
        unfold rowMark at hv
        split at hv
        · obtain rfl : a = _ := List.mem_singleton.mp hv
          exact mem_insert_self _ _
        · exact (List.not_mem_nil hv).elim
    · rw [tick,dif_neg h]
      rcases ha with ho|hv
      · exact ih ho
      · change a ∈ S.tickMarks G φ K at hv
        rw [tickMarks,dif_neg h] at hv
        exact (List.not_mem_nil hv).elim

structure QueueHistory (V : Type*) where
  state : GraphQueue V
  pos : Finset (Sym2 V)
  marks : List (MarkAnswer V)

noncomputable def historyAt (φ : V → ℝ) (seed : V) (K n : ℕ) : QueueHistory V :=
  let S := visited G φ seed K n
  ⟨S,presentAmong G S.seen,recordedMarks G φ seed K n⟩

/-- Agreement with a given history means agreeing only on the
observed edge outcomes and the recorded cutoff answers. -/
def QueueHistory.agrees (A : QueueHistory V) (H : SimpleGraph V) (ψ : V → ℝ) : Prop :=
  (∀ e ∈ A.state.seen, e ∈ H.edgeSet ↔ e ∈ A.pos) ∧ ∀ a ∈ A.marks, a.obeys ψ

theorem historyAt_agrees (φ : V → ℝ) (seed : V) (K n : ℕ) :
    (historyAt G φ seed K n).agrees G φ := by
  refine ⟨?_,recordedMarks_obeys G φ seed K n⟩
  intro e he
  exact ⟨fun h => (presentAmong_spec _ _ _).mpr ⟨he,h⟩,
    fun h => ((presentAmong_spec _ _ _).mp h).2⟩

section OtherSample

variable (H : SimpleGraph V) [DecidableRel H.Adj]

theorem rowMark_determined (S : GraphQueue V) (φ ψ : V → ℝ) (v : V) (K : ℕ)
    (he : ∀ e ∈ S.exposed G v K, e ∈ G.edgeSet ↔ e ∈ H.edgeSet)
    (ha : ∀ a ∈ S.rowMark G φ v K, a.obeys ψ) :
    S.rowMark G φ v K = S.rowMark H ψ v K := by
  classical
  obtain ⟨hr,hh,_⟩ := S.scan_determined G H v K he
  unfold rowMark at ha ⊢
  rw [←hr,←hh]
  split
  next hp =>
    let A := cut ((S.hits G v K).card+1)
    have hm : (ψ v ≤ A) ↔ decide (φ v ≤ A) = true :=
      ha ⟨v,(S.hits G v K).card+1,decide (φ v ≤ A)⟩ (by simp [hp,A])
    simp only [decide_eq_true_eq] at hm
    simp only [List.cons.injEq,and_true]
    congr 1
    exact Bool.decide_congr hm.symm
  next => rfl

/-- Every history fiber is exactly the specified observations. This
identifies the event for the actual adaptive algorithm, not an
independent approximation to the algorithm. -/
theorem historyAt_fiber (φ ψ : V → ℝ) (seed : V) (K n : ℕ) :
    historyAt G φ seed K n = historyAt H ψ seed K n ↔
      (historyAt G φ seed K n).agrees H ψ := by
  constructor
  · intro h
    rw [h]
    exact historyAt_agrees H ψ seed K n
  · intro ha
    have hSeen : ∀ e ∈ (visited G φ seed K n).seen, e ∈ G.edgeSet ↔ e ∈ H.edgeSet := by
      intro e he
      exact ((historyAt_agrees G φ seed K n).1 e he).trans (ha.1 e he).symm
    have hBoth : visited G φ seed K n = visited H ψ seed K n ∧
        recordedMarks G φ seed K n = recordedMarks H ψ seed K n := by
      induction n with
      | zero =>
        exact ⟨initial_determined G H seed (fun e he => hSeen e (mem_union_right _ he)),rfl⟩
      | succ n ih =>
        let S := visited G φ seed K n
        have hPrev : S.seen ⊆ (visited G φ seed K (n+1)).seen := by
          rw [visited_succ]
          unfold tick
          split
          · exact subset_union_left
          · exact Finset.Subset.rfl
        have hHist : (historyAt G φ seed K n).agrees H ψ := by
          refine ⟨?_,?_⟩
          · intro e hem
            exact (hSeen e (hPrev hem)).symm.trans ((historyAt_agrees G φ seed K n).1 e hem)
          · intro a ham
            exact ha.2 a (List.mem_append.mpr (Or.inl ham))
        obtain ⟨hState,hMark⟩ := ih hHist (fun e hem => hSeen e (hPrev hem))
        rw [visited_succ,visited_succ,recordedMarks,recordedMarks,←hState,←hMark]
        change S.tick G φ K = S.tick H ψ K ∧
          _ ++ S.tickMarks G φ K = _ ++ S.tickMarks H ψ K
        by_cases hs : S.queue.Nonempty
        · rw [tick,tick,dif_pos hs,dif_pos hs,tickMarks,tickMarks,dif_pos hs,dif_pos hs]
          let v := S.queue.min' hs
          have he : ∀ e ∈ S.exposed G v K, e ∈ G.edgeSet ↔ e ∈ H.edgeSet := by
            intro e hex
            apply hSeen
            rw [visited_succ,tick,dif_pos hs]
            exact mem_union_right _ hex
          have hm : ∀ a ∈ S.rowMark G φ v K, a.obeys ψ := by
            intro a hmem
            apply ha.2 a
            apply List.mem_append.mpr
            refine Or.inr ?_
            change a ∈ S.tickMarks G φ K
            rw [tickMarks,dif_pos hs]
            exact hmem
          refine ⟨S.advance_determined G H φ ψ v K he (fun hp => ?_),?_⟩
          · let a : MarkAnswer V :=
              ⟨v,(S.hits G v K).card+1,decide (φ v ≤ cut ((S.hits G v K).card+1))⟩
            have hm' := hm a (by simp [rowMark,hp,a])
            exact ((rowMark_obeys G S φ v K a (by simp [rowMark,hp,a]))).trans hm'.symm
          · rw [rowMark_determined G H S φ ψ v K he hm]
        · simp only [tick,dif_neg hs,tickMarks,and_self]
    rcases hBoth with ⟨hs,hm⟩
    have hpos : presentAmong G (visited G φ seed K n).seen =
        presentAmong H (visited G φ seed K n).seen := by
      ext e
      simp only [presentAmong_spec]
      exact and_congr_right (hSeen e)
    simp only [historyAt,←hs,←hm,hpos]

end OtherSample

def MarkAnswer.values (a : MarkAnswer V) : Set ℝ :=
  if a.yes then Iic (cut a.degree) else Ioi (cut a.degree)

omit [Fintype V] [LinearOrder V] in
theorem MarkAnswer.mem_values (a : MarkAnswer V) (r : ℝ) :
    r ∈ a.values ↔ (r ≤ cut a.degree ↔ a.yes = true) := by
  cases h : a.yes <;> simp [MarkAnswer.values,h,not_le]

omit [Fintype V] [LinearOrder V] in
theorem MarkAnswer.values_measurable (a : MarkAnswer V) : MeasurableSet a.values := by
  unfold MarkAnswer.values
  split
  · exact measurableSet_Iic
  · exact measurableSet_Ioi

def markSets (marks : List (MarkAnswer V)) (v : V) : Set ℝ :=
  {r | ∀ a ∈ marks, a.vertex = v → r ∈ a.values}

omit [Fintype V] in
theorem markSets_measurable (marks : List (MarkAnswer V)) (v : V) :
    MeasurableSet (markSets marks v) := by
  classical
  induction marks with
  | nil => simp [markSets]
  | cons a rest ih =>
    have he : markSets (a::rest) v =
        (if a.vertex = v then a.values else univ) ∩ markSets rest v := by
      ext r
      by_cases ha : a.vertex=v <;> simp [markSets,ha]
    rw [he]
    refine MeasurableSet.inter ?_ ih
    split
    · exact a.values_measurable
    · exact MeasurableSet.univ

def QueueHistory.marked (A : QueueHistory V) : Finset V :=
  (A.marks.map MarkAnswer.vertex).toFinset

theorem historyAt_marked_used (φ : V → ℝ) (seed : V) (K n : ℕ) :
    (historyAt G φ seed K n).marked ⊆ (visited G φ seed K n).used := by
  intro v hv
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  exact recordedMarks_queried_used G φ seed K n a ha

noncomputable def QueueHistory.rectangle (A : QueueHistory V) :
    Set (SimpleGraph V × (V → ℝ)) := by
  classical
  exact markedHistory A.pos (A.state.seen \ A.pos) A.marked (markSets A.marks)

omit [Fintype V] in
theorem QueueHistory.rectangle_measurable (A : QueueHistory V) : MeasurableSet A.rectangle := by
  classical
  exact (edgeCylinder_measurable _ _).prod
    (MeasurableSet.pi A.marked.finite_toSet.countable (fun v _ => markSets_measurable A.marks v))

omit [Fintype V] in
theorem QueueHistory.mem_rectangle (A : QueueHistory V) (hpos : A.pos ⊆ A.state.seen)
    (H : SimpleGraph V) (ψ : V → ℝ) : (H,ψ) ∈ A.rectangle ↔ A.agrees H ψ := by
  classical
  change (_ ∧ _) ↔ (_ ∧ _)
  refine and_congr ?_ ?_
  · change ((↑A.pos : Set (Sym2 V)) ⊆ H.edgeSet ∧
      Disjoint (↑(A.state.seen \ A.pos) : Set (Sym2 V)) H.edgeSet) ↔ _
    rw [Set.disjoint_left]
    constructor
    · rintro ⟨hy,hn⟩ e he
      exact ⟨fun h => by_contra (fun hnot => hn (mem_sdiff.mpr ⟨he,hnot⟩) h),fun h => hy h⟩
    · intro h
      exact ⟨fun _ he => (h _ (hpos he)).mpr he,
        fun _ he hH => (mem_sdiff.mp he).2 ((h _ (mem_sdiff.mp he).1).mp hH)⟩
  · change (∀ v ∈ A.marked, ψ v ∈ markSets A.marks v) ↔ _
    constructor
    · intro h a ha
      have hm : a.vertex ∈ A.marked := List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)
      exact (a.mem_values (ψ a.vertex)).mp (h a.vertex hm a ha rfl)
    · intro h v _ a ha e
      exact (a.mem_values (ψ v)).mpr (e ▸ h a ha)

/-- The event for an exact adaptive history is a measurable product
of edge and threshold cylinders. The relevant variables for the
next step are disjoint by the graph queue invariants. -/
theorem historyAt_exact_rectangle (φ : V → ℝ) (seed : V) (K n : ℕ) :
    {ω : SimpleGraph V × (V → ℝ) | letI : DecidableRel ω.1.Adj := Classical.decRel _
      historyAt ω.1 ω.2 seed K n = historyAt G φ seed K n} =
    (historyAt G φ seed K n).rectangle := by
  classical
  ext ω
  change _ ↔ (ω.1,ω.2) ∈ (historyAt G φ seed K n).rectangle
  rw [QueueHistory.mem_rectangle]
  · exact eq_comm.trans (historyAt_fiber G ω.1 φ ω.2 seed K n)
  · intro e he
    exact ((presentAmong_spec _ _ _).mp he).1

/-- The row law for fresh edge blocks and the next candidate's mark
after a history of the actual algorithm. This is a joint-mass
identity, so it applies to reachable histories even when they have
zero mass. -/
theorem historyAt_next_row_law {J : Type*} (p : I) (L : Law)
    (φ : V → ℝ) (seed : V) (K n : ℕ)
    (v : V) (hv : v ∈ (visited G φ seed K n).queue) (W : Set ℝ)
    (B : Finset J) (C : J → Finset (Sym2 V)) (b : J → ℕ)
    (hB : ∀ i ∈ B, Disjoint (visited G φ seed K n).seen (C i))
    (hCC : (↑B : Set J).PairwiseDisjoint C)
    (hC : ∀ i ∈ B, ∀ e ∈ C i, ¬e.IsDiag) :
    let A := historyAt G φ seed K n
    markedGraphMeasure V p L
      (edgeAndCounts A.pos (A.state.seen \ A.pos) B C b ×ˢ
        ((↑A.marked : Set V).pi (markSets A.marks) ∩ {ψ | ψ v ∈ W})) =
      markedGraphMeasure V p L A.rectangle *
        ((∏ i ∈ B, testedMass p (C i).card (b i)) * thresholdMeasure L W) := by
  classical
  let A := historyAt G φ seed K n
  let D := A.state.seen \ A.pos
  have hpos : A.pos ⊆ A.state.seen := fun e he => ((presentAmong_spec _ _ e).mp he).1
  have hInv := visited_valid G φ seed K n
  have hFresh : v ∉ A.marked :=
    fun h => Finset.disjoint_left.mp hInv.queued_new hv (historyAt_marked_used G φ seed K n h)
  change markedGraphMeasure V p L
    (edgeAndCounts A.pos D B C b ×ˢ ((↑A.marked : Set V).pi (markSets A.marks) ∩
      {ψ | ψ v ∈ W})) =
    markedGraphMeasure V p L A.rectangle *
      ((∏ i ∈ B, testedMass p (C i).card (b i)) * thresholdMeasure L W)
  exact marked_history_fresh_counts_and_mark p L A.pos D A.marked (markSets A.marks)
    v hFresh W B C b Finset.disjoint_sdiff
    (fun e he => hInv.seen_non_diag e (hpos he))
    (fun e he => hInv.seen_non_diag e (mem_sdiff.mp he).1)
    (fun i hi => (hB i hi).mono_left hpos)
    (fun i hi => (hB i hi).mono_left sdiff_subset) hCC hC

omit [Fintype V] [LinearOrder V] in
instance [Countable V] : Countable (GraphQueue V) := by
  let f (S : GraphQueue V) := (S.seen,S.used,S.blocked,S.queue,S.reached)
  have hinj : Function.Injective f := by
    rintro ⟨a,b,c,d,e⟩ ⟨a',b',c',d',e'⟩ h
    simp only [f,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩
    rfl
  exact hinj.countable

omit [Fintype V] [LinearOrder V] in
instance [Countable V] : Countable (MarkAnswer V) := by
  let f (a : MarkAnswer V) := (a.vertex,a.degree,a.yes)
  have hinj : Function.Injective f := by
    rintro ⟨v,d,b⟩ ⟨v',d',b'⟩ h
    simp only [f,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩
    rfl
  exact hinj.countable

omit [Fintype V] [LinearOrder V] in
instance [Countable V] : Countable (QueueHistory V) := by
  let f (A : QueueHistory V) := (A.state,A.pos,A.marks)
  have hinj : Function.Injective f := by
    rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ h
    simp only [f,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩
    rfl
  exact hinj.countable

/-- The observation map uses the actual graph and thresholds, with
no auxiliary randomness. -/
noncomputable def observedHistory (seed : V) (K n : ℕ)
    (ω : SimpleGraph V × (V → ℝ)) : QueueHistory V :=
  letI : DecidableRel ω.1.Adj := Classical.decRel _
  historyAt ω.1 ω.2 seed K n

theorem history_cell_measurable (seed : V) (K n : ℕ) (A : QueueHistory V) :
    MeasurableSet (observedHistory seed K n ⁻¹' {A}) := by
  classical
  by_cases ha : ∃ ω, observedHistory seed K n ω = A
  · obtain ⟨ω,rfl⟩ := ha
    have hei := historyAt_exact_rectangle ω.1 ω.2 seed K n
    change MeasurableSet {x | observedHistory seed K n x = observedHistory seed K n ω}
    change MeasurableSet {x : SimpleGraph V × (V → ℝ) |
      observedHistory seed K n x = historyAt ω.1 ω.2 seed K n}
    rw [show {x | observedHistory seed K n x = historyAt ω.1 ω.2 seed K n} =
       (historyAt ω.1 ω.2 seed K n).rectangle from hei]
    exact QueueHistory.rectangle_measurable _
  · have he : observedHistory seed K n ⁻¹' {A} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun ω h => ha ⟨ω,h⟩
    rw [he]
    exact MeasurableSet.empty

/-- Countable summation of an expectation over disjoint adaptive
history cells. In particular a bound valid on each reachable history
can be added without any conditioning on null events. -/
theorem lintegral_by_history (seed : V) (K n : ℕ)
    (μ : Measure (SimpleGraph V × (V → ℝ))) (f : (SimpleGraph V × (V → ℝ)) → ℝ≥0∞) :
    ∫⁻ ω, f ω ∂μ =
      ∑' A : QueueHistory V, ∫⁻ ω in observedHistory seed K n ⁻¹' {A}, f ω ∂μ := by
  let T := observedHistory seed K n
  have hu : (⋃ A, T ⁻¹' ({A} : Set (QueueHistory V))) = univ := by
    ext ω
    exact ⟨fun _ => mem_univ _,fun _ => Set.mem_iUnion.mpr ⟨T ω,rfl⟩⟩
  calc
    _ = ∫⁻ ω in ⋃ A, T ⁻¹' ({A} : Set (QueueHistory V)), f ω ∂μ := by
      rw [hu,Measure.restrict_univ]
    _ = _ := lintegral_iUnion (history_cell_measurable seed K n) (pairwise_disjoint_fiber T) f

#print axioms recordedMarks_queried_used
#print axioms historyAt_fiber
#print axioms historyAt_exact_rectangle
#print axioms historyAt_next_row_law
#print axioms lintegral_by_history

end Watts.GraphQueue
