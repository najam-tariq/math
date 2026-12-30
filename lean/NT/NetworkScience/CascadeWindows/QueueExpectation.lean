import NT.NetworkScience.CascadeWindows.QueuePayoff

open Finset Set MeasureTheory SimpleGraph
open scoped ENNReal BigOperators unitInterval MeasureTheory

namespace Watts.GraphQueue

variable {V : Type*} [Fintype V] [LinearOrder V]

abbrev Marked (V : Type*) := SimpleGraph V × (V → ℝ)

noncomputable def queuePotential (seed : V) (K n : ℕ) (s : ℝ) (ω : Marked V) : ℝ≥0∞ :=
  ENNReal.ofReal (s^(observedHistory seed K n ω).state.queue.card)

noncomputable def actualCount (S : GraphQueue V) (v : V) (H : SimpleGraph V) (i : Fin 3) : ℕ :=
  (presentAmong H (S.poolEdges v i)).card

theorem actualCount_le (S : GraphQueue V) (v : V) (H : SimpleGraph V) (i : Fin 3) :
    actualCount S v H i ≤ (S.poolEdges v i).card :=
  card_le_card (fun e he => ((presentAmong_spec H _ e).mp he).1)

abbrev Rows (A : QueueHistory V) (v : V) :=
  PoolRow (A.state.poolEdges v 0).card (A.state.poolEdges v 1).card (A.state.poolEdges v 2).card

noncomputable def sampleRow (A : QueueHistory V) (v : V) (ω : Marked V) : Rows A v := by
  classical
  let c := actualCount A.state v ω.1
  exact (⟨c 1,Nat.lt_succ_of_le (actualCount_le _ _ _ _)⟩,
    ⟨c 2,Nat.lt_succ_of_le (actualCount_le _ _ _ _)⟩,
    ⟨c 0,Nat.lt_succ_of_le (actualCount_le _ _ _ _)⟩,
    decide (ω.2 v ≤ cut (c 0+1)))

theorem counts_sampleRow (A : QueueHistory V) (v : V) (ω : Marked V) (i : Fin 3) :
    (sampleRow A v ω).counts i = actualCount A.state v ω.1 i := by
  fin_cases i <;> rfl

theorem sampleRow_eq_iff (A : QueueHistory V) (v : V) (ω : Marked V) (a : Rows A v) :
    sampleRow A v ω = a ↔
      (∀ i, actualCount A.state v ω.1 i = a.counts i) ∧
        ω.2 v ∈ answerSet a.2.2.1 a.2.2.2 := by
  classical
  constructor
  · rintro rfl
    refine ⟨fun i => (counts_sampleRow _ _ _ _).symm,?_⟩
    by_cases hp : ω.2 v ≤ cut (actualCount A.state v ω.1 0+1)
    · simp [sampleRow,answerSet,hp]
    · simp [sampleRow,answerSet,hp,not_le.mp hp]
  · rintro ⟨he,hb⟩
    have h0 : actualCount A.state v ω.1 0 = a.2.2.1 := he 0
    have h1 : actualCount A.state v ω.1 1 = a.1 := he 1
    have h2 : actualCount A.state v ω.1 2 = a.2.1 := he 2
    have hbit : decide (ω.2 v ≤ cut (actualCount A.state v ω.1 0+1)) = a.2.2.2 := by
      rw [h0,Bool.eq_iff_iff,decide_eq_true_eq]
      cases h : a.2.2.2 <;> simp_all [answerSet,not_le]
    exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Prod.ext (Fin.ext h0) hbit))

noncomputable def rowEvent (A : QueueHistory V) (v : V) (a : Rows A v) : Set (Marked V) := by
  classical
  exact edgeAndCounts A.pos (A.state.seen \ A.pos) univ (A.state.poolEdges v) a.counts ×ˢ
    ((↑A.marked : Set V).pi (markSets A.marks) ∩ {ψ | ψ v ∈ answerSet a.2.2.1 a.2.2.2})

theorem rowEvent_measurable (A : QueueHistory V) (v : V) (a : Rows A v) :
    MeasurableSet (rowEvent A v a) := by
  classical
  exact (edgeAndCounts_measurable _ _ _ _ _).prod
    ((MeasurableSet.pi A.marked.finite_toSet.countable (fun w _ => markSets_measurable A.marks w)).inter
      (measurable_pi_apply v (answerSet_measurable _ _)))

theorem rowEvent_eq (A : QueueHistory V) (v : V) (a : Rows A v) :
    rowEvent A v a = A.rectangle ∩ sampleRow A v ⁻¹' {a} := by
  classical
  ext ω
  rw [Set.mem_inter_iff,Set.mem_preimage,Set.mem_singleton_iff,sampleRow_eq_iff]
  change ((_ ∧ _) ∧ (_ ∧ _)) ↔ ((_ ∧ _) ∧ (_ ∧ _))
  simp only [Finset.mem_univ,true_implies]
  tauto

theorem rowEvent_cover (A : QueueHistory V) (v : V) :
    (⋃ a, rowEvent A v a) = A.rectangle := by
  ext ω
  simp only [Set.mem_iUnion,rowEvent_eq,Set.mem_inter_iff,Set.mem_preimage,Set.mem_singleton_iff]
  exact ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨sampleRow A v ω,h,rfl⟩⟩

theorem rowEvent_disjoint (A : QueueHistory V) (v : V) :
    Pairwise (fun a b => Disjoint (rowEvent A v a) (rowEvent A v b)) := by
  intro a b hn
  rw [rowEvent_eq,rowEvent_eq]
  exact ((pairwise_disjoint_fiber (sampleRow A v)) hn).mono Set.inter_subset_right Set.inter_subset_right

noncomputable def rowProbability (L : Law) (p : I) (A : QueueHistory V) (v : V)
    (a : Rows A v) : ℝ :=
  (testedMass p (A.state.poolEdges v 1).card a.1).toReal *
    ((testedMass p (A.state.poolEdges v 2).card a.2.1).toReal *
      ((testedMass p (A.state.poolEdges v 0).card a.2.2.1).toReal * answerWeight L a.2.2.1 a.2.2.2))

theorem rowProbability_nonneg (L : Law) (p : I) (A : QueueHistory V) (v : V) (a : Rows A v) :
    0 ≤ rowProbability L p A v a :=
  mul_nonneg ENNReal.toReal_nonneg (mul_nonneg ENNReal.toReal_nonneg
    (mul_nonneg ENNReal.toReal_nonneg (answerWeight_nonneg _ _ _)))

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem history_row_mass (L : Law) (p : I) (φ : V → ℝ) (seed : V) (K n : ℕ)
    (v : V) (hv : v ∈ (visited G φ seed K n).queue) (a : Rows (historyAt G φ seed K n) v) :
    let A := historyAt G φ seed K n
    markedGraphMeasure V p L (rowEvent A v a) =
      markedGraphMeasure V p L A.rectangle * ENNReal.ofReal (rowProbability L p A v a) := by
  classical
  let A := historyAt G φ seed K n
  have law := history_pool_row_law G p L φ seed K n v hv (answerSet a.2.2.1 a.2.2.2) a.counts
  change markedGraphMeasure V p L (rowEvent A v a) = _ at law
  change markedGraphMeasure V p L (rowEvent A v a) =
    markedGraphMeasure V p L A.rectangle * ENNReal.ofReal (rowProbability L p A v a)
  rw [law, Fin.prod_univ_three,thresholdMeasure_answerSet]
  simp only [rowProbability,ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (testedMass_ne_top _ _ _),PoolRow.counts,show (1:Fin 3) ≠ 0 by decide,
    show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,if_true,if_false]
  ac_rfl

theorem history_row_power_bound (φ : V → ℝ) (seed : V) (K n : ℕ)
    (hsQ : (visited G φ seed K n).queue.Nonempty) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (a : Rows (historyAt G φ seed K n) ((visited G φ seed K n).queue.min' hsQ))
    (ω : Marked V)
    (hω : ω ∈ rowEvent (historyAt G φ seed K n) ((visited G φ seed K n).queue.min' hsQ) a) :
    queuePotential seed K (n+1) s ω ≤
      ENNReal.ofReal (s^((visited G φ seed K n).queue.card-1) *
        rowReward K s a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  classical
  letI : DecidableRel ω.1.Adj := Classical.decRel _
  let A := historyAt G φ seed K n
  let v := A.state.queue.min' hsQ
  have h : ω ∈ A.rectangle ∧ sampleRow A v ω = a := by
    change ω ∈ rowEvent A v a at hω
    rw [rowEvent_eq] at hω
    exact hω
  have hEq : observedHistory seed K n ω = A := by
    have hl := h.1
    rw [← historyAt_exact_rectangle G φ seed K n] at hl
    exact hl
  have hS : visited ω.1 ω.2 seed K n = A.state := congrArg QueueHistory.state hEq
  have hValid : A.state.Valid ω.1 := hS ▸ visited_valid ω.1 ω.2 seed K n
  have hv : v ∈ A.state.queue := min'_mem _ _
  obtain ⟨hc,ha⟩ := (sampleRow_eq_iff A v ω a).mp h.2
  have he0 : actualCount A.state v ω.1 0 = a.2.2.1 := hc 0
  have he1 : actualCount A.state v ω.1 1 = a.1 := hc 1
  have he2 : actualCount A.state v ω.1 2 = a.2.1 := hc 2
  have hb : (ω.2 v ≤ cut (a.2.2.1.val+1)) ↔ a.2.2.2 = true := by
    cases hbit : a.2.2.2 <;> simp_all [answerSet,not_le]
  unfold queuePotential
  change ENNReal.ofReal (s^(visited ω.1 ω.2 seed K (n+1)).queue.card) ≤ _
  have hqa : A.state.queue.Nonempty := hsQ
  rw [visited_succ,hS,tick,dif_pos hqa]
  apply ENNReal.ofReal_le_ofReal
  have hp := advance_queue_power_row ω.1 A.state hValid ω.2 v hv K hs hs'
  change _ ≤ s^(A.state.queue.card-1) *
    ((s⁻¹)^(actualCount A.state v ω.1 1) -
      (if actualCount A.state v ω.1 1 = 0 ∧ actualCount A.state v ω.1 2 = 0 ∧
        actualCount A.state v ω.1 0 ≤ K ∧ ω.2 v ≤ cut (actualCount A.state v ω.1 0+1)
      then 1-s^(actualCount A.state v ω.1 0) else 0)) at hp
  simpa only [he0,he1,he2,hb,rowReward] using hp

/-- The actual one-step queue power integrated on a reachable
history cell is bounded by its mass times the full-scan multiplier. -/
theorem history_cell_power_step (L : Law) (p : I) (φ : V → ℝ) (seed : V) (K n : ℕ)
    (hsQ : (visited G φ seed K n).queue.Nonempty) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    let A := historyAt G φ seed K n
    let v := A.state.queue.min' hsQ
    let C := A.state.poolEdges v
    (∫⁻ ω in A.rectangle, queuePotential seed K (n+1) s ω ∂markedGraphMeasure V p L) ≤
      markedGraphMeasure V p L A.rectangle *
        ENNReal.ofReal (s^(A.state.queue.card-1) *
          queueMultiplier L K (C 0).card (C 1).card ((C 1).card+(C 2).card) p s) := by
  classical
  let A := historyAt G φ seed K n
  let v := A.state.queue.min' hsQ
  let C := A.state.poolEdges v
  let μ := markedGraphMeasure V p L
  let q := A.state.queue.card-1
  let kpow := fun a : Rows A v => s^q * rowReward K s a.1 a.2.1 a.2.2.1 a.2.2.2
  let wt := rowProbability L p A v
  have hkp (a : Rows A v) : 0 ≤ kpow a :=
    mul_nonneg (pow_nonneg hs.le _) (rowReward_nonneg _ hs.le _ _ _ _)
  have hwt (a : Rows A v) : 0 ≤ wt a := rowProbability_nonneg _ _ _ _ _
  change (∫⁻ ω in A.rectangle, queuePotential seed K (n+1) s ω ∂μ) ≤
    μ A.rectangle * ENNReal.ofReal (s^q *
      queueMultiplier L K (C 0).card (C 1).card ((C 1).card+(C 2).card) p s)
  calc
    _ = ∑ a : Rows A v, ∫⁻ ω in rowEvent A v a, queuePotential seed K (n+1) s ω ∂μ := by
      rw [← rowEvent_cover A v,lintegral_iUnion (rowEvent_measurable A v) (rowEvent_disjoint A v),
        tsum_fintype]
    _ ≤ ∑ a : Rows A v, ENNReal.ofReal (kpow a) * μ (rowEvent A v a) := by
      refine sum_le_sum (fun a _ => ?_)
      have hp : ∀ᵐ ω ∂(μ.restrict (rowEvent A v a)),
          queuePotential seed K (n+1) s ω ≤ ENNReal.ofReal (kpow a) :=
        (ae_restrict_mem (rowEvent_measurable A v a)).mono
          (fun ω hω => history_row_power_bound G φ seed K n hsQ hs hs' a ω hω)
      simpa only [lintegral_const,Measure.restrict_apply_univ] using lintegral_mono_ae hp
    _ = μ A.rectangle * ENNReal.ofReal (s^q *
        queueMultiplier L K (C 0).card (C 1).card ((C 1).card+(C 2).card) p s) := by
      have hmass (a : Rows A v) : μ (rowEvent A v a) = μ A.rectangle * ENNReal.ofReal (wt a) :=
        history_row_mass G L p φ seed K n v (min'_mem _ _) a
      have hr (a : Rows A v) : ENNReal.ofReal (kpow a) * μ (rowEvent A v a) =
          μ A.rectangle * ENNReal.ofReal (wt a * kpow a) := by
        rw [hmass,ENNReal.ofReal_mul (hwt a)]
        ac_rfl
      simp_rw [hr,←mul_sum,←ENNReal.ofReal_sum_of_nonneg (fun a _ => mul_nonneg (hwt a) (hkp a))]
      congr 2
      have ht (a : Rows A v) : wt a*kpow a =
          s^q * (wt a*rowReward K s a.1 a.2.1 a.2.2.1 a.2.2.2) := by dsimp [kpow]; ring
      simp_rw [ht,←mul_sum]
      rw [show (∑ a : Rows A v, wt a*rowReward K s a.1 a.2.1 a.2.2.1 a.2.2.2) =
            queueMultiplier L K (C 0).card (C 1).card ((C 1).card+(C 2).card) p s from
          by simpa only [wt,rowProbability,C,mul_assoc] using
            sum_poolRow_reward L K (C 0).card (C 1).card (C 2).card p s]

omit [DecidableRel G.Adj] in
theorem queuePotential_step_integral (L : Law) (p : I) (seed : V) (K n : ℕ)
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (hd : ∀ ω : Marked V,
      let S := (observedHistory seed K n ω).state
      ∀ h : S.queue.Nonempty,
        let C := S.poolEdges (S.queue.min' h)
        queueMultiplier L K (C 0).card (C 1).card ((C 1).card+(C 2).card) p s ≤ s) :
    (∫⁻ ω, queuePotential seed K (n+1) s ω ∂markedGraphMeasure V p L) ≤
      ∫⁻ ω, queuePotential seed K n s ω ∂markedGraphMeasure V p L := by
  classical
  let μ := markedGraphMeasure V p L
  change (∫⁻ ω, queuePotential seed K (n+1) s ω ∂μ) ≤ ∫⁻ ω, queuePotential seed K n s ω ∂μ
  rw [lintegral_by_history seed K n μ (queuePotential seed K (n+1) s),
    lintegral_by_history seed K n μ (queuePotential seed K n s)]
  apply ENNReal.tsum_le_tsum
  intro A
  by_cases ha : ∃ ω : Marked V, observedHistory seed K n ω = A
  · obtain ⟨ω,rfl⟩ := ha
    letI : DecidableRel ω.1.Adj := Classical.decRel _
    let A := historyAt ω.1 ω.2 seed K n
    have hre : observedHistory seed K n ⁻¹' {observedHistory seed K n ω} = A.rectangle :=
      historyAt_exact_rectangle ω.1 ω.2 seed K n
    rw [hre]
    have hCell (ξ : Marked V) (hξ : ξ ∈ A.rectangle) :
        observedHistory seed K n ξ = A := by
      rw [← hre] at hξ
      exact hξ
    have hPrev : (∫⁻ ξ in A.rectangle, queuePotential seed K n s ξ ∂μ) =
        ENNReal.ofReal (s^A.state.queue.card) * μ A.rectangle := by
      rw [setLIntegral_congr_fun A.rectangle_measurable
        (g:=fun _ => ENNReal.ofReal (s^A.state.queue.card))
        (fun ξ hξ => by rw [queuePotential,hCell ξ hξ]),setLIntegral_const]
    by_cases hq : A.state.queue.Nonempty
    · rw [hPrev]
      refine (history_cell_power_step ω.1 L p ω.2 seed K n hq hs hs').trans ?_
      rw [mul_comm (μ A.rectangle)]
      apply mul_le_mul_left
      apply ENNReal.ofReal_le_ofReal
      have hcard : A.state.queue.card-1+1 = A.state.queue.card := by
        have hp := card_pos.mpr hq
        omega
      rw [← hcard,pow_succ]
      exact mul_le_mul_of_nonneg_left (hd ω hq) (pow_nonneg hs.le _)
    · apply le_of_eq
      apply setLIntegral_congr_fun A.rectangle_measurable
      intro ξ hξ
      letI : DecidableRel ξ.1.Adj := Classical.decRel _
      have hState : visited ξ.1 ξ.2 seed K n = A.state :=
        congrArg QueueHistory.state (hCell ξ hξ)
      unfold queuePotential
      change ENNReal.ofReal (s^(visited ξ.1 ξ.2 seed K (n+1)).queue.card) =
        ENNReal.ofReal (s^(visited ξ.1 ξ.2 seed K n).queue.card)
      rw [visited_succ,hState,tick,dif_neg hq]
  · have he : observedHistory seed K n ⁻¹' {A} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun ω h => ha ⟨ω,h⟩)
    rw [he]
    simp

def queueAlive (seed : V) (K n : ℕ) : Set (Marked V) :=
  {ω | (observedHistory seed K n ω).state.queue.Nonempty}

theorem queueAlive_measurable (seed : V) (K n : ℕ) :
    MeasurableSet (queueAlive seed K n) := by
  have he : queueAlive seed K n =
      ⋃ A : {A : QueueHistory V // A.state.queue.Nonempty},
        observedHistory seed K n ⁻¹' {A.val} := by
    ext ω
    rw [Set.mem_iUnion]
    exact ⟨fun h => ⟨⟨observedHistory seed K n ω,h⟩,rfl⟩,fun ⟨A,h⟩ => by
      change (observedHistory seed K n ω).state.queue.Nonempty
      rw [show observedHistory seed K n ω = A.val from h]
      exact A.property⟩
  rw [he]
  exact MeasurableSet.iUnion (fun A => history_cell_measurable seed K n A.val)

theorem not_alive_mass_le_potential (μ : Measure (Marked V)) (seed : V) (K n : ℕ)
    (s : ℝ) : μ (queueAlive seed K n)ᶜ ≤ ∫⁻ ω, queuePotential seed K n s ω ∂μ := by
  calc
    _ = ∫⁻ ω in (queueAlive seed K n)ᶜ, queuePotential seed K n s ω ∂μ := by
      rw [setLIntegral_congr_fun (queueAlive_measurable seed K n).compl (g:=fun _ => 1) ?_,
        setLIntegral_const,one_mul]
      intro ω hω
      have he : (observedHistory seed K n ω).state.queue.card = 0 :=
        card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hω)
      simp only [queuePotential,he,pow_zero,ENNReal.ofReal_one]
    _ ≤ _ := setLIntegral_le_lintegral _ _

#print axioms history_row_mass
#print axioms history_cell_power_step
#print axioms queuePotential_step_integral

end Watts.GraphQueue
