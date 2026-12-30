import NT.NetworkScience.CascadeWindows.CappedReveal
import NT.NetworkScience.CascadeWindows.FiniteCascadeRegimes
import Mathlib.Data.Finset.Sort

open Finset SimpleGraph
open scoped Function

namespace Watts

/-- State of the actual graph exploration. A blocked label is either
already tested or has a recorded positive edge. The queue consists
of still untested labels with one known active parent. -/
structure GraphQueue (V : Type*) where
  seen : Finset (Sym2 V)
  used : Finset V
  blocked : Finset V
  queue : Finset V
  reached : Finset V

namespace GraphQueue

variable {V : Type*} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V) [decG : DecidableRel G.Adj]

def known (S : GraphQueue V) (v : V) : Finset V := by
  classical
  exact (G.neighborFinset v).filter (fun u => s(v,u) ∈ S.seen)

theorem mem_known (S : GraphQueue V) (v u : V) :
    u ∈ S.known G v ↔ G.Adj v u ∧ s(v,u) ∈ S.seen := by
  classical
  simp [known]

/-- The unknown neighbors include edges to earlier tested labels that
were skipped by a stopped scan. Such labels are in the blocked pool. -/
def unqueried (S : GraphQueue V) (v : V) : Finset V := by
  classical
  exact (univ.erase v).filter (fun u => s(v,u) ∉ S.seen)

theorem mem_unqueried (S : GraphQueue V) (v u : V) :
    u ∈ S.unqueried v ↔ u ≠ v ∧ s(v,u) ∉ S.seen := by
  classical
  simp [unqueried]

noncomputable def scan (S : GraphQueue V) (v : V) (K : ℕ) : ScanResult V :=
  cappedReveal (fun u => decide (G.Adj v u)) (fun u => decide (u ∉ S.blocked))
    ((S.unqueried v).sort (· ≤ ·)) K

noncomputable def hits (S : GraphQueue V) (v : V) (K : ℕ) : Finset V :=
  ((S.scan G v K).seen.filter (fun u => decide (G.Adj v u))).toFinset

theorem mem_hits (S : GraphQueue V) (v u : V) (K : ℕ) :
    u ∈ S.hits G v K ↔ u ∈ (S.scan G v K).seen ∧ G.Adj v u := by
  simp [hits]

theorem seen_in_unqueried (S : GraphQueue V) (v : V) (K : ℕ)
    {u : V} (hu : u ∈ (S.scan G v K).seen) : u ∈ S.unqueried v := by
  have h := (cappedReveal_spec (fun u => decide (G.Adj v u))
    (fun u => decide (u ∉ S.blocked)) ((S.unqueried v).sort (· ≤ ·)) K).1
  exact (mem_sort _).mp (h.sublist.subset hu)

theorem hits_card_le (S : GraphQueue V) (v : V) (K : ℕ) : (S.hits G v K).card ≤ K+1 :=
  (List.toFinset_card_le _).trans ((cappedReveal_spec (fun u => decide (G.Adj v u))
    (fun u => decide (u ∉ S.blocked)) ((S.unqueried v).sort (· ≤ ·)) K).2.1)

theorem passing_scan (S : GraphQueue V) (v : V) (K : ℕ)
    (hp : (S.scan G v K).passed = true) :
    S.hits G v K ⊆ S.blockedᶜ ∧ (S.hits G v K).card ≤ K ∧
      ∀ u, u ∈ S.hits G v K ↔ G.Adj v u ∧ s(v,u) ∉ S.seen := by
  have h := cappedReveal_spec (fun u => decide (G.Adj v u))
    (fun u => decide (u ∉ S.blocked)) ((S.unqueried v).sort (· ≤ ·)) K
  obtain ⟨hf,hc⟩ := h.2.2.1.mp hp
  have he : (S.scan G v K).seen = (S.unqueried v).sort (· ≤ ·) := h.2.2.2 hp
  refine ⟨?_,?_,?_⟩
  · intro u hu
    obtain ⟨hm,ha⟩ := (S.mem_hits G v u K).mp hu
    exact mem_compl.mpr (of_decide_eq_true (hf u (he ▸ hm) (decide_eq_true ha)))
  · apply (List.toFinset_card_le _).trans
    simpa only [he] using hc
  · intro u
    rw [S.mem_hits G v u K,he,mem_sort,S.mem_unqueried v u]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.symm.ne,h.2⟩,h.1⟩⟩

/-- A test records whether its degree screen passes and accepts the
mark only at the degree computed from that scan and one known parent. -/
noncomputable def succeeds (S : GraphQueue V) (φ : V → ℝ) (v : V) (K : ℕ) : Prop :=
  (S.scan G v K).passed = true ∧ φ v ≤ cut ((S.hits G v K).card+1)

noncomputable def exposed (S : GraphQueue V) (v : V) (K : ℕ) : Finset (Sym2 V) := by
  classical
  exact (S.scan G v K).seen.toFinset.image (fun u => s(v,u))

theorem mem_exposed (S : GraphQueue V) (v a b : V) (K : ℕ) :
    s(a,b) ∈ S.exposed G v K ↔
      (a = v ∧ b ∈ (S.scan G v K).seen) ∨ (b = v ∧ a ∈ (S.scan G v K).seen) := by
  classical
  simp only [exposed,mem_image,List.mem_toFinset]
  constructor
  · rintro ⟨x,hx,he⟩
    rcases (Sym2.mk_eq_mk_iff (p := (v,x)) (q := (a,b))).mp he with h|h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact Or.inl ⟨rfl,hx⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact Or.inr ⟨rfl,hx⟩
  · rintro (⟨rfl,hx⟩|⟨rfl,hx⟩)
    · exact ⟨_,hx,rfl⟩
    · exact ⟨_,hx,Sym2.eq_swap⟩

/-- No observed edge is ever inspected again, including rows that
stop before revealing all their incident edges. -/
theorem exposed_disjoint_seen (S : GraphQueue V) (v : V) (K : ℕ) :
    Disjoint S.seen (S.exposed G v K) := by
  classical
  refine Finset.disjoint_left.mpr ?_
  intro e he hn
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
  exact ((S.mem_unqueried v x).mp (S.seen_in_unqueried G v K (List.mem_toFinset.mp hx))).2 he

theorem exposed_non_diag (S : GraphQueue V) (v : V) (K : ℕ) :
    ∀ e ∈ S.exposed G v K, ¬e.IsDiag := by
  classical
  intro e hn
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
  have h := ((S.mem_unqueried v x).mp
    (S.seen_in_unqueried G v K (List.mem_toFinset.mp hx))).1
  simpa only [Sym2.mk_isDiag_iff] using h.symm

/-- Perform one attempted test. Every newly observed positive endpoint
is blocked forever. Only a successful test puts its fresh hits into the
queue, whereas any hit on an old queued candidate removes it. -/
noncomputable def advance (S : GraphQueue V) (φ : V → ℝ) (v : V) (K : ℕ) : GraphQueue V := by
  classical
  let H := S.hits G v K
  let ok := S.succeeds G φ v K
  exact ⟨S.seen ∪ S.exposed G v K, insert v S.used, insert v (S.blocked ∪ H),
    (S.queue.erase v \ H) ∪ (if ok then H else ∅),
    if ok then insert v S.reached else S.reached⟩

theorem mem_advance_known (S : GraphQueue V) (φ : V → ℝ) (v u w : V) (K : ℕ) :
    w ∈ (S.advance G φ v K).known G u ↔ w ∈ S.known G u ∨
      (u = v ∧ w ∈ S.hits G v K) ∨ (w = v ∧ u ∈ S.hits G v K) := by
  classical
  rw [mem_known,mem_known]
  change G.Adj u w ∧ s(u,w) ∈ S.seen ∪ S.exposed G v K ↔ _
  rw [mem_union, and_or_left]
  refine or_congr Iff.rfl ?_
  rw [S.mem_exposed G v u w K]
  simp only [mem_hits,and_or_left]
  constructor
  · rintro (⟨ha,rfl,hx⟩|⟨ha,rfl,hx⟩)
    · exact Or.inl ⟨rfl,hx,ha⟩
    · exact Or.inr ⟨rfl,hx,ha.symm⟩
  · rintro (⟨rfl,hx,ha⟩|⟨rfl,hx,ha⟩)
    · exact Or.inl ⟨ha,rfl,hx⟩
    · exact Or.inr ⟨ha.symm,rfl,hx⟩

/-- The invariants necessary to identify a passing test's degree and
to keep already queried marks out of all future tests. -/
structure Valid (S : GraphQueue V) : Prop where
  used_blocked : S.used ⊆ S.blocked
  reached_used : S.reached ⊆ S.used
  queued_blocked : S.queue ⊆ S.blocked
  queued_new : Disjoint S.queue S.used
  fresh_unknown : ∀ v, v ∉ S.blocked → S.known G v = ∅
  queued_parent : ∀ v ∈ S.queue, ∃ u ∈ S.reached, S.known G v = {u}
  seen_used : ∀ a b, s(a,b) ∈ S.seen → a ∈ S.used ∨ b ∈ S.used
  seen_non_diag : ∀ e ∈ S.seen, ¬e.IsDiag

theorem degree_on_passing (S : GraphQueue V) (hS : S.Valid G) (v : V)
    (hv : v ∈ S.queue) (K : ℕ) (hp : (S.scan G v K).passed = true) :
    G.degree v = (S.hits G v K).card+1 := by
  classical
  obtain ⟨u,_,hu⟩ := hS.queued_parent v hv
  obtain ⟨_,_,hh⟩ := S.passing_scan G v K hp
  have hparts : G.neighborFinset v = S.hits G v K ∪ S.known G v := by
    ext w
    rw [mem_neighborFinset,mem_union,hh w,S.mem_known G v w]
    by_cases hw : s(v,w) ∈ S.seen <;> simp [hw]
  have hd : Disjoint (S.hits G v K) (S.known G v) := by
    apply Finset.disjoint_left.mpr
    intro w hhit hknow
    exact (hh w |>.mp hhit).2 ((S.mem_known G v w).mp hknow).2
  rw [← card_neighborFinset_eq_degree,hparts,card_union_of_disjoint hd,hu,card_singleton]

theorem succeeds_isVulnerable (S : GraphQueue V) (hS : S.Valid G) (φ : V → ℝ)
    (v : V) (hv : v ∈ S.queue) (K : ℕ) (hs : S.succeeds G φ v K) :
    IsVulnerable G φ v := by
  have hdegree := S.degree_on_passing G hS v hv K hs.1
  exact ⟨by omega, by rw [hdegree]; exact hs.2⟩

theorem advance_valid (S : GraphQueue V) (hS : S.Valid G) (φ : V → ℝ)
    (v : V) (K : ℕ) : (S.advance G φ v K).Valid G := by
  classical
  let T := S.advance G φ v K
  let H := S.hits G v K
  let ok := S.succeeds G φ v K
  have hQueue (x : V) : x ∈ T.queue ↔
      (x ∈ S.queue ∧ x ≠ v ∧ x ∉ H) ∨ (ok ∧ x ∈ H) := by
    change x ∈ (S.queue.erase v \ H) ∪ (if ok then H else ∅) ↔ _
    by_cases hok : ok
    · simp [hok,and_left_comm]
      tauto
    · simp [hok,and_assoc,and_left_comm]
  have hUsed (x : V) : x ∈ T.used ↔ x = v ∨ x ∈ S.used := mem_insert
  have hBlocked (x : V) : x ∈ T.blocked ↔ x = v ∨ x ∈ S.blocked ∨ x ∈ H := by
    change x ∈ insert v (S.blocked ∪ H) ↔ _
    rw [mem_insert,mem_union]
  have hReach (x : V) : x ∈ T.reached ↔ (ok ∧ x = v) ∨ x ∈ S.reached := by
    change x ∈ (if ok then insert v S.reached else S.reached) ↔ _
    by_cases hok : ok <;> simp [hok]
  have hNew (hok : ok) {x : V} (hx : x ∈ H) : x ∉ S.blocked :=
    mem_compl.mp ((S.passing_scan G v K hok.1).1 hx)
  have hnv {x : V} (hx : x ∈ H) : x ≠ v :=
    ((S.mem_hits G v x K).mp hx).2.symm.ne
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact (hBlocked x).mpr ((hUsed x |>.mp hx).imp_right (fun h => Or.inl (hS.used_blocked h)))
  · intro x hx
    exact (hUsed x).mpr ((hReach x |>.mp hx).imp And.right (fun h => hS.reached_used h))
  · intro x hx
    rcases (hQueue x).mp hx with h|h
    · exact (hBlocked x).mpr (Or.inr (Or.inl (hS.queued_blocked h.1)))
    · exact (hBlocked x).mpr (Or.inr (Or.inr h.2))
  · refine Finset.disjoint_left.mpr ?_
    intro x hx hxu
    rcases (hQueue x).mp hx with h|h
    · exact ((hUsed x).mp hxu).elim h.2.1
        (Finset.disjoint_left.mp hS.queued_new h.1)
    · exact ((hUsed x).mp hxu).elim (hnv h.2) (fun hxu => hNew h.1 h.2 (hS.used_blocked hxu))
  · intro x hx
    have h := not_or.mp (hx ∘ (hBlocked x).mpr)
    have h' := not_or.mp h.2
    ext w
    rw [S.mem_advance_known G φ v x w K,hS.fresh_unknown x h'.1]
    simp [h.1,show x ∉ S.hits G v K from h'.2]
  · intro x hx
    rcases (hQueue x).mp hx with h|h
    · obtain ⟨u,hu,he⟩ := hS.queued_parent x h.1
      refine ⟨u,(hReach u).mpr (Or.inr hu),?_⟩
      ext w
      rw [S.mem_advance_known G φ v x w K,he]
      simp [h.2.1,show x ∉ S.hits G v K from h.2.2]
    · refine ⟨v,(hReach v).mpr (Or.inl ⟨h.1,rfl⟩),?_⟩
      ext w
      rw [S.mem_advance_known G φ v x w K,hS.fresh_unknown x (hNew h.1 h.2)]
      simp [hnv h.2,show x ∈ S.hits G v K from h.2]

  · intro a b hab
    change s(a,b) ∈ S.seen ∪ S.exposed G v K at hab
    rcases mem_union.mp hab with h|h
    · exact (hS.seen_used a b h).imp
        (fun ha => (hUsed a).mpr (Or.inr ha)) (fun hb => (hUsed b).mpr (Or.inr hb))
    · exact ((S.mem_exposed G v a b K).mp h).imp
        (fun ha => (hUsed a).mpr (Or.inl ha.1)) (fun hb => (hUsed b).mpr (Or.inl hb.1))
  · intro e he
    change e ∈ S.seen ∪ S.exposed G v K at he
    exact (mem_union.mp he).elim (hS.seen_non_diag e) (S.exposed_non_diag G v K e)

/-- Every fresh label remains unqueried from a queued candidate.
Only the pool of blocked labels can contain already seen edges. -/
theorem fresh_subset_unqueried (S : GraphQueue V) (hS : S.Valid G) (v : V)
    (hv : v ∈ S.queue) : S.blockedᶜ ⊆ S.unqueried v := by
  intro u hu
  have hfu := mem_compl.mp hu
  apply (S.mem_unqueried v u).mpr
  refine ⟨fun e => hfu (e ▸ hS.queued_blocked hv), ?_⟩
  intro he
  exact (hS.seen_used v u he).elim (Finset.disjoint_left.mp hS.queued_new hv)
    (fun h => hfu (hS.used_blocked h))

/-- Independent of how many adjacent labels a vertex has, one
attempt can add at most K+1 labels to the blocked pool. The tested
label itself was already blocked because it was queued. -/
theorem advance_blocked_bound (S : GraphQueue V) (hS : S.Valid G) (φ : V → ℝ)
    (v : V) (hv : v ∈ S.queue) (K : ℕ) :
    (S.advance G φ v K).blocked.card ≤ S.blocked.card+(K+1) := by
  classical
  let H := S.hits G v K
  change (insert v (S.blocked ∪ H)).card ≤ _
  rw [card_insert_of_mem (mem_union_left H (hS.queued_blocked hv))]
  exact (card_union_le _ _).trans (Nat.add_le_add_left (S.hits_card_le G v K) _)

theorem advance_work_bound (S : GraphQueue V) (hS : S.Valid G) (φ : V → ℝ)
    (v : V) (hv : v ∈ S.queue) (K : ℕ) :
    let T := S.advance G φ v K
    T.used.card + T.queue.card ≤
      S.used.card + S.queue.card + K*(T.reached.card-S.reached.card) := by
  classical
  let H := S.hits G v K
  let ok := S.succeeds G φ v K
  change (insert v S.used).card + ((S.queue.erase v \ H) ∪ (if ok then H else ∅)).card ≤
    S.used.card+S.queue.card+K*((if ok then insert v S.reached else S.reached).card-S.reached.card)
  have hNew : v ∉ S.used := Finset.disjoint_left.mp hS.queued_new hv
  have hCore : (S.queue.erase v \ H).card + 1 ≤ S.queue.card :=
    (Nat.add_le_add_right (card_le_card sdiff_subset) 1).trans (card_erase_add_one hv).le
  by_cases hok : ok
  · rw [if_pos hok,if_pos hok,card_insert_of_notMem hNew,
      card_insert_of_notMem (fun h => hNew (hS.reached_used h)),Nat.add_sub_cancel_left,
      Nat.mul_one]
    have hH : H.card ≤ K := (S.passing_scan G v K hok.1).2.1
    have hq := card_union_le (S.queue.erase v \ H) H
    omega
  · rw [if_neg hok,if_neg hok,union_empty,card_insert_of_notMem hNew,Nat.sub_self,
      Nat.mul_zero,Nat.add_zero]
    omega

theorem reached_advance_mono (S : GraphQueue V) (φ : V → ℝ) (v : V) (K : ℕ) :
    S.reached ⊆ (S.advance G φ v K).reached := by
  classical
  change S.reached ⊆ (if S.succeeds G φ v K then insert v S.reached else S.reached)
  split
  · exact subset_insert _ _
  · exact Subset.rfl

/-- The exploration's counted activations are genuine activations in
the original fractional cascade, even in the presence of skipped edges. -/
theorem advance_reached_sound (S : GraphQueue V) (hS : S.Valid G) (φ : V → ℝ)
    (seed v : V) (hv : v ∈ S.queue) (K : ℕ)
    (hR : S.reached ⊆ finalActive G φ seed) :
    (S.advance G φ v K).reached ⊆ finalActive G φ seed := by
  classical
  have hdec : decG = Classical.decRel G.Adj := Subsingleton.elim _ _
  subst decG
  change (if S.succeeds G φ v K then insert v S.reached else S.reached) ⊆ _
  split
  next hok =>
    refine insert_subset_iff.mpr ⟨?_,hR⟩
    obtain ⟨u,hu,he⟩ := hS.queued_parent v hv
    have huv : G.Adj u v := ((S.mem_known G v u).mp (he ▸ mem_singleton_self u)).1.symm
    let p : G.Walk u v := Walk.cons huv Walk.nil
    have ha : u ∈ activeAfter G φ seed (Fintype.card V) := by
      simpa only [finalActive,finiteSteps] using hR hu
    have hAct := vulnerable_walk_reaches G φ seed p (Fintype.card V) ha
      (by
        intro x hx
        have hx' : x = u ∨ x = v := by simpa [p] using hx
        rcases hx' with hx'|hx'
        · rw [hx']; exact Or.inl ha
        · rw [hx']; exact Or.inr (S.succeeds_isVulnerable G hS φ v hv K hok))
    rw [finalActive_stable G φ seed (p.length+Fintype.card V) (by omega)]
    simpa only [finiteSteps] using hAct
  next => exact hR

def seedBase (seed : V) : GraphQueue V :=
  ⟨∅,{seed},{seed},∅,{seed}⟩

/-- The seed starts active. Its zero-budget scan stops on the first
positive edge, leaving every later edge unobserved. -/
noncomputable def initial (seed : V) : GraphQueue V :=
  let S := seedBase seed
  let H := S.hits G seed 0
  ⟨S.seen ∪ S.exposed G seed 0,{seed},insert seed H,H,{seed}⟩

theorem seed_known (φ : V → ℝ) (seed x w : V) :
    w ∈ (initial G seed).known G x ↔
      (x = seed ∧ w ∈ (initial G seed).queue) ∨ (w = seed ∧ x ∈ (initial G seed).queue) := by
  have h := (seedBase seed).mem_advance_known G φ seed x w 0
  change w ∈ (initial G seed).known G x ↔ _
  have hknown : (initial G seed).known G x =
      ((seedBase seed).advance G φ seed 0).known G x := by
    rfl
  rw [hknown,h]
  simp [known,seedBase,initial]

theorem initial_valid (φ : V → ℝ) (seed : V) : (initial G seed).Valid G := by
  classical
  let S := initial G seed
  have hb (x : V) : x ∈ S.blocked ↔ x = seed ∨ x ∈ S.queue := mem_insert
  have hs : seed ∉ S.queue := fun h =>
    (((seedBase seed).mem_hits G seed seed 0).mp h).2.ne rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact (hb x).mpr (Or.inl (mem_singleton.mp hx))
  · exact Subset.rfl
  · intro x hx
    exact (hb x).mpr (Or.inr hx)
  · refine Finset.disjoint_left.mpr ?_
    intro x hx hx'
    exact hs ((mem_singleton.mp hx') ▸ hx)
  · intro x hx
    have hn := not_or.mp (hx ∘ (hb x).mpr)
    ext w
    rw [seed_known G φ]
    simp [hn.1,show x ∉ (initial G seed).queue from hn.2]
  · intro x hx
    refine ⟨seed,mem_singleton_self _,?_⟩
    have hne : x ≠ seed := fun he => hs (he ▸ hx)
    ext w
    rw [seed_known G φ]
    simp [hne,hx]

  · intro a b hab
    change s(a,b) ∈ (seedBase seed).seen ∪ (seedBase seed).exposed G seed 0 at hab
    have he : s(a,b) ∈ (seedBase seed).exposed G seed 0 := by simpa [seedBase] using hab
    exact ((seedBase seed).mem_exposed G seed a b 0 |>.mp he).imp
      (fun ha => mem_singleton.mpr ha.1) (fun hb => mem_singleton.mpr hb.1)
  · intro e he
    change e ∈ (seedBase seed).seen ∪ (seedBase seed).exposed G seed 0 at he
    exact (seedBase seed).exposed_non_diag G seed 0 e (by simpa [seedBase] using he)

theorem initial_reached_sound (φ : V → ℝ) (seed : V) :
    (initial G seed).reached ⊆ finalActive G φ seed := by
  classical
  have hseed (n : ℕ) : seed ∈ finiteSteps G φ seed n := by
    induction n with
    | zero => exact mem_singleton_self _
    | succ n ih =>
      unfold finiteSteps activeAfter at ih ⊢
      rw [Function.iterate_succ_apply']
      exact @fractional_inflation V _ _ G (Classical.decRel G.Adj) φ _ seed ih
  change ({seed} : Finset V) ⊆ finiteSteps G φ seed (Fintype.card V)
  exact singleton_subset_iff.mpr (hseed (Fintype.card V))

theorem initial_blocked_bound (seed : V) : (initial G seed).blocked.card ≤ 2 := by
  classical
  change (insert seed ((seedBase seed).hits G seed 0)).card ≤ 2
  have h := (seedBase seed).hits_card_le G seed 0
  exact (card_insert_le _ _).trans (by omega)

/-- The next candidate is the smallest still queued label. Empty
states are absorbing and no extra attempt is counted there. -/
noncomputable def tick (S : GraphQueue V) (φ : V → ℝ) (K : ℕ) : GraphQueue V :=
  if h : S.queue.Nonempty then S.advance G φ (S.queue.min' h) K else S

noncomputable def visited (φ : V → ℝ) (seed : V) (K n : ℕ) : GraphQueue V :=
  (fun S => S.tick G φ K)^[n] (initial G seed)

theorem visited_succ (φ : V → ℝ) (seed : V) (K n : ℕ) :
    visited G φ seed K (n+1) = (visited G φ seed K n).tick G φ K :=
  Function.iterate_succ_apply' _ _ _

theorem visited_valid (φ : V → ℝ) (seed : V) (K n : ℕ) :
    (visited G φ seed K n).Valid G := by
  induction n with
  | zero => exact initial_valid G φ seed
  | succ n ih =>
    rw [visited_succ]
    unfold tick
    split
    next h => exact (visited G φ seed K n).advance_valid G ih φ (min' _ h) K
    next => exact ih

theorem visited_reached_sound (φ : V → ℝ) (seed : V) (K n : ℕ) :
    (visited G φ seed K n).reached ⊆ finalActive G φ seed := by
  induction n with
  | zero => exact initial_reached_sound G φ seed
  | succ n ih =>
    rw [visited_succ]
    unfold tick
    split
    next h =>
      exact (visited G φ seed K n).advance_reached_sound G (visited_valid G φ seed K n)
        φ seed _ (min'_mem _ h) K ih
    next => exact ih

theorem visited_blocked_bound (φ : V → ℝ) (seed : V) (K n : ℕ) :
    (visited G φ seed K n).blocked.card ≤ 2+(K+1)*n := by
  induction n with
  | zero => simpa using initial_blocked_bound G seed
  | succ n ih =>
    rw [visited_succ,Nat.mul_succ,←Nat.add_assoc]
    unfold tick
    split
    next h =>
      exact ((visited G φ seed K n).advance_blocked_bound G (visited_valid G φ seed K n)
        φ _ (min'_mem _ h) K).trans (Nat.add_le_add_right ih _)
    next => exact ih.trans (Nat.le_add_right _ _)

theorem visited_used_card_of_queue (φ : V → ℝ) (seed : V) (K n : ℕ)
    (h : (visited G φ seed K n).queue.Nonempty) :
    (visited G φ seed K n).used.card = n+1 := by
  induction n with
  | zero => exact card_singleton seed
  | succ n ih =>
    rw [visited_succ] at h ⊢
    let S := visited G φ seed K n
    change (S.tick G φ K).queue.Nonempty at h
    have hs : S.queue.Nonempty := by
      by_contra hn
      exact hn (by simpa only [tick,dif_neg hn] using h)
    rw [tick,dif_pos hs]
    change (insert (S.queue.min' hs) S.used).card = n+1+1
    rw [card_insert_of_notMem (Finset.disjoint_left.mp
      (visited_valid G φ seed K n).queued_new (min'_mem _ hs)),ih hs]

theorem visited_work_bound (φ : V → ℝ) (seed : V) (K n : ℕ) :
    let S := visited G φ seed K n
    S.used.card + S.queue.card + K ≤ 2+K*S.reached.card := by
  induction n with
  | zero =>
    change (1:ℕ)+(initial G seed).queue.card+K ≤ 2+K*1
    have h : (initial G seed).queue.card ≤ 1 := (seedBase seed).hits_card_le G seed 0
    rw [Nat.mul_one]
    omega
  | succ n ih =>
    rw [visited_succ]
    let S := visited G φ seed K n
    change (S.tick G φ K).used.card + (S.tick G φ K).queue.card + K ≤
      2+K*(S.tick G φ K).reached.card
    unfold tick
    split
    next h =>
      let T := S.advance G φ (S.queue.min' h) K
      have hw := S.advance_work_bound G (visited_valid G φ seed K n)
        φ _ (min'_mem _ h) K
      change T.used.card + T.queue.card ≤ S.used.card+S.queue.card+
        K*(T.reached.card-S.reached.card) at hw
      have hle : S.reached.card ≤ T.reached.card :=
        card_le_card (S.reached_advance_mono G φ _ K)
      have he : K*(T.reached.card-S.reached.card)+K*S.reached.card = K*T.reached.card := by
        rw [←Nat.mul_add,Nat.sub_add_cancel hle]
      change S.used.card+S.queue.card+K ≤ 2+K*S.reached.card at ih
      change T.used.card+T.queue.card+K ≤ 2+K*T.reached.card
      omega
    next => exact ih

/-- Surviving to a linear number of actual tests forces linearly
many activations in the original cascade. -/
theorem visited_queue_forces_cascade (φ : V → ℝ) (seed : V) (K n : ℕ)
    (h : (visited G φ seed K n).queue.Nonempty) :
    n+K ≤ 1+K*(finalActive G φ seed).card := by
  have hw := visited_work_bound G φ seed K n
  dsimp only at hw
  rw [visited_used_card_of_queue G φ seed K n h] at hw
  have hr := Nat.mul_le_mul_left K (card_le_card (visited_reached_sound G φ seed K n))
  omega

section Determination

variable (H : SimpleGraph V) [DecidableRel H.Adj]

/-- Agreement on just the inspected incident edges determines the
stopped scan, all positive hits, and the newly exposed set. -/
theorem scan_determined (S : GraphQueue V) (v : V) (K : ℕ)
    (h : ∀ e ∈ S.exposed G v K, e ∈ G.edgeSet ↔ e ∈ H.edgeSet) :
    S.scan G v K = S.scan H v K ∧ S.hits G v K = S.hits H v K ∧
      S.exposed G v K = S.exposed H v K := by
  have he (u : V) (hu : u ∈ (S.scan G v K).seen) :
      G.Adj v u ↔ H.Adj v u :=
    (G.mem_edgeSet (v:=v) (w:=u)).symm.trans
      ((h _ ((S.mem_exposed G v v u K).mpr (Or.inl ⟨rfl,hu⟩))).trans (H.mem_edgeSet (v:=v) (w:=u)))
  have he' (u : V) (hu : u ∈ (S.scan G v K).seen) :
      decide (G.Adj v u) = decide (H.Adj v u) := Bool.decide_congr (he u hu)
  have hscan : S.scan G v K = S.scan H v K :=
    cappedReveal_congr_seen _ _ _ _ K he'
  refine ⟨hscan,?_,?_⟩
  · unfold hits
    have hfilter := List.filter_congr he'
    rw [hfilter,hscan]
  · unfold exposed
    rw [hscan]

/-- On a failed scan no mark is tested. On a passing scan only one
Boolean threshold comparison is recorded. These observations
determine the complete next queue state. -/
theorem advance_determined (S : GraphQueue V) (φ ψ : V → ℝ) (v : V) (K : ℕ)
    (h : ∀ e ∈ S.exposed G v K, e ∈ G.edgeSet ↔ e ∈ H.edgeSet)
    (hmark : (S.scan G v K).passed = true →
      (φ v ≤ cut ((S.hits G v K).card+1) ↔ ψ v ≤ cut ((S.hits G v K).card+1))) :
    S.advance G φ v K = S.advance H ψ v K := by
  classical
  obtain ⟨hscan,hhit,hex⟩ := S.scan_determined G H v K h
  have hok : S.succeeds G φ v K = S.succeeds H ψ v K := propext (by
    unfold succeeds
    rw [← hscan,← hhit]
    exact and_congr_right hmark)
  unfold advance
  simp only [hhit,hex,hok]

theorem initial_determined (seed : V)
    (h : ∀ e ∈ (seedBase seed).exposed G seed 0, e ∈ G.edgeSet ↔ e ∈ H.edgeSet) :
    initial G seed = initial H seed := by
  obtain ⟨_,hhit,hex⟩ := (seedBase seed).scan_determined G H seed 0 h
  unfold initial
  simp only [hhit,hex]

end Determination

#print axioms advance_valid
#print axioms fresh_subset_unqueried
#print axioms advance_blocked_bound
#print axioms advance_work_bound
#print axioms advance_reached_sound
#print axioms initial_valid
#print axioms advance_determined
#print axioms visited_blocked_bound
#print axioms visited_queue_forces_cascade

end GraphQueue
end Watts
