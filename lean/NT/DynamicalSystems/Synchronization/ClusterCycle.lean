import NT.DynamicalSystems.Synchronization.TimerAlgebra

namespace Mirollo
open Finset
noncomputable section

theorem memberships : ∀ i : V,
    (i∈aClique ∧ i∉bClique ∧ i≠hub) ∨
    (i∈bClique ∧ i∉aClique ∧ i≠hub) ∨
    (i=hub ∧ i∉aClique ∧ i∉bClique) := by decide +kernel

def clusterState (a b c : ℝ) : Voltages :=
  fun i => if i∈bClique then b else if i=hub then c else a

def BStart (t : Voltages) : Prop :=
  (∀ i∈bClique, J (t i)) ∧ (∀ i∉bClique,t i=α)

theorem receives_nonneg (q : ℝ) (hq : 0≤q) (S : Finset V) (i : V) :
    0≤β*q*(received S i:ℝ) :=
  mul_nonneg (mul_nonneg β_nonneg hq) (Nat.cast_nonneg _)

private theorem first_round {t : Voltages} {q : ℝ} (hq : 0≤q) {i : V}
    (h : t i ≤ q) : i∈rounds t q 1 := by
  change i∈grow t q ∅
  apply grow_mem.mpr
  exact Or.inr (by linarith only [h,receives_nonneg q hq ∅ i])

theorem b_event (t : Voltages) (h : BStart t) (j : V) (hj : j∈bClique)
    (hm : ∀ i∈bClique,t j≤t i) :
    Event 1 t (t j) bClique (clusterState α (α*t j) (hubClock (t j))) := by
  let u := t j
  have hu := h.1 j hj
  have hw := windows hu
  have h0 : 0≤u := (zero_lt_one.trans hw.first_pos).le
  have hseed : j∈rounds t u 1 := first_round h0 (le_refl _)
  refine ⟨hw.first_pos,?_,⟨j,rfl⟩,?_,?_⟩
  · intro i
    by_cases hi : i∈bClique
    · exact hm i hi
    · rw [h.2 i hi]
      exact hw.first_before_a.le
  · apply fire_exact t h0 bClique (k:=2) (by norm_num)
    · intro i hi
      by_cases hij : i=j
      · subst i
        exact (rounds_monotone t u (by norm_num : (1:ℕ)≤2)) hseed
      · change i∈rounds t u (1+1)
        rw [rounds_succ]
        apply grow_mem.mpr
        refine Or.inr ?_
        have hs : {j}⊆rounds t u 1 := singleton_subset_iff.mpr hseed
        have hn := received_mono hs i
        rw [receiving_b_leader i j hj hi hij] at hn
        have hN : (1:ℝ)≤(received (rounds t u 1) i:ℝ) := by exact_mod_cast hn
        have hβ := mul_nonneg β_nonneg h0
        have ht := mul_le_mul_of_nonneg_left hN hβ
        linarith only [(h.1 i hi).2,hw.clique_capture,ht]
    · intro i hi
      rw [h.2 i hi,receiving_b]
      by_cases ih : i=hub
      · simp [ih,hub,aClique]
        have h := hw.hub_later
        unfold hubClock at h
        linarith only [h]
      · have ha : i∈aClique := by
          rcases group_cover i with ha | hb | hh
          · exact ha
          · exact (hi hb).elim
          · exact (ih hh).elim
        simp [ha]
        exact hw.first_before_a
  · funext i
    by_cases hi : i∈bClique
    · simp [post,clusterState,hi]
    · rw [post,if_neg hi,h.2 i hi,receiving_b]
      by_cases hh : i=hub
      · subst i
        have ha : hub∉aClique := by decide
        simp [clusterState,hi,ha,hubClock]
        ring
      · have ha : i∈aClique := by
          rcases group_cover i with ha | hb | he
          · exact ha
          · exact (hi hb).elim
          · exact (hh he).elim
        simp [clusterState,hi,hh,ha]

theorem hub_event {u : ℝ} (hu : J u) :
    Event u (clusterState α (α*u) (hubClock u)) (hubClock u) hubSet
      (clusterState (aClock u) (bAfterHub u) (α*hubClock u)) := by
  let t := clusterState α (α*u) (hubClock u)
  let q := hubClock u
  have hw := windows hu
  have h0 : 0≤q := by linarith only [hw.hub_later,hw.first_pos]
  have hh : hub∉bClique := by decide
  have ht : t hub=q := by simp [t,clusterState,hh,q]
  refine ⟨hw.hub_later,?_,⟨hub,ht⟩,?_,?_⟩
  · intro i
    by_cases hi : i∈bClique
    · simpa [t,clusterState,hi] using hw.hub_beats_b.le
    · by_cases ih : i=hub
      · subst i
        exact ht.ge
      · simpa [t,clusterState,hi,ih] using hw.hub_beats_a.le
  · apply fire_exact t h0 hubSet (k:=1) (by norm_num)
    · intro i hi
      have he : i=hub := by simpa [hubSet] using hi
      subst i
      exact first_round h0 ht.le
    · intro i hi
      have ih : i≠hub := by simpa [hubSet] using hi
      rw [receiving_hub]
      by_cases ib : i∈bClique
      · simp [ih,ib,t,clusterState,q]
        have hb := hw.b_later
        unfold bAfterHub at hb
        linarith only [hb]
      · simp [ih,ib,t,clusterState,q]
        have ha := hw.a_later
        unfold aClock at ha
        linarith only [ha]
  · funext i
    by_cases ih : i=hub
    · subst i
      simp [post,clusterState,hubSet,hh,q]
    · have hi : i∉hubSet := by simpa [hubSet] using ih
      rw [post,if_neg hi,receiving_hub,if_neg ih]
      by_cases ib : i∈bClique
      · simp [clusterState,ib,bAfterHub]
      · simp [clusterState,ih,ib,aClock]

theorem return_event {u : ℝ} (hu : J u) :
    Event (hubClock u) (clusterState (aClock u) (bAfterHub u) (α*hubClock u))
      (aClock u) aHub (clusterState (α*aClock u) (bAfterReturn u) (α*aClock u)) := by
  let t := clusterState (aClock u) (bAfterHub u) (α*hubClock u)
  let q := aClock u
  have hw := windows hu
  have ha (i : V) (hi : i∈aClique) : t i=q := by
    have hnone : i∉bClique ∧ i≠hub := by
      rcases memberships i with r | r | r
      · exact ⟨r.2.1,r.2.2⟩
      · exact (r.2.1 hi).elim
      · exact (r.2.1 hi).elim
    simp [t,clusterState,hnone.1,hnone.2,q]
  have hhub : t hub=α*hubClock u := by
    simp [t,clusterState,show hub∉bClique by decide]
  refine ⟨hw.a_later,?_,⟨leader,ha _ (by decide)⟩,?_,?_⟩
  · intro i
    change q≤t i
    rcases memberships i with r | r | r
    · rw [ha i r.1]
    · simpa [t,clusterState,r.1,q] using hw.a_beats_b.le
    · rw [r.1,hhub]
      exact hw.a_beats_hub.le
  · have hq : 0≤q := (aClock_pos hu).le
    apply fire_exact t hq aHub (k:=2) (by norm_num)
    · have hA : aClique⊆rounds t q 1 :=
        fun i hi => first_round hq (ha i hi).le
      intro i hi
      rw [aHub,Finset.mem_union,hubSet,Finset.mem_singleton] at hi
      rcases hi with hx | hx
      · exact (rounds_monotone t q (by norm_num : (1:ℕ)≤2)) (hA hx)
      · subst i
        change hub∈rounds t q (1+1)
        rw [rounds_succ]
        apply grow_mem.mpr
        refine Or.inr ?_
        have hn := received_mono hA hub
        rw [receiving_a,if_pos rfl] at hn
        have hN : (9:ℝ)≤(received (rounds t q 1) hub:ℝ) := by exact_mod_cast hn
        have hqβ := mul_nonneg β_nonneg hq
        have hm := mul_le_mul_of_nonneg_left hN hqβ
        rw [hhub]
        linarith only [hm,hw.ninth_enough]
    · intro i hi
      have ib : i∈bClique := by
        by_contra hn
        exact hi ((aHub_not_b i).mpr hn)
      have hm : i∉aClique ∧ i≠hub := by
        rcases memberships i with r | r | r
        · exact (r.2.1 ib).elim
        · exact r.2
        · exact (r.2.2 ib).elim
      simp [t,clusterState,ib,receiving_ahub,hm.1,hm.2,q]
      have hn := hw.b_not_recruited
      unfold bAfterReturn at hn
      linarith only [hn]
  · funext i
    by_cases ib : i∈bClique
    · have hi : i∉aHub := fun hi => (aHub_not_b i).mp hi ib
      have hm : i∉aClique ∧ i≠hub := by
        rcases memberships i with r | r | r
        · exact (r.2.1 ib).elim
        · exact r.2
        · exact (r.2.2 ib).elim
      simp [post,clusterState,ib,hi,receiving_ahub,hm.1,hm.2,t,bAfterReturn,q]
    · have hi := (aHub_not_b i).mpr ib
      simp [post,clusterState,ib,hi,q]

#print axioms b_event
#print axioms hub_event
#print axioms return_event

end
end Mirollo
